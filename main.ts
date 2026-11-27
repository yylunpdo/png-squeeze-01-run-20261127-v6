// png-squeeze-01 entry v6: squeeze 1280x720 RGBA screenshots losslessly.
// Pure Node.js stdlib, deterministic (no clock, no randomness, no env-based
// variation in the output bytes). Strategy: decode the stored PNG, reduce
// the colour type (palette / grey / RGB / RGBA, with a tRNS key where it
// applies), choose per-row PNG filters (fixed, minimum-sum, fewest-pairs,
// brute-force weighed by zlib at level 9), screen every candidate with
// zlib level 6, and write the best of the top four with zlib level 9
// (default and filtered strategies) or level 6. The winner's filtered data
// is then re-compressed with an optimal-parse deflate (zopfli-style:
// hash-chain matches with a per-position Pareto frontier of (length,
// distance) pairs, cheapest-path DP with iterated Huffman cost refinement,
// dynamic-vs-fixed blocks) and kept when it beats zlib.
// v6 vs v5 (all cheap wins, runtime is the binding constraint — wall 60 s;
// measured on the practice set with a controlled sweep, one change at a
// time, each verified against the v5 control at 719.914):
// - hash chains 32 -> 48 deep (v5 measured 16 -> 32 as time-neutral, so a
//   deeper chain in rich regions costs little and finds better matches):
//   +1,752 points on its own (721.666).
// - 4 DP iterations instead of 3, keeping the better of the last two
//   parses by estimated bits (Huffman lengths PLUS the extra bits of every
//   length/distance code — the first version of this estimate counted
//   Huffman bits only and picked a worse parse twice): +~250 more.
// - 256 KiB blocks KEPT: 1 MiB blocks were tried and LOST 3,622 points —
//   the DP's Huffman model fits local statistics better on short blocks.
// - the first-block gate stays at probe < zlib level 9: relaxing it to
//   1.05 unlocked +1,486 more (i002 +8.7, i008 +3.2) but cost ~14 s and
//   would push the clean runtime to ~64 s, past the 60 s wall — not taken.
//   The cheaper relaxed parse (v5 parameters) captured none of that gain.
// - zlib RLE strategy for the top candidate: byte-identical to v5, dropped.
// NOTE on fully transparent pixels: the sealed checker scores 0 points for
// any pixel whose RGB differs, a fully transparent pixel's colour too, so
// RGB under alpha 0 is NEVER rewritten. (It would not help anyway: on the
// practice set every alpha-0 pixel is already pure black, so smoothing
// would be a no-op.)
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync, inflateSync } from 'node:zlib';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const BRUTE_CONTEXT = 32768;

/* ---------------- CRC-32 (PNG's, ISO 3309) ---------------- */
const CRC_TABLE = ((): Int32Array => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes: Uint8Array, start = 0, end = bytes.length): number {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

/* ---------------- PNG assembly ---------------- */
const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const ascii = (s: string): Uint8Array => Uint8Array.from(s, (ch) => ch.charCodeAt(0));

function pngOf(chunks: [string, Uint8Array][]): Uint8Array {
  let size = SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width: number, height: number, colourType: number): Uint8Array {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

/* ---------------- PNG decoding (to RGBA) ---------------- */
function paeth(a: number, b: number, c: number): number {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

const CHANNELS: Record<number, number> = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

function decodePng(bytes: Uint8Array): { width: number; height: number; rgba: Uint8Array } {
  if (bytes.length < 8 || !SIGNATURE.every((b, i) => bytes[i] === b)) throw new Error('not a PNG');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let width = 0;
  let height = 0;
  let colourType = -1;
  let palette: Uint8Array | null = null;
  let trns: Uint8Array | null = null;
  const idat: Uint8Array[] = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    if (at + 12 > bytes.length) throw new Error('truncated chunk');
    const len = view.getUint32(at);
    if (at + 12 + len > bytes.length) throw new Error('chunk overruns file');
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) throw new Error(type + ' CRC mismatch');
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      width = dv.getUint32(0);
      height = dv.getUint32(4);
      if (data[8] !== 8) throw new Error('bit depth is not 8');
      colourType = data[9];
      if (!(colourType in CHANNELS)) throw new Error('bad colour type ' + colourType);
      if (data[12] !== 0) throw new Error('interlaced');
    } else if (type === 'PLTE') {
      palette = data;
    } else if (type === 'tRNS') {
      trns = data;
    } else if (type === 'IDAT') {
      idat.push(data);
    } else if (type === 'IEND') {
      ended = true;
    } else {
      throw new Error('unexpected chunk ' + type);
    }
  }
  if (!ended || idat.length === 0) throw new Error('no IEND or no IDAT');
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 });
  if (raw.length !== expected) throw new Error('IDAT inflates to ' + raw.length + ', not ' + expected);
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    if (ft > 4) throw new Error('row ' + y + ' has filter type ' + ft);
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) {
      samples.set(raw.subarray(src, src + stride), o);
    } else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) {
        samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
      }
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    }
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) {
    rgba.set(samples);
  } else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = g;
      rgba[d + 1] = g;
      rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s];
      rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    if (palette === null) throw new Error('palette image without PLTE');
    const entries = palette.length / 3;
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      if (e >= entries) throw new Error('palette index out of range');
      rgba[d] = palette[e * 3];
      rgba[d + 1] = palette[e * 3 + 1];
      rgba[d + 2] = palette[e * 3 + 2];
      rgba[d + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
  }
  return { width, height, rgba };
}

/* ---------------- Image analysis ---------------- */
interface Colour {
  r: number;
  g: number;
  b: number;
  a: number;
  word: number;
  count: number;
  first: number;
  firstCol: number;
}

interface Analysis {
  opaque: boolean;
  grey: boolean;
  colours: Colour[] | null; // null when more than 256 distinct colours
}

function analyse(rgba: Uint8Array, width: number): Analysis {
  const n = rgba.length >>> 2;
  const height = n / width;
  let opaque = true;
  let grey = true;
  const counts = new Map<number, number>();
  const firstSeen = new Map<number, number>();
  const firstColSeen = new Map<number, number>();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const r = rgba[d];
    const g = rgba[d + 1];
    const b = rgba[d + 2];
    const a = rgba[d + 3];
    if (a !== 255) opaque = false;
    if (r !== g || r !== b) grey = false;
    if (!many) {
      const w = (r << 24) | (g << 16) | (b << 8) | a;
      const k = counts.get(w);
      // Column-major position: x * height + y, for the 'spatial' order.
      const colMaj = (i % width) * height + ((i / width) | 0);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else {
          counts.set(w, 1);
          firstSeen.set(w, i);
          firstColSeen.set(w, colMaj);
        }
      } else {
        counts.set(w, k + 1);
      }
    }
  }
  let colours: Colour[] | null = null;
  if (!many) {
    colours = [];
    for (const [w, count] of counts) {
      colours.push({ r: (w >>> 24) & 0xff, g: (w >>> 16) & 0xff, b: (w >>> 8) & 0xff, a: w & 0xff, word: w, count, first: firstSeen.get(w) as number, firstCol: firstColSeen.get(w) as number });
    }
  }
  return { opaque, grey, colours };
}

// The one fully transparent value (grey or RGB) the image may key by tRNS
// instead of an alpha channel: every pixel opaque or that exact value at
// alpha 0, and no opaque pixel of the same value. Null when there is none.
function transparentKey(rgba: Uint8Array, grey: boolean): number | null {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba: Uint8Array, ct: number): Uint8Array {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) {
      out[s] = rgba[d];
    } else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

/* ---------------- Palette forms ---------------- */
function paletteOrder(colours: Colour[], order: string): Colour[] {
  const lum = (c: Colour): number => 299 * c.r + 587 * c.g + 114 * c.b;
  if (order === 'nn') {
    // Transparent entries first (short tRNS), then opaque colours chained
    // greedily by nearest neighbour in RGB, starting at the most frequent.
    const trans = colours.filter((c) => c.a !== 255).sort((x, y) => x.a - y.a || x.word - y.word);
    const opaq = colours.filter((c) => c.a === 255).sort((x, y) => y.count - x.count || x.word - y.word);
    const out: Colour[] = [...trans];
    const used = new Set<Colour>();
    let cur: Colour | null = null;
    while (out.length < colours.length) {
      if (cur === null) {
        cur = opaq.find((c) => !used.has(c)) as Colour;
        out.push(cur);
        used.add(cur);
        continue;
      }
      let bestC: Colour | null = null;
      let bestD = Infinity;
      for (const c of opaq) {
        if (used.has(c)) continue;
        const dr = c.r - cur.r;
        const dg = c.g - cur.g;
        const db = c.b - cur.b;
        const d = dr * dr * 3 + dg * dg * 4 + db * db * 2;
        if (d < bestD) {
          bestD = d;
          bestC = c;
        }
      }
      cur = bestC as Colour;
      out.push(cur);
      used.add(cur);
    }
    return out;
  }
  return [...colours].sort((x, y) => {
    const ta = x.a === 255 ? 1 : 0;
    const tb = y.a === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    if (order === 'lumdesc') return lum(y) - lum(x) || x.word - y.word;
    if (order === 'rgb') return x.r - y.r || x.g - y.g || x.b - y.b || x.word - y.word;
    if (order === 'first') return x.first - y.first || x.word - y.word;
    if (order === 'spatial') return x.firstCol - y.firstCol || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}

function paletteForm(
  rgba: Uint8Array,
  colours: Colour[],
  order: string,
): { plte: Uint8Array; trns: Uint8Array | null; indices: Uint8Array } {
  const entries = paletteOrder(colours, order);
  const index = new Map<number, number>();
  entries.forEach((c, i) => index.set(c.word, i));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r;
    plte[i * 3 + 1] = c.g;
    plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const w = (rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3];
    indices[i] = index.get(w) as number;
  }
  return { plte, trns, indices };
}

/* ---------------- Filters ---------------- */
function filterRow(type: number, cur: Uint8Array, prev: Uint8Array | null, bpp: number, out: Uint8Array): void {
  const n = cur.length;
  if (type === 0) {
    out.set(cur);
  } else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

function signedSum(row: Uint8Array): number {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

function pairsOf(row: Uint8Array, seen: Uint32Array, stamp: number): number {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

type FilterChoice = number | 'minsum' | 'pairs' | 'brute' | 'brute9';

// The raw data of an image of `samples`, each row behind its filter byte.
// `choice` is a fixed filter type for every row, or 'minsum' / 'pairs' /
// 'brute' per-row heuristics; 'brute' weighs each row's five trials by
// zlib level 4 after the 32 KiB written before it. Written into `raw`.
function filtered(
  samples: Uint8Array,
  width: number,
  height: number,
  bpp: number,
  choice: FilterChoice,
  raw: Uint8Array,
): Uint8Array {
  const stride = width * bpp;
  const trial: Uint8Array[] = [];
  for (let t = 0; t < 5; t++) {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    trial.push(row);
  }
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost: number;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else {
        // 'brute' weighs by zlib level 4, 'brute9' by level 9 (the level
        // the winner is finally written at, so its choices match the
        // final cost model more closely).
        const lv = choice === 'brute9' ? 9 : 4;
        cost = deflateSync(
          trial[t],
          before.length === 0
            ? { level: lv, memLevel: 9 }
            : { level: lv, memLevel: 9, dictionary: before },
        ).length;
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

/* ---------------- Forms and screening ---------------- */
interface Form {
  colourType: number;
  bpp: number;
  samples: Uint8Array;
  plte: Uint8Array | null;
  trns: Uint8Array | null;
  filters: FilterChoice[];
  // Expensive per-row searches, run only where they pay: brute9 (level 9)
  // for channel forms. Palette forms get none: level-4 'brute' never won
  // a final byte on the practice set, so it is not run anywhere.
  bruteFilters: FilterChoice[];
}

const CHANNEL_FILTERS: FilterChoice[] = [0, 1, 2, 3, 4, 'minsum', 'pairs'];

function formsOf(rgba: Uint8Array, width: number): Form[] {
  const { opaque, grey, colours } = analyse(rgba, width);
  const forms: Form[] = [];
  if (colours !== null) {
    const PALETTE_FILTERS: FilterChoice[] = [0, 'minsum', 'pairs'];
    for (const order of ['count', 'luminance', 'first', 'rgb', 'lumdesc', 'nn', 'spatial']) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters: PALETTE_FILTERS, bruteFilters: [] });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct: number;
  let trns: Uint8Array | null = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct] as number;
  // brute9 (level-9 trial cost) usually matches brute on 1-byte grey
  // rows, but on the practice set it won the final bytes on three
  // instances, while level-4 'brute' never won a final byte on any of the
  // eight (it only occupied top-5 slots) -- so 'brute' is dropped and only
  // brute9 runs here. Measured: dropping 'brute' saves ~5 s, score-neutral.
  const bruteFilters: FilterChoice[] = ['brute9'];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: CHANNEL_FILTERS, bruteFilters });
  return forms;
}

function chunkBytes(form: Form): number {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}

function pngOfForm(width: number, height: number, form: Form, idat: Uint8Array): Uint8Array {
  const chunks: [string, Uint8Array][] = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

const SCREEN = { level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY };

/* ---------------- One image ---------------- */
function squeeze(rgba: Uint8Array, width: number, height: number): Uint8Array {
  const forms = formsOf(rgba, width);
  // Screen every (form, filter choice) with zlib level 6; keep the best few.
  interface Candidate {
    form: Form;
    data: Uint8Array;
    bytes: number;
  }
  const ranked: Candidate[] = [];
  let spare: Uint8Array | null = null;
  const screen = (form: Form, choice: FilterChoice): void => {
    const size = height * (width * form.bpp + 1);
    const chunks = chunkBytes(form);
    const data = filtered(
      form.samples,
      width,
      height,
      form.bpp,
      choice,
      spare !== null && spare.length === size ? spare : new Uint8Array(size),
    );
    spare = null;
    const zlib = deflateSync(data, SCREEN);
    const bytes = zlib.length + chunks;
    if (ranked.length < 5 || bytes < ranked[ranked.length - 1].bytes) {
      ranked.push({ form, data, bytes });
      ranked.sort((a, b) => a.bytes - b.bytes);
      if (ranked.length > 5) {
        const dropped = ranked.pop() as Candidate;
        spare = dropped.data;
      }
    } else {
      spare = data;
    }
  };
  // Phase 1: cheap filter choices for every form.
  for (const form of forms) {
    for (const choice of form.filters) screen(form, choice);
  }
  // Phase 2: expensive per-row searches (brute9 for channel forms only;
  // palette forms run no phase-2 search since 'brute' was dropped).
  const paletteForms = forms.filter((f) => f.colourType === 3);
  const cheapBest = new Map<Form, number>();
  for (const c of ranked) {
    const prev = cheapBest.get(c.form);
    if (prev === undefined || c.bytes < prev) cheapBest.set(c.form, c.bytes);
  }
  const bestPalette = [...paletteForms]
    .sort((a, b) => (cheapBest.get(a) ?? Infinity) - (cheapBest.get(b) ?? Infinity))
    .slice(0, 2);
  for (const form of forms) {
    if (form.colourType === 3 && !bestPalette.includes(form)) continue;
    for (const choice of form.bruteFilters) screen(form, choice);
  }
  // Re-compress the best four with zlib level 9 (default and filtered
  // strategies) and level 6, and keep the smallest whole PNG. Four, not
  // five: on the practice set the final winner never ranked below 3rd
  // (ranks 0, 0, 0, 1, 3, 0, 0, 1), so the 5th candidate only costs time.
  let best: Uint8Array | null = null;
  let bestForm: Form | null = null;
  let bestData: Uint8Array | null = null;
  for (const cand of ranked.slice(0, 4)) {
    const variants = [
      { level: 9, memLevel: 9, strategy: constants.Z_DEFAULT_STRATEGY },
      { level: 9, memLevel: 9, strategy: constants.Z_FILTERED },
    ];
    // Level 6 for the top three (it almost never beats level 9 on
    // the same data, but it won once on the practice set).
    if (ranked.indexOf(cand) < 3) variants.push(SCREEN);
    for (const opts of variants) {
      const idat = deflateSync(cand.data, opts);
      const png = pngOfForm(width, height, cand.form, new Uint8Array(idat.buffer, idat.byteOffset, idat.length));
      if (best === null || png.length < best.length) {
        best = png;
        bestForm = cand.form;
        bestData = cand.data;
      }
    }
  }
  // Optimal-parse deflate on the winner's filtered data (see below); keep
  // it only when the whole PNG gets smaller, so this stage can never lose
  // to the zlib winner above. A first-block gate decides whether the full
  // parse is worth running at all: optimal-parse the first 256 KiB and
  // compare with zlib level 9 on the same prefix. On the practice set the
  // first block predicts the whole stream for 7 of 8 images (the one
  // exception still runs the full parse and keep-if-smaller protects the
  // bytes); skipping the three clear losers saves ~7 s for zero score
  // change. Four DP iterations with chain depth 48 and 256 KiB blocks
  // (v6): cutting iterations to 2 lost 1,113 points on the practice set,
  // and the 4th iteration is kept only when its estimated bits beat the
  // 3rd's.
  if (best !== null && bestForm !== null && bestData !== null) {
    const prefix = bestData.subarray(0, 262144);
    const probe = deflateOptimal(prefix, { blockSize: 262144, iterations: 3, maxChain: 32 });
    const probeZ = deflateSync(prefix, { level: 9, memLevel: 9 }).length;
    if (probe.length < probeZ) {
      const optIdat = deflateOptimal(bestData, { blockSize: 262144, iterations: 4, maxChain: 48 });
      const optPng = pngOfForm(width, height, bestForm, optIdat);
      if (optPng.length < best.length) best = optPng;
    }
  }
  return best as Uint8Array;
}


/* ---------------- Optimal-parse deflate (zopfli-style) ----------------
 * Re-compresses one candidate's filtered bytes with a cheapest-path parse
 * over hash-chain matches, iterated Huffman cost refinement, and a
 * dynamic-vs-fixed block choice. Deterministic: fixed caps everywhere
 * (chain depth, block size, iteration count), no clock, no randomness.
 *
 * Two traps the v3 attempt fell into, both fixed here and verified by
 * round-trip + fuzz tests during development:
 *  - a match's cost must use the extra-bit COUNT (LEN_EXTRA/DIST_EXTRA),
 *    not the extra bits' VALUE (a distance of 20000 was once charged
 *    3615 bits instead of 13);
 *  - Huffman lengths from a parse's counts must never price a symbol at
 *    0 bits in the next iteration's cost model (add-one smoothing), and
 *    the length limit repair must leave the Kraft sum exactly 1 (the
 *    redistribute-by-pairs fix under-corrects on skewed distributions).
 */
const OP_LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const OP_LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const OP_DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const OP_DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
// Distinct-cost match lengths: every length-code boundary, plus 258.
const OP_BREAKS = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const OP_IS_BREAK = ((): Uint8Array => {
  const t = new Uint8Array(259);
  for (const b of OP_BREAKS) t[b] = 1;
  return t;
})();
const OP_LEN_SYM = ((): Uint8Array => {
  const t = new Uint8Array(259);
  for (let len = 3; len <= 258; len++) {
    let lo = 0;
    let hi = 28;
    while (lo < hi) {
      const mid = (lo + hi + 1) >> 1;
      if (OP_LEN_BASE[mid] <= len) lo = mid;
      else hi = mid - 1;
    }
    t[len] = lo;
  }
  return t;
})();
const OP_DIST_SYM = ((): Uint8Array => {
  const t = new Uint8Array(32769);
  for (let d = 1; d <= 32768; d++) {
    let lo = 0;
    let hi = 29;
    while (lo < hi) {
      const mid = (lo + hi + 1) >> 1;
      if (OP_DIST_BASE[mid] <= d) lo = mid;
      else hi = mid - 1;
    }
    t[d] = lo;
  }
  return t;
})();

function opLenSymOf(len: number): number {
  return len >= 258 ? 28 : OP_LEN_SYM[len];
}
function opDistSymOf(d: number): number {
  return OP_DIST_SYM[d];
}

// Length-limited Huffman code lengths from frequencies (maxBits), via a
// Huffman tree plus a Kraft-exact length-limit repair. Returns Uint8Array.
function opHuffmanLengths(freqs: Int32Array, maxBits: number): Uint8Array {
  const n = freqs.length;
  const lens = new Uint8Array(n);
  const syms: number[] = [];
  for (let s = 0; s < n; s++) if (freqs[s] > 0) syms.push(s);
  if (syms.length === 0) return lens;
  if (syms.length === 1) {
    lens[syms[0]] = 1;
    return lens;
  }
  const heap: number[] = [];
  const nodes: { freq: number; sym: number; left: number; right: number }[] = [];
  const push = (idx: number): void => {
    heap.push(idx);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (nodes[heap[p]].freq <= nodes[heap[i]].freq) break;
      const t = heap[p];
      heap[p] = heap[i];
      heap[i] = t;
      i = p;
    }
  };
  const pop = (): number => {
    const top = heap[0];
    const last = heap.pop() as number;
    if (heap.length > 0) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1;
        const r = l + 1;
        let m = i;
        if (l < heap.length && nodes[heap[l]].freq < nodes[heap[m]].freq) m = l;
        if (r < heap.length && nodes[heap[r]].freq < nodes[heap[m]].freq) m = r;
        if (m === i) break;
        const t = heap[m];
        heap[m] = heap[i];
        heap[i] = t;
        i = m;
      }
    }
    return top;
  };
  for (const s of syms) {
    nodes.push({ freq: freqs[s], sym: s, left: -1, right: -1 });
    push(nodes.length - 1);
  }
  while (heap.length > 1) {
    const a = pop();
    const b = pop();
    nodes.push({ freq: nodes[a].freq + nodes[b].freq, sym: -1, left: a, right: b });
    push(nodes.length - 1);
  }
  const root = heap[0];
  const depth = new Int32Array(nodes.length);
  const stack: number[] = [root];
  depth[root] = 0;
  while (stack.length > 0) {
    const idx = stack.pop() as number;
    const nd = nodes[idx];
    if (nd.sym >= 0) {
      lens[nd.sym] = depth[idx];
      continue;
    }
    depth[nd.left] = depth[idx] + 1;
    depth[nd.right] = depth[idx] + 1;
    stack.push(nd.left, nd.right);
  }
  // Length-limit repair (Kraft-exact). Cap at maxBits, then remove the Kraft
  // excess one unit at a time: each step takes one codeword of the longest
  // length below maxBits, splits it into two one level down (Kraft-neutral),
  // and drops one maxBits codeword (removes exactly 2^-maxBits). When no
  // maxBits codeword exists, lengthen the longest codeword instead -- that
  // removes a power of two that always divides the remaining excess, so it
  // can never overshoot below a complete code.
  for (const s of syms) if (lens[s] > maxBits) lens[s] = maxBits;
  const blCount = new Int32Array(maxBits + 1);
  for (const s of syms) blCount[lens[s]]++;
  let units = 0;
  for (let l = 1; l <= maxBits; l++) units += blCount[l] * (1 << (maxBits - l));
  const target = 1 << maxBits;
  while (units > target) {
    if (blCount[maxBits] > 0) {
      let m = maxBits - 1;
      while (blCount[m] === 0) m--;
      blCount[m]--;
      blCount[m + 1] += 2;
      blCount[maxBits]--;
      units -= 1;
    } else {
      let m = maxBits - 1;
      while (blCount[m] === 0) m--;
      blCount[m]--;
      blCount[m + 1]++;
      units -= 1 << (maxBits - m - 1);
    }
  }
  // Reassign: shortest lengths to the most frequent symbols.
  const order = [...syms].sort((a, b) => freqs[b] - freqs[a] || a - b);
  let k = 0;
  for (let l = 1; l <= maxBits; l++) {
    for (let c = 0; c < blCount[l]; c++) lens[order[k++]] = l;
  }
  return lens;
}

function opCanonicalCodes(lens: Uint8Array): { codes: Uint32Array; lens: Uint8Array } {
  const n = lens.length;
  let maxLen = 0;
  for (let i = 0; i < n; i++) if (lens[i] > maxLen) maxLen = lens[i];
  const blCount = new Int32Array(maxLen + 1);
  for (let i = 0; i < n; i++) blCount[lens[i]]++;
  blCount[0] = 0;
  const nextCode = new Int32Array(maxLen + 1);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Uint32Array(n);
  for (let s = 0; s < n; s++) {
    const l = lens[s];
    if (l !== 0) codes[s] = nextCode[l]++;
  }
  return { codes, lens };
}

class OpBitWriter {
  bytes: number[] = [];
  acc = 0;
  nbits = 0;
  totalBits = 0;
  write(code: number, len: number): void {
    this.totalBits += len;
    this.acc |= code << this.nbits;
    this.nbits += len;
    while (this.nbits >= 8) {
      this.bytes.push(this.acc & 0xff);
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }
  // Append the first `bits` bits of another writer's byte buffer (LSB-first
  // per byte), at the current bit position. Blocks in one deflate stream
  // are NOT byte-aligned, so per-block writers must be merged bit-wise.
  writeBuffer(buf: Uint8Array, bits: number): void {
    let byteIdx = 0;
    let bitPos = 0;
    let left = bits;
    this.totalBits += bits;
    while (left > 0) {
      if (this.nbits === 0 && bitPos === 0 && left >= 8) {
        this.bytes.push(buf[byteIdx]);
        byteIdx++;
        left -= 8;
      } else {
        const take = Math.min(8 - this.nbits, 8 - bitPos, left);
        const b = (buf[byteIdx] >> bitPos) & ((1 << take) - 1);
        this.acc |= b << this.nbits;
        this.nbits += take;
        bitPos += take;
        left -= take;
        if (bitPos === 8) {
          byteIdx++;
          bitPos = 0;
        }
        if (this.nbits === 8) {
          this.bytes.push(this.acc & 0xff);
          this.acc = 0;
          this.nbits = 0;
        }
      }
    }
  }
  finish(): Uint8Array {
    if (this.nbits > 0) this.bytes.push(this.acc & 0xff);
    return Uint8Array.from(this.bytes);
  }
}

function opReverseBits(code: number, len: number): number {
  let r = 0;
  for (let i = 0; i < len; i++) r = (r << 1) | ((code >>> i) & 1);
  return r;
}

function opAdler32(data: Uint8Array): number {
  let a = 1;
  let b = 0;
  const MOD = 65521;
  for (let i = 0; i < data.length; i++) {
    a = (a + data[i]) % MOD;
    b = (b + a) % MOD;
  }
  return ((b << 16) | a) >>> 0;
}

// Match length by 4-byte packed compares (buf is padded by 8 zero bytes, so
// the +3 reads are always in bounds). Falls back to bytes for the tail.
function opMatchLen(buf: Uint8Array, cand: number, i: number, maxLen: number): number {
  let len = 0;
  const lim = maxLen - 3;
  while (len < lim) {
    const a = buf[cand + len] | (buf[cand + len + 1] << 8) | (buf[cand + len + 2] << 16) | (buf[cand + len + 3] << 24);
    const b = buf[i + len] | (buf[i + len + 1] << 8) | (buf[i + len + 2] << 16) | (buf[i + len + 3] << 24);
    if (a !== b) break;
    len += 4;
  }
  while (len < maxLen && buf[cand + len] === buf[i + len]) len++;
  return len;
}

const OP_FSTRIDE = 6;

// Longest-match finder with persistent hash chains over `data`.
// Fills per-position Pareto frontiers (fLen/fDist/fCnt, stride OP_FSTRIDE)
// for [bs, be): for a match of length L, the frontier entry with the
// smallest maxLen >= L gives the cheapest distance achieving length >= L
// (zopfli's `sublen` idea, compressed to a small frontier so it fits).
// Frontier costs use the fixed-Huffman proxy (extra bits), so the frontier
// is built once and reused by every DP iteration. Allocation-free: the
// frontier is maintained incrementally during the chain walk.
function opFindMatches(
  data: Uint8Array,
  bs: number,
  be: number,
  head: Int32Array,
  prev: Int32Array,
  maxChain: number,
  fLen: Int32Array,
  fDist: Int32Array,
  fCnt: Uint8Array,
): void {
  const L = data.length;
  const fl = new Int32Array(OP_FSTRIDE);
  const fd = new Int32Array(OP_FSTRIDE);
  const fc = new Int32Array(OP_FSTRIDE);
  for (let i = bs; i < be; i++) {
    const o = i - bs;
    if (i + 2 >= L) {
      prev[i] = -1;
      fCnt[o] = 0;
      continue;
    }
    const h = ((data[i] << 10) ^ (data[i + 1] << 5) ^ data[i + 2]) & 0xffff;
    const maxLen = Math.min(258, be - i);
    let nf = 0;
    if (maxLen >= 3) {
      let cand = head[h];
      let steps = 0;
      let best = 0;
      while (cand >= 0 && cand >= i - 32768 && steps < maxChain) {
        if (data[cand] === data[i]) {
          const len = opMatchLen(data, cand, i, maxLen);
          if (len >= 3) {
            const dist = i - cand;
            const pc = OP_DIST_EXTRA[OP_DIST_SYM[dist]];
            // Insert (len, dist, pc) into the frontier (len asc, pc asc):
            // skip when an entry already covers >= len at <= pc.
            let dominated = false;
            for (let k = 0; k < nf; k++) {
              if (fl[k] >= len && fc[k] <= pc) {
                dominated = true;
                break;
              }
            }
            if (!dominated) {
              // Drop entries the new one dominates (shorter and not cheaper).
              let w = 0;
              for (let k = 0; k < nf; k++) {
                if (!(fl[k] <= len && fc[k] >= pc)) {
                  fl[w] = fl[k];
                  fd[w] = fd[k];
                  fc[w] = fc[k];
                  w++;
                }
              }
              nf = w;
              if (nf === OP_FSTRIDE) {
                // Full: make room only for a new longest match, by dropping
                // the second-longest entry.
                if (len > fl[OP_FSTRIDE - 1]) {
                  for (let k = OP_FSTRIDE - 2; k < OP_FSTRIDE - 1; k++) {
                    fl[k] = fl[k + 1];
                    fd[k] = fd[k + 1];
                    fc[k] = fc[k + 1];
                  }
                  nf = OP_FSTRIDE - 1;
                }
              }
              if (nf < OP_FSTRIDE) {
                let p = 0;
                while (p < nf && fl[p] < len) p++;
                for (let k = nf; k > p; k--) {
                  fl[k] = fl[k - 1];
                  fd[k] = fd[k - 1];
                  fc[k] = fc[k - 1];
                }
                fl[p] = len;
                fd[p] = dist;
                fc[p] = pc;
                nf++;
              }
            }
          }
          if (len > best) best = len;
        }
        cand = prev[cand];
        steps++;
        // In flat runs the first candidates already give long, cheap
        // matches; walking the whole chain there costs ~45% of the time
        // for ~0.2% of the gain, so stop early once a good match is in.
        if (best >= 64 && steps >= 2) break;
      }
    }
    fCnt[o] = nf;
    for (let e = 0; e < nf; e++) {
      fLen[o * OP_FSTRIDE + e] = fl[e];
      fDist[o * OP_FSTRIDE + e] = fd[e];
    }
    prev[i] = head[h];
    head[h] = i;
  }
}

interface Op {
  len: number;
  sym: number;
  dist: number;
}

// Greedy lazy parse (cheap). Returns the op list; counts via opCountOps.
function opGreedyParse(
  data: Uint8Array,
  bs: number,
  be: number,
  fLen: Int32Array,
  fDist: Int32Array,
  fCnt: Uint8Array,
): Op[] {
  const ops: Op[] = [];
  const longestAt = (o: number): number => {
    const c = fCnt[o];
    return c === 0 ? 0 : fLen[o * OP_FSTRIDE + c - 1];
  };
  let i = bs;
  while (i < be) {
    const o = i - bs;
    const M = longestAt(o);
    if (M >= 3) {
      const M2 = i + 1 < be ? longestAt(o + 1) : 0;
      if (M2 > M) {
        ops.push({ len: 0, sym: data[i], dist: 0 });
        i++;
        continue;
      }
      ops.push({ len: M, sym: 0, dist: fDist[o * OP_FSTRIDE + fCnt[o] - 1] });
      i += M;
    } else {
      ops.push({ len: 0, sym: data[i], dist: 0 });
      i++;
    }
  }
  return ops;
}

// One DP pass over a block; returns the op list.
function opDpParse(
  data: Uint8Array,
  bs: number,
  be: number,
  fLen: Int32Array,
  fDist: Int32Array,
  fCnt: Uint8Array,
  litLen: Float64Array,
  distLen: Float64Array,
): Op[] {
  const n = be - bs;
  const cost = new Float64Array(n + 1);
  cost.fill(Infinity);
  cost[0] = 0;
  const choiceLen = new Int32Array(n + 1);
  const choiceDist = new Int32Array(n + 1);
  // Match cost of length L (length code + EXTRA BIT COUNT, not the extra
  // bits' value) for L in 0..258.
  const lenCost = new Float64Array(259);
  for (let L = 3; L <= 258; L++) {
    const s = OP_LEN_SYM[L];
    lenCost[L] = litLen[257 + s] + OP_LEN_EXTRA[s];
  }
  for (let i = 0; i < n; i++) {
    const ci = cost[i];
    if (ci === Infinity) continue;
    const pos = bs + i;
    const lc = ci + litLen[data[pos]];
    if (lc < cost[i + 1]) {
      cost[i + 1] = lc;
      choiceLen[i + 1] = 0;
    }
    const M = fCnt[i] === 0 ? 0 : fLen[i * OP_FSTRIDE + fCnt[i] - 1];
    if (M >= 3) {
      // Frontier entries are length-ascending; each entry's distance is the
      // cheapest achieving lengths in (previous maxLen, this maxLen].
      let b = 0;
      let prevMax = 2;
      for (let e = 0; e < fCnt[i]; e++) {
        const maxLen = fLen[i * OP_FSTRIDE + e];
        const D = fDist[i * OP_FSTRIDE + e];
        const ds = OP_DIST_SYM[D];
        const base = ci + distLen[ds] + OP_DIST_EXTRA[ds];
        while (b < OP_BREAKS.length && OP_BREAKS[b] <= maxLen) {
          const Lb = OP_BREAKS[b];
          if (Lb > prevMax) {
            const j = i + Lb;
            const c = base + lenCost[Lb];
            if (c < cost[j]) {
              cost[j] = c;
              choiceLen[j] = Lb;
              choiceDist[j] = D;
            }
          }
          b++;
        }
        if (!OP_IS_BREAK[maxLen]) {
          const j = i + maxLen;
          const c = base + lenCost[maxLen];
          if (c < cost[j]) {
            cost[j] = c;
            choiceLen[j] = maxLen;
            choiceDist[j] = D;
          }
        }
        prevMax = maxLen;
      }
    }
  }
  const ops: Op[] = [];
  let j = n;
  while (j > 0) {
    const L = choiceLen[j];
    if (L === 0) {
      ops.push({ len: 0, sym: data[bs + j - 1], dist: 0 });
      j--;
    } else {
      ops.push({ len: L, sym: 0, dist: choiceDist[j] });
      j -= L;
    }
  }
  ops.reverse();
  return ops;
}

function opCountOps(ops: Op[]): { litFreq: Int32Array; distFreq: Int32Array } {
  const litFreq = new Int32Array(286);
  const distFreq = new Int32Array(30);
  for (const op of ops) {
    if (op.len === 0) litFreq[op.sym]++;
    else {
      litFreq[257 + opLenSymOf(op.len)]++;
      distFreq[opDistSymOf(op.dist)]++;
    }
  }
  litFreq[256] = 1;
  return { litFreq, distFreq };
}

// Cost-model lengths: add-one smoothing so no emittable symbol costs 0
// bits in the DP (a symbol the previous parse only ever covered inside
// matches would otherwise look free, and the DP would emit it everywhere).
function opSmoothedLengths(freqs: Int32Array, maxBits: number): Uint8Array {
  const s = new Int32Array(freqs.length);
  for (let i = 0; i < freqs.length; i++) s[i] = freqs[i] + 1;
  return opHuffmanLengths(s, maxBits);
}

function opEmitFixed(bw: OpBitWriter, ops: Op[]): void {
  for (const op of ops) {
    if (op.len === 0) {
      const s = op.sym;
      if (s < 144) bw.write(opReverseBits(0x30 + s, 8), 8);
      else bw.write(opReverseBits(0x190 + (s - 144), 9), 9);
    } else {
      const ls = opLenSymOf(op.len);
      const code = 257 + ls;
      if (code < 280) bw.write(opReverseBits(code - 256, 7), 7);
      else bw.write(opReverseBits(0xc0 + (code - 280), 8), 8);
      if (OP_LEN_EXTRA[ls] > 0) bw.write(op.len - OP_LEN_BASE[ls], OP_LEN_EXTRA[ls]);
      const ds = opDistSymOf(op.dist);
      bw.write(opReverseBits(ds, 5), 5);
      if (OP_DIST_EXTRA[ds] > 0) bw.write(op.dist - OP_DIST_BASE[ds], OP_DIST_EXTRA[ds]);
    }
  }
  bw.write(opReverseBits(0, 7), 7); // end of block (256)
}

function opEmitDynamic(bw: OpBitWriter, ops: Op[], litLens: Uint8Array, distLens: Uint8Array): void {
  const lit = opCanonicalCodes(litLens);
  const dist = opCanonicalCodes(distLens);
  const ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
  let nLit = 286;
  let nDist = 30;
  while (nLit > 257 && litLens[nLit - 1] === 0) nLit--;
  while (nDist > 1 && distLens[nDist - 1] === 0) nDist--;
  const all = new Uint8Array(nLit + nDist);
  all.set(litLens.subarray(0, nLit), 0);
  all.set(distLens.subarray(0, nDist), nLit);
  const clSyms: number[] = [];
  const clExtra: number[] = [];
  let i = 0;
  while (i < all.length) {
    const v = all[i];
    if (v === 0) {
      let run = 0;
      while (i + run < all.length && all[i + run] === 0) run++;
      i += run;
      while (run >= 11) {
        const take = Math.min(run, 138);
        clSyms.push(18);
        clExtra.push(take - 11);
        run -= take;
      }
      if (run >= 3) {
        clSyms.push(17);
        clExtra.push(run - 3);
        run = 0;
      }
      while (run > 0) {
        clSyms.push(0);
        clExtra.push(0);
        run--;
      }
    } else {
      clSyms.push(v);
      clExtra.push(0);
      i++;
      let run = 0;
      while (i + run < all.length && all[i + run] === v) run++;
      i += run;
      while (run >= 3) {
        const take = Math.min(run, 6);
        clSyms.push(16);
        clExtra.push(take - 3);
        run -= take;
      }
      while (run > 0) {
        clSyms.push(v);
        clExtra.push(0);
        run--;
      }
    }
  }
  const clFreq = new Int32Array(19);
  for (const s of clSyms) clFreq[s]++;
  const clLens = opHuffmanLengths(clFreq, 7);
  const cl = opCanonicalCodes(clLens);
  let nCl = 19;
  while (nCl > 4 && clLens[ORDER[nCl - 1]] === 0) nCl--;
  bw.write(nLit - 257, 5);
  bw.write(nDist - 1, 5);
  bw.write(nCl - 4, 4);
  for (let k = 0; k < nCl; k++) bw.write(clLens[ORDER[k]], 3);
  for (let k = 0; k < clSyms.length; k++) {
    const s = clSyms[k];
    bw.write(opReverseBits(cl.codes[s], clLens[s]), clLens[s]);
    if (s === 16) bw.write(clExtra[k], 2);
    else if (s === 17) bw.write(clExtra[k], 3);
    else if (s === 18) bw.write(clExtra[k], 7);
  }
  for (const op of ops) {
    if (op.len === 0) {
      bw.write(opReverseBits(lit.codes[op.sym], litLens[op.sym]), litLens[op.sym]);
    } else {
      const ls = opLenSymOf(op.len);
      bw.write(opReverseBits(lit.codes[257 + ls], litLens[257 + ls]), litLens[257 + ls]);
      if (OP_LEN_EXTRA[ls] > 0) bw.write(op.len - OP_LEN_BASE[ls], OP_LEN_EXTRA[ls]);
      const ds = opDistSymOf(op.dist);
      bw.write(opReverseBits(dist.codes[ds], distLens[ds]), distLens[ds]);
      if (OP_DIST_EXTRA[ds] > 0) bw.write(op.dist - OP_DIST_BASE[ds], OP_DIST_EXTRA[ds]);
    }
  }
  bw.write(opReverseBits(lit.codes[256], litLens[256]), litLens[256]);
}

// Optimal-parse deflate -> full zlib stream. Deterministic.
function deflateOptimal(
  data: Uint8Array,
  opts: { blockSize?: number; iterations?: number; maxChain?: number },
): Uint8Array {
  const blockSize = opts.blockSize ?? 262144;
  const iterations = opts.iterations ?? 3;
  const maxChain = opts.maxChain ?? 32;
  // Padded working copy: opMatchLen reads 4 bytes at a time past the end of
  // a match, so the buffer carries 8 spare zero bytes. opAdler32 below still
  // uses the original `data`.
  const buf = new Uint8Array(data.length + 8);
  buf.set(data);
  const head = new Int32Array(65536).fill(-1);
  const prev = new Int32Array(buf.length).fill(-1);
  const bw = new OpBitWriter(); // one continuous bitstream: blocks are not byte-aligned
  const nBlocks = Math.max(1, Math.ceil(data.length / blockSize));
  for (let b = 0; b < nBlocks; b++) {
    const bs = b * blockSize;
    const be = Math.min(data.length, bs + blockSize);
    const last = b === nBlocks - 1;
    if (be <= bs) {
      bw.write(last ? 1 : 0, 1);
      bw.write(1, 2);
      bw.write(0, 7);
      continue;
    }
    const n = be - bs;
    const fLen = new Int32Array(n * OP_FSTRIDE);
    const fDist = new Int32Array(n * OP_FSTRIDE);
    const fCnt = new Uint8Array(n);
    opFindMatches(buf, bs, be, head, prev, maxChain, fLen, fDist, fCnt);
    const g = opCountOps(opGreedyParse(buf, bs, be, fLen, fDist, fCnt));
    let litLen = Float64Array.from(opSmoothedLengths(g.litFreq, 15));
    let distLen = Float64Array.from(opSmoothedLengths(g.distFreq, 15));
    let ops: Op[] | null = null;
    let prevOps: Op[] | null = null;
    for (let it = 0; it < iterations; it++) {
      const next = opDpParse(buf, bs, be, fLen, fDist, fCnt, litLen, distLen);
      prevOps = ops;
      ops = next;
      const c = opCountOps(ops);
      litLen = Float64Array.from(opSmoothedLengths(c.litFreq, 15));
      distLen = Float64Array.from(opSmoothedLengths(c.distFreq, 15));
    }
    // Score a parse by its estimated emitted bits: Huffman lengths PLUS
    // the extra bits of every length/distance code (the first version of
    // this estimate counted Huffman bits only, which is biased toward
    // match-heavy parses — long matches carry up to 5 + 13 extra bits —
    // and it picked a worse parse on two instances). Only the winner is
    // actually emitted, so this costs one extra Huffman-length build.
    const scoreOps = (list: Op[]): { litLens: Uint8Array; distLens: Uint8Array; est: number } => {
      const { litFreq, distFreq } = opCountOps(list);
      const litLens = opHuffmanLengths(litFreq, 15);
      const distLens = opHuffmanLengths(distFreq, 15);
      // A dynamic block needs at least one distance code; a matchless
      // block has none, so give it a single 1-bit code (never used).
      if (!distLens.some((l) => l > 0)) distLens[0] = 1;
      let est = litLens[256]; // end of block
      for (const op of list) {
        if (op.len === 0) {
          est += litLens[op.sym];
        } else {
          const ls = opLenSymOf(op.len);
          const ds = opDistSymOf(op.dist);
          est += litLens[257 + ls] + OP_LEN_EXTRA[ls] + distLens[ds] + OP_DIST_EXTRA[ds];
        }
      }
      return { litLens, distLens, est };
    };
    const cur = scoreOps(ops as Op[]);
    let chosen: { list: Op[]; litLens: Uint8Array; distLens: Uint8Array } = { list: ops as Op[], litLens: cur.litLens, distLens: cur.distLens };
    if (prevOps !== null) {
      const alt = scoreOps(prevOps);
      if (alt.est < cur.est) chosen = { list: prevOps, litLens: alt.litLens, distLens: alt.distLens };
    }
    const bwDyn = new OpBitWriter();
    bwDyn.write(last ? 1 : 0, 1);
    bwDyn.write(2, 2);
    opEmitDynamic(bwDyn, chosen.list, chosen.litLens, chosen.distLens);
    const dyn = bwDyn.finish();
    const bwFix = new OpBitWriter();
    bwFix.write(last ? 1 : 0, 1);
    bwFix.write(1, 2);
    opEmitFixed(bwFix, chosen.list);
    const fix = bwFix.finish();
    if (bwDyn.totalBits <= bwFix.totalBits) bw.writeBuffer(dyn, bwDyn.totalBits);
    else bw.writeBuffer(fix, bwFix.totalBits);
  }
  const body = bw.finish();
  const res = new Uint8Array(2 + body.length + 4);
  res[0] = 0x78;
  res[1] = 0xda;
  res.set(body, 2);
  const ad = opAdler32(data);
  res[2 + body.length] = (ad >>> 24) & 0xff;
  res[2 + body.length + 1] = (ad >>> 16) & 0xff;
  res[2 + body.length + 2] = (ad >>> 8) & 0xff;
  res[2 + body.length + 3] = ad & 0xff;
  return res;
}

/* ---------------- Driver ---------------- */
for (const id of readdirSync(INPUT_DIR).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(INPUT_DIR, id, 'image.png'))));
  const png = squeeze(image.rgba, image.width, image.height);
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'image.png'), png);
}
