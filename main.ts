// png-squeeze-01 entry: lossless PNG recompression, Node builtins only.
//
// Strategy (the house baseline is fixed Paeth + zlib 9 on RGBA; we must beat
// its score, so we keep its trick and add three more):
//  1. Colour-type reduction where it is exact: grey -> type 0, grey+alpha ->
//     type 4, opaque -> type 2, a single transparent RGB -> type 2 + tRNS,
//     and <= 256 distinct RGBA colours -> type 3 palette + tRNS. A fully
//     transparent pixel's RGB is preserved (palette keys are full RGBA, and
//     the tRNS route is only used when every transparent pixel shares one
//     RGB and all other pixels are opaque).
//  2. Per-row filter choice: every row tries all five filters and keeps the
//     one with the least signed-byte sum (the checker's own heuristic); a
//     fixed-Paeth rendering is also built, and both are deflated.
//  3. zlib level 9 under two strategies (default and Z_FILTERED); the
//     smallest complete PNG wins. Deterministic: same input, same bytes.
// A wall-clock guard drops the extra deflate passes late in the 60 s budget
// so a slow set still finishes.

import { deflateSync, constants as ZC } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const START = Date.now();
const SOFT_DEADLINE_MS = 38_000; // past this, one deflate pass per image
const HARD_DEADLINE_MS = 52_000; // past this, fastest path only

// ---------------------------------------------------------------- PNG bits
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
const SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
function pngOf(chunks) {
  let size = SIG.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIG, 0);
  let at = SIG.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    for (let i = 0; i < 4; i++) out[at + 4 + i] = type.charCodeAt(i);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}
function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

// ---------------------------------------------------------------- decoding
// The inputs are stored PNGs (colour type 6, filter 0 rows), but the decoder
// below unfilters any row filter so it does not rely on that.
import { inflateSync } from 'node:zlib';
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}
function decodeRgba(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8, width = 0, height = 0, colourType = -1;
  const idat = [];
  while (at < bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    if (type === 'IHDR') {
      width = view.getUint32(at + 8);
      height = view.getUint32(at + 12);
      colourType = bytes[at + 8 + 9];
    } else if (type === 'IDAT') idat.push(data);
    at += 12 + len;
  }
  if (colourType !== 6) throw new Error(`input colour type ${colourType}, expected 6`);
  const stride = width * 4;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  const rgba = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1, o = y * stride, p = o - stride;
    if (ft === 0) rgba.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) for (let i = 0; i < stride; i++) rgba[o + i] = raw[src + i] + (i >= 4 ? rgba[o + i - 4] : 0);
    else if (ft === 2) for (let i = 0; i < stride; i++) rgba[o + i] = raw[src + i] + (y > 0 ? rgba[p + i] : 0);
    else if (ft === 3) for (let i = 0; i < stride; i++) rgba[o + i] = raw[src + i] + (((i >= 4 ? rgba[o + i - 4] : 0) + (y > 0 ? rgba[p + i] : 0)) >> 1);
    else if (ft === 4) for (let i = 0; i < stride; i++) {
      const a = i >= 4 ? rgba[o + i - 4] : 0, b = y > 0 ? rgba[p + i] : 0, c = y > 0 && i >= 4 ? rgba[p + i - 4] : 0;
      rgba[o + i] = raw[src + i] + paeth(a, b, c);
    } else throw new Error(`row ${y} filter ${ft}`);
  }
  return { rgba, width, height };
}

// ---------------------------------------------------------------- filters
function filterRowInto(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) { out.set(cur); return; }
  if (type === 1) { for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0); return; }
  if (type === 2) { for (let i = 0; i < n; i++) out[i] = cur[i] - (prev ? prev[i] : 0); return; }
  if (type === 3) { for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev ? prev[i] : 0)) >> 1); return; }
  for (let i = 0; i < n; i++) {
    const a = i >= bpp ? cur[i - bpp] : 0, b = prev ? prev[i] : 0, c = prev && i >= bpp ? prev[i - bpp] : 0;
    out[i] = cur[i] - paeth(a, b, c);
  }
}
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) { const v = row[i]; s += v < 128 ? v : 256 - v; }
  return s;
}
/** Filtered raw rows: mode 'minsum' chooses per row, a number fixes the filter. */
function filterImage(samples, width, height, bpp, mode) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trials = mode === 'minsum' ? Array.from({ length: 5 }, () => new Uint8Array(stride)) : null;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const base = y * (stride + 1);
    if (trials) {
      let best = Infinity, bt = 0;
      for (let t = 0; t < 5; t++) {
        filterRowInto(t, cur, prev, bpp, trials[t]);
        const s = signedSum(trials[t]);
        if (s < best) { best = s; bt = t; }
      }
      raw[base] = bt;
      raw.set(trials[bt], base + 1);
    } else {
      raw[base] = mode;
      filterRowInto(mode, cur, prev, bpp, raw.subarray(base + 1, base + 1 + stride));
    }
  }
  return raw;
}

// ---------------------------------------------------------------- encoding
function encode(rgba, width, height) {
  const npix = width * height;
  // One pass of analysis.
  const counts = new Map();
  let allGrey = true, allOpaque = true, partialAlpha = false;
  const transparentRgbs = new Set();
  for (let i = 0; i < npix; i++) {
    const o = i * 4;
    const r = rgba[o], g = rgba[o + 1], b = rgba[o + 2], a = rgba[o + 3];
    if (r !== g || g !== b) allGrey = false;
    if (a !== 255) {
      allOpaque = false;
      if (a !== 0) partialAlpha = true;
      else transparentRgbs.add((r << 16) | (g << 8) | b);
    }
    const key = ((r * 256 + g) * 256 + b) * 256 + a;
    counts.set(key, (counts.get(key) ?? 0) + 1);
    if (counts.size > 256 && !allGrey && allOpaque) {
      // No palette, no grey route left to decide by counts; still need the
      // remaining flags, so keep scanning but stop growing the map.
    }
  }

  // Build every exact representation that applies; the smallest deflated
  // result wins. Palette order matters: frequency order clusters flat
  // screenshots, value order keeps gradients filter-friendly.
  const candidates = [];
  if (counts.size <= 256) {
    const byFreq = [...counts.entries()].sort((x, y) => y[1] - x[1]).map(([k]) => k);
    const byValue = [...counts.keys()].sort((x, y) => x - y);
    const orders = byValue.every((k, i) => k === byFreq[i]) ? [byFreq] : [byFreq, byValue];
    for (const entries of orders) {
      const indexOf = new Map(entries.map((k, i) => [k, i]));
      const plte = new Uint8Array(entries.length * 3);
      const alphas = new Uint8Array(entries.length);
      entries.forEach((k, i) => {
        const a = k % 256, b = ((k / 256) | 0) % 256, g = ((k / 65536) | 0) % 256, r = (k / 16777216) | 0;
        plte[i * 3] = r; plte[i * 3 + 1] = g; plte[i * 3 + 2] = b;
        alphas[i] = a;
      });
      let tlen = alphas.length;
      while (tlen > 0 && alphas[tlen - 1] === 255) tlen--;
      const samples = new Uint8Array(npix);
      for (let i = 0; i < npix; i++) {
        const o = i * 4;
        samples[i] = indexOf.get(((rgba[o] * 256 + rgba[o + 1]) * 256 + rgba[o + 2]) * 256 + rgba[o + 3]);
      }
      candidates.push({ colourType: 3, bpp: 1, samples, plte, trns: tlen > 0 ? alphas.slice(0, tlen) : null });
    }
  }
  if (allGrey && allOpaque) {
    const samples = new Uint8Array(npix);
    for (let i = 0; i < npix; i++) samples[i] = rgba[i * 4];
    candidates.push({ colourType: 0, bpp: 1, samples, plte: null, trns: null });
  } else if (allGrey) {
    const samples = new Uint8Array(npix * 2);
    for (let i = 0; i < npix; i++) { samples[i * 2] = rgba[i * 4]; samples[i * 2 + 1] = rgba[i * 4 + 3]; }
    candidates.push({ colourType: 4, bpp: 2, samples, plte: null, trns: null });
  } else if (allOpaque) {
    const samples = new Uint8Array(npix * 3);
    for (let i = 0, j = 0; i < npix; i++, j += 3) {
      samples[j] = rgba[i * 4]; samples[j + 1] = rgba[i * 4 + 1]; samples[j + 2] = rgba[i * 4 + 2];
    }
    candidates.push({ colourType: 2, bpp: 3, samples, plte: null, trns: null });
  } else if (!partialAlpha && transparentRgbs.size === 1) {
    const key = [...transparentRgbs][0];
    const trns = new Uint8Array(6);
    trns[1] = (key >> 16) & 255; trns[3] = (key >> 8) & 255; trns[5] = key & 255;
    const samples = new Uint8Array(npix * 3);
    for (let i = 0, j = 0; i < npix; i++, j += 3) {
      samples[j] = rgba[i * 4]; samples[j + 1] = rgba[i * 4 + 1]; samples[j + 2] = rgba[i * 4 + 2];
    }
    candidates.push({ colourType: 2, bpp: 3, samples, plte: null, trns });
  }
  if (candidates.length === 0 || !allOpaque && !allGrey && counts.size > 256 && (partialAlpha || transparentRgbs.size !== 1)) {
    candidates.push({ colourType: 6, bpp: 4, samples: rgba, plte: null, trns: null });
  }

  let best = null;
  for (const cand of candidates) {
    const elapsed = Date.now() - START;
    const raws = [filterImage(cand.samples, width, height, cand.bpp, 'minsum')];
    if (elapsed < HARD_DEADLINE_MS) raws.push(filterImage(cand.samples, width, height, cand.bpp, 4));
    for (const raw of raws) {
      const strategies = elapsed < SOFT_DEADLINE_MS ? [ZC.Z_DEFAULT_STRATEGY, ZC.Z_FILTERED] : [ZC.Z_DEFAULT_STRATEGY];
      for (const strategy of strategies) {
        const idat = deflateSync(raw, { level: 9, strategy });
        const total = 57 + (cand.plte ? cand.plte.length + 12 : 0) + (cand.trns ? cand.trns.length + 12 : 0) + idat.length;
        if (best === null || total < best.total) best = { total, idat, cand };
      }
    }
  }
  const { cand } = best;
  const head = [['IHDR', ihdrOf(width, height, cand.colourType)]];
  if (cand.plte) head.push(['PLTE', cand.plte]);
  if (cand.trns) head.push(['tRNS', cand.trns]);
  return pngOf([...head, ['IDAT', new Uint8Array(best.idat)], ['IEND', new Uint8Array(0)]]);
}

// ---------------------------------------------------------------- driver
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const { rgba, width, height } = decodeRgba(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), encode(rgba, width, height));
}
