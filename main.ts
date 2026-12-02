// Nonogram -> interval-offset SAT. Run with: node main.ts
// This file intentionally uses the JavaScript subset supported by Node 22.
"use strict";

const { readFileSync, writeFileSync, mkdirSync } = require("node:fs");
const { join } = require("node:path");
const YES = -2, NO = -1;
const DECISION = -1, STOP = -2, BINARY_CONFLICT = -3, OK = -1;
const LEN = 0xffff;

function readPuzzle(text) {
  const lines = text.trim().split(/\r?\n/);
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  if (!Number.isInteger(w) || !Number.isInteger(h) || w < 1 || h < 1 ||
      lines.length !== 1 + h + w) throw new Error("invalid puzzle dimensions");
  const clues = lines.slice(1).map((s, i) => {
    const a = s.trim().split(/\s+/).map(Number);
    if (a.length === 1 && a[0] === 0) return [];
    if (a.some(x => !Number.isInteger(x) || x < 1) ||
        a.reduce((s, x) => s + x, a.length - 1) > (i < h ? w : h))
      throw new Error("invalid clue");
    return a;
  });
  return { w, h, clues };
}

class Formula {
  constructor(n) {
    this.n = n;
    this.unit = [];
    this.binary = [];
    this.tri = [];
    this.lines = [];
    this.inconsistent = false;
  }
  clause(a, b = NO, c = NO) {
    if (a === YES || b === YES || c === YES) return;
    if (a === NO) {
      if (b === NO) { a = c; c = NO; }
      else { a = b; b = c; c = NO; }
    }
    if (b === NO) { b = c; c = NO; }
    if (a === NO) { this.inconsistent = true; return; }
    if (b === NO) this.unit.push(a);
    else if (c === NO) this.binary.push(a, b);
    else this.tri.push(a, b, c);
  }
}

function encode(p, orientation = 0) {
  const { w, h, clues } = p;
  const f = new Formula(w * h);
  for (let i = 0; i < h + w; i++) {
    let ii = i;
    if (orientation & 1) {
      if (i < w) ii = h + i;
      else ii = i - w;
    }
    const isRow = ii < h;
    const n = isRow ? w : h;
    const flip = isRow ? orientation & 2 : orientation & 4;
    const x = Array.from({ length: n }, (_, j) => {
      const k = flip ? n - j - 1 : j;
      return 2 * (isRow ? ii * w + k : k * w + ii - h);
    });
    const clue = flip ? clues[ii].slice().reverse() : clues[ii];
    f.lines.push({ row: isRow, cells: x, clue, first: f.n });
    if (!clue.length) {
      for (const lit of x) f.clause(lit ^ 1);
      continue;
    }
    const m = clue.length;
    // Start of run k is base[k] + a_k. The optional spaces are encoded
    // by thresholds U(k,d) = (a_k >= d), with a_0 <= ... <= a_(m-1).
    const slack = n + 1 - clue.reduce((a, b) => a + b + 1, 0);
    const first = f.n;
    f.n += slack * m;
    const threshold = (k, d) => d <= 0 ? YES : d > slack ? NO :
      2 * (first + k * slack + d - 1);
    const base = new Int32Array(m);
    for (let k = 1; k < m; k++) base[k] = base[k - 1] + clue[k - 1] + 1;
    for (let k = 0; k < m; k++) {
      for (let d = 1; d <= slack; d++) {
        const u = threshold(k, d);
        if (d < slack) f.clause(threshold(k, d + 1) ^ 1, u);
        if (k + 1 < m) f.clause(u ^ 1, threshold(k + 1, d));
      }
    }
    // A pixel is black if it lies inside any run, and white if it lies
    // in any gap (including the two end gaps). The intervals partition
    // the line, so only these implications are needed, not an AMO.
    for (let j = 0; j < n; j++) {
      const q = x[j];
      f.clause(threshold(0, j + 1) ^ 1, q ^ 1);
      for (let k = 0; k < m; k++) {
        const beyond = threshold(k, j - base[k] - clue[k] + 1);
        const ahead = threshold(k, j - base[k] + 1);
        f.clause(beyond ^ 1, ahead, q);
        const next = k + 1 < m ? threshold(k + 1, j - base[k + 1] + 1) : YES;
        f.clause(beyond, next ^ 1, q ^ 1);
      }
    }
  }
  return f;
}

class Solver {
  constructor(f, cells) {
    this.n = f.n;
    this.cells = cells;
    const nv = f.n, nl = nv * 2;
    this.value = new Int8Array(nl);
    this.phase = new Int8Array(nv);
    this.level = new Int32Array(nv);
    this.why = new Int32Array(nv);
    this.trail = new Int32Array(nv);
    this.limits = new Int32Array(nv + 1);
    this.q = this.top = this.depth = 0;
    this.score = new Float64Array(nv);
    this.heap = new Int32Array(nv + 1);
    this.pos = new Int32Array(nv);
    this.hsize = nv;
    this.step = 1;
    this.tag = 0;
    this.seen = new Int32Array(nv);
    this.member = new Int32Array(nv);
    this.minCache = new Int32Array(nv);
    this.levelSeen = new Int32Array(nv + 1);
    this.learn = new Int32Array(nv + 1);
    this.arena = new Int32Array(Math.max(65536, 2 * f.tri.length + 4096));
    this.end = 0;
    this.learnts = [];
    this.watches = Array.from({ length: nl }, () => []);
    this.learntStart = new Int32Array(nl);
    this.learntTo = [0];
    this.learntNext = [0];
    this.badA = this.badB = -1;
    this.effort = this.conflicts = this.decisions = 0;
    this.reduceAt = 1600;
    this.restartAt = 24;
    this.fastGlue = this.slowGlue = 0;

    const bc = new Int32Array(nl + 1);
    for (const l of f.binary) bc[l + 1]++;
    for (let i = 1; i <= nl; i++) bc[i] += bc[i - 1];
    const bs = new Int32Array(f.binary.length), next = bc.slice();
    for (let i = 0; i < f.binary.length; i += 2) {
      const a = f.binary[i], b = f.binary[i + 1];
      bs[next[a]++] = b;
      bs[next[b]++] = a;
    }
    this.binStart = bc;
    this.binTo = bs;

    // For short immutable input clauses, index all three occurrences.
    // This avoids relocating tens of thousands of watches. Learned
    // clauses (whose lengths vary) use two watched literals.
    const tc = new Int32Array(nl + 1);
    for (const l of f.tri) tc[l + 1] += 3;
    for (let i = 1; i <= nl; i++) tc[i] += tc[i - 1];
    const ts = new Int32Array(3 * f.tri.length);
    const tnext = tc.slice();
    const arena = this.arena;
    for (let i = 0; i < f.tri.length; i += 3) {
      const a = f.tri[i], b = f.tri[i + 1], c = f.tri[i + 2];
      const off = this.end;
      arena[off] = 3; arena[off + 1] = a; arena[off + 2] = b; arena[off + 3] = c;
      this.end += 4;
      let k = tnext[a]; ts[k] = b; ts[k + 1] = c; ts[k + 2] = off; tnext[a] += 3;
      k = tnext[b]; ts[k] = a; ts[k + 1] = c; ts[k + 2] = off; tnext[b] += 3;
      k = tnext[c]; ts[k] = a; ts[k + 1] = b; ts[k + 2] = off; tnext[c] += 3;
    }
    this.originalEnd = this.end;
    this.triStart = tc;
    this.triTo = ts;
    for (let v = 0; v < nv; v++) {
      this.heap[v + 1] = v;
      this.pos[v] = v + 1;
      this.phase[v] = 1;
    }
    this.bad = f.inconsistent;
    for (const l of f.unit) {
      if (this.value[l] === -1) this.bad = true;
      if (this.value[l] === 0) this.set(l, DECISION);
    }
  }

  higher(a, b) {
    const s = this.score;
    return s[a] > s[b] || (s[a] === s[b] && a < b);
  }
  down(p) {
    const h = this.heap, pos = this.pos, len = this.hsize, v = h[p];
    while (p * 2 <= len) {
      let k = p * 2;
      if (k < len && this.higher(h[k + 1], h[k])) k++;
      if (!this.higher(h[k], v)) break;
      h[p] = h[k]; pos[h[p]] = p;
      p = k;
    }
    h[p] = v; pos[v] = p;
  }
  up(p) {
    const h = this.heap, pos = this.pos, v = h[p];
    while (p > 1) {
      const k = p >>> 1;
      if (!this.higher(v, h[k])) break;
      h[p] = h[k]; pos[h[p]] = p;
      p = k;
    }
    h[p] = v; pos[v] = p;
  }
  bestFree() {
    const h = this.heap, pos = this.pos, value = this.value;
    while (this.hsize) {
      const v = h[1];
      if (value[v * 2] === 0) return v;
      pos[v] = 0;
      const z = h[this.hsize--];
      if (this.hsize) { h[1] = z; this.down(1); }
    }
    return -1;
  }
  set(lit, reason) {
    const v = lit >>> 1;
    this.value[lit] = 1;
    this.value[lit ^ 1] = -1;
    this.level[v] = this.depth;
    this.why[v] = reason;
    this.phase[v] = lit & 1;
    this.trail[this.top++] = lit;
  }
  undo(level) {
    if (this.depth <= level) return;
    const end = this.limits[level];
    const value = this.value, trail = this.trail, pos = this.pos, heap = this.heap;
    for (let i = this.top - 1; i >= end; i--) {
      const v = trail[i] >>> 1, l = v * 2;
      value[l] = value[l + 1] = 0;
      if (!pos[v]) { const j = ++this.hsize; heap[j] = v; this.up(j); }
    }
    this.q = this.top = end;
    this.depth = level;
  }

  propagate(cap) {
    const value = this.value, arena = this.arena;
    const bs = this.binStart, bt = this.binTo, ts = this.triStart, tt = this.triTo;
    const db = this.learntStart, dn = this.learntNext, dt = this.learntTo;
    const watches = this.watches, trail = this.trail;
    let q = this.q, effort = this.effort;
    while (q < this.top) {
      const f = trail[q++] ^ 1;
      const sb = bs[f], eb = bs[f + 1], st = ts[f], et = ts[f + 1];
      effort += 6 + (eb - sb) + (et - st);
      for (let k = sb; k < eb; k++) {
        const b = bt[k], val = value[b];
        if (val === 1) continue;
        if (val === 0) this.set(b, -2 - f);
        else {
          this.q = q; this.effort = effort; this.badA = f; this.badB = b;
          return BINARY_CONFLICT;
        }
      }
      for (let k = db[f]; k; k = dn[k]) {
        effort += 2;
        const b = dt[k], val = value[b];
        if (val === 1) continue;
        if (val === 0) this.set(b, -2 - f);
        else {
          this.q = q; this.effort = effort; this.badA = f; this.badB = b;
          return BINARY_CONFLICT;
        }
      }
      for (let k = st; k < et; k += 3) {
        const a = tt[k], av = value[a];
        if (av === 1) continue;
        const b = tt[k + 1], bv = value[b];
        if (av === -1) {
          if (bv === 0) this.set(b, tt[k + 2]);
          else if (bv === -1) {
            this.q = q; this.effort = effort;
            return tt[k + 2];
          }
        } else if (bv === -1) this.set(a, tt[k + 2]);
      }
      const list = watches[f], n = list.length;
      if (n !== 0) {
        effort += n;
        let t = 0;
        for (let j = 0; j < n; j += 2) {
          const off = list[j], block = list[j + 1];
          const head = arena[off];
          if (head < 0) continue;
          if (value[block] === 1) { list[t++] = off; list[t++] = block; continue; }
          const r = off + 1, s = off + 2;
          if (arena[r] === f) { arena[r] = arena[s]; arena[s] = f; }
          const a = arena[r], av = value[a];
          if (av === 1) { list[t++] = off; list[t++] = a; continue; }
          const end = off + 1 + (head & LEN);
          let k = off + 3;
          while (k < end && value[arena[k]] === -1) k++;
          effort += k - off - 2;
          if (k < end) {
            const b = arena[k];
            arena[s] = b; arena[k] = f;
            watches[b].push(off, a);
            continue;
          }
          list[t++] = off; list[t++] = a;
          if (av === 0) this.set(a, off);
          else {
            for (let k = j + 2; k < n; k++) list[t++] = list[k];
            list.length = t; this.q = q; this.effort = effort;
            return off;
          }
        }
        list.length = t;
      }
      if (effort >= cap) { this.q = q; this.effort = effort; return STOP; }
    }
    this.q = q; this.effort = effort;
    return OK;
  }

  bump(v) {
    this.score[v] += this.step;
    if (this.pos[v]) this.up(this.pos[v]);
  }

  removable(v, tag, mask, depth) {
    const reason = this.why[v];
    if (reason === DECISION || depth === 36) return false;
    const arena = this.arena, member = this.member, levels = this.level, cached = this.minCache;
    if (reason < DECISION) {
      const a = (-2 - reason) >>> 1;
      if (levels[a] === 0 || member[a] === tag || cached[a] === tag) return true;
      if (cached[a] === -tag || ((1 << levels[a]) & mask) === 0) return false;
      const good = this.removable(a, tag, mask, depth + 1);
      cached[a] = good ? tag : -tag;
      return good;
    }
    const end = reason + 1 + (arena[reason] & LEN);
    for (let k = reason + 1; k < end; k++) {
      const a = arena[k] >>> 1;
      if (a === v || levels[a] === 0 || member[a] === tag || cached[a] === tag) continue;
      if (cached[a] === -tag || ((1 << levels[a]) & mask) === 0) return false;
      const good = this.removable(a, tag, mask, depth + 1);
      cached[a] = good ? tag : -tag;
      if (!good) return false;
    }
    return true;
  }

  analyze(conf) {
    const tag = ++this.tag;
    const depth = this.depth, seen = this.seen, levels = this.level, arena = this.arena;
    const trail = this.trail, learned = this.learn, member = this.member, lvlSeen = this.levelSeen;
    let open = 0, num = 1, p = -1, v = -1, k = this.top - 1, effort = 0;
    for (;;) {
      let start, end, a0 = -1, a1 = -1;
      if (p < 0 && conf === BINARY_CONFLICT) {
        start = 0; end = 2; a0 = this.badA; a1 = this.badB;
      } else if (conf < 0) {
        start = 0; end = 1; a0 = -2 - conf;
      } else {
        start = conf + 1; end = start + (arena[conf] & LEN);
      }
      effort += 2 * (end - start);
      for (let i = start; i < end; i++) {
        const lit = conf >= 0 ? arena[i] : (i === 0 ? a0 : a1);
        const a = lit >>> 1, lv = levels[a];
        if (!lv || a === v || seen[a] === tag) continue;
        seen[a] = tag; this.bump(a);
        if (lv === depth) open++;
        else learned[num++] = lit;
      }
      do { p = trail[k--]; v = p >>> 1; } while (seen[v] !== tag);
      if (--open === 0) break;
      conf = this.why[v];
    }
    learned[0] = p ^ 1;

    if (num > 2) {
      let mask = 0;
      for (let j = 0; j < num; j++) {
        const a = learned[j] >>> 1;
        member[a] = tag;
        mask |= 1 << levels[a];
      }
      let out = 1;
      for (let j = 1; j < num; j++) {
        const lit = learned[j];
        if (!this.removable(lit >>> 1, tag, mask, 0)) learned[out++] = lit;
      }
      num = out;
    }
    let level = 0, best = 1, glue = 1;
    for (let j = 1; j < num; j++) {
      const l = levels[learned[j] >>> 1];
      if (l > level) { level = l; best = j; }
      if (lvlSeen[l] !== tag) { glue++; lvlSeen[l] = tag; }
    }
    if (best !== 1) {
      const tmp = learned[1]; learned[1] = learned[best]; learned[best] = tmp;
    }
    this.learnSize = num;
    this.glue = glue;
    this.effort += effort + num * 4;
    return level;
  }

  addBinary(a, b) {
    const to = this.learntTo, first = this.learntStart, next = this.learntNext;
    let k = to.length;
    to.push(b, a);
    next.push(first[a], first[b]);
    first[a] = k; first[b] = k + 1;
  }
  addLearned() {
    const size = this.learnSize, a = this.learn[0];
    if (size === 1) return DECISION;
    const b = this.learn[1];
    if (size === 2) { this.addBinary(a, b); return -2 - b; }
    const off = this.end;
    if (off + size + 1 >= this.arena.length) {
      const larger = new Int32Array(Math.max(this.arena.length * 2, off + size + 1));
      larger.set(this.arena);
      this.arena = larger;
    }
    const arena = this.arena;
    arena[off] = size | (Math.min(this.glue, 2047) << 16);
    for (let i = 0; i < size; i++) arena[off + 1 + i] = this.learn[i];
    this.end = off + 1 + size;
    this.watches[a].push(off, b);
    this.watches[b].push(off, a);
    this.learnts.push(off);
    return off;
  }

  reduce() {
    const arena = this.arena, list = this.learnts, value = this.value, why = this.why;
    const candidates = [];
    for (let i = 0, end = list.length - 200; i < end; i++) {
      const off = list[i], head = arena[off];
      if ((head >>> 16) <= 2) continue;
      const a = arena[off + 1], b = arena[off + 2];
      if ((value[a] === 1 && why[a >>> 1] === off) || (value[b] === 1 && why[b >>> 1] === off)) continue;
      candidates.push(off);
    }
    candidates.sort((a, b) => arena[b] - arena[a] || a - b);
    for (let i = 0; i < (candidates.length >>> 1); i++) arena[candidates[i]] |= -2147483648;
    let j = 0;
    for (const off of list) if (arena[off] >= 0) list[j++] = off;
    list.length = j;
    this.effort += candidates.length * 14 + list.length;
    if (this.end - this.originalEnd > 1900000) this.compact();
  }
  compact() {
    const arena = this.arena, first = this.originalEnd;
    const moved = new Int32Array(this.end - first);
    let to = first;
    for (let i = 0; i < this.learnts.length; i++) {
      const off = this.learnts[i], size = (arena[off] & LEN) + 1;
      moved[off - first] = to + 1;
      if (off !== to) arena.copyWithin(to, off, off + size);
      this.learnts[i] = to;
      to += size;
    }
    for (let i = 0; i < this.top; i++) {
      const v = this.trail[i] >>> 1, r = this.why[v];
      if (r >= first) this.why[v] = moved[r - first] - 1;
    }
    for (const list of this.watches) {
      let t = 0;
      for (let j = 0; j < list.length; j += 2) {
        const off = moved[list[j] - first];
        if (off) { list[t++] = off - 1; list[t++] = list[j + 1]; }
      }
      list.length = t;
    }
    this.effort += this.end - first;
    this.end = to;
  }

  restart() {
    const v = this.bestFree();
    let keep = 0;
    while (v >= 0 && keep < this.depth) {
      const decision = this.trail[this.limits[keep]] >>> 1;
      if (!this.higher(decision, v)) break;
      keep++;
    }
    this.undo(keep);
  }

  // A slice ends only between propagation events, with the current trail,
  // watches, learning history and restart schedule intact for resumption.
  run(cap) {
    if (this.bad) return false;
    for (;;) {
      const conf = this.propagate(cap);
      if (conf === STOP) return null;
      if (conf !== OK) {
        if (!this.depth) return false;
        this.conflicts++;
        const back = this.analyze(conf);
        this.undo(back);
        const reason = this.addLearned();
        this.set(this.learn[0], reason);
        this.step *= 1.0526315789473684;
        if (this.step > 1e90) {
          this.step *= 1e-90;
          for (let i = 0; i < this.n; i++) this.score[i] *= 1e-90;
        }
        const glue = this.glue;
        if (this.conflicts === 1) this.fastGlue = this.slowGlue = glue;
        this.fastGlue += 0.10 * (glue - this.fastGlue);
        this.slowGlue += 0.004 * (glue - this.slowGlue);
        if (this.conflicts >= this.reduceAt) {
          this.reduce();
          this.reduceAt += 650 + Math.floor(this.conflicts / 80);
        }
        continue;
      }
      if (this.effort >= cap) return null;
      if (this.conflicts >= this.restartAt &&
          (this.fastGlue > 1.10 * this.slowGlue || this.conflicts - this.restartAt >= 120)) {
        this.restart();
        this.restartAt = this.conflicts + 16;
        this.fastGlue = this.slowGlue;
      }
      if (this.guide) this.guide.maybeRefresh(this);
      const v = this.bestFree();
      if (v < 0) return true;
      this.limits[this.depth++] = this.top;
      this.decisions++;
      this.set(2 * v + this.phase[v], DECISION);
    }
  }
}

// Belief propagation is only a branching prior: probabilities never become
// clauses or fixed cells. Each line is a finite-state machine which skips
// optional whites before each run and consumes a final sentinel white.
class LineBeliefs {
  constructor(line) {
    const { cells, clue } = line;
    this.line = line;
    this.n = cells.length;
    this.final = clue.reduce((sum, length) => sum + length + 1, 0);
    this.states = this.final + 1;
    this.slack = this.n + 1 - this.final;
    this.one = new Int32Array(this.states).fill(-1);
    this.zero = new Int32Array(this.states).fill(-1);
    this.starts = new Int32Array(this.states).fill(-1);
    this.base = new Int32Array(clue.length);
    let q = 0;
    for (let t = 0; t < clue.length; t++) {
      this.starts[q] = t;
      this.base[t] = q;
      this.zero[q] = q;
      for (let k = 0; k < clue[t]; k++) { this.one[q] = q + 1; q++; }
      this.zero[q] = q + 1;
      q++;
    }
    this.zero[q] = q;
    this.forward = new Float64Array((this.n + 2) * this.states);
    this.backward = new Float64Array((this.n + 2) * this.states);
    this.white = new Float64Array(this.n + 1);
    this.black = new Float64Array(this.n + 1);
    this.low = new Int32Array(this.n + 2);
    this.high = new Int32Array(this.n + 2);
    this.tail = new Float64Array(clue.length);
    for (let i = 0; i <= this.n + 1; i++) {
      this.low[i] = Math.max(0, this.final - (this.n + 1 - i));
      this.high[i] = Math.min(this.final, i);
    }
  }

  update(input, output, value, phase, damping) {
    const { n, states: k, final, one, zero, low, high, slack, tail, starts, base } = this;
    const { cells, first } = this.line;
    const f = this.forward, b = this.backward, w = this.white, o = this.black;
    f.fill(0); b.fill(0); tail.fill(0);
    f[0] = 1; b[(n + 1) * k + final] = 1;
    for (let i = 0; i < n; i++) {
      const known = value[cells[i]];
      if (known) { w[i] = +(known < 0); o[i] = +(known > 0); }
      else {
        const v = input[cells[i] >>> 1];
        w[i] = v > 0 ? Math.exp(-v) : 1;
        o[i] = v < 0 ? Math.exp(v) : 1;
      }
    }
    w[n] = 1; o[n] = 0;
    for (let i = 0; i <= n; i++) {
      const front = i * k, back = front + k, aw = w[i], ab = o[i];
      for (let q = low[i]; q <= high[i]; q++) {
        const mass = f[front + q];
        if (zero[q] >= 0) f[back + zero[q]] += mass * aw;
        if (one[q] >= 0) f[back + one[q]] += mass * ab;
      }
    }
    const partition = f[(n + 1) * k + final];
    for (let i = n; i >= 0; i--) {
      const front = i * k, back = front + k, aw = w[i], ab = o[i];
      let m0 = 0, m1 = 0;
      for (let q = low[i]; q <= high[i]; q++) {
        const when0 = zero[q] < 0 ? 0 : b[back + zero[q]];
        const when1 = one[q] < 0 ? 0 : b[back + one[q]];
        const prefix = f[front + q];
        b[front + q] = aw * when0 + ab * when1;
        m0 += prefix * when0;
        m1 += prefix * when1;
        // A run starting at i contributes to every offset threshold <= i.
        const group = starts[q];
        if (phase && partition > 0 && group >= 0) {
          const d = i - base[group];
          if (d >= 1 && d <= slack) {
            tail[group] += prefix * when1 * ab;
            phase[first + group * slack + d - 1] = tail[group] > partition * 0.5 ? 0 : 1;
          }
        }
      }
      if (i < n && !value[cells[i]]) {
        const v = cells[i] >>> 1;
        const diff = Math.log(m1 + 1e-290) - Math.log(m0 + 1e-290);
        const msg = Math.min(12, Math.max(-12, diff));
        output[v] += (msg - output[v]) * damping;
      }
    }
  }
}

class Guidance {
  constructor(f, cells, damping, interval) {
    this.models = f.lines.map(line => new LineBeliefs(line));
    this.rows = new Float64Array(cells);
    this.cols = new Float64Array(cells);
    this.damping = damping;
    this.interval = interval;
    this.milestone = interval;
    this.fill = 0;
    this.updates = 0;
  }

  refresh(solver, iterations, initial) {
    const { rows, cols, models } = this;
    for (let r = 0; r < iterations; r++) {
      const phase = r === iterations - 1 ? solver.phase : null;
      for (const model of models) {
        const row = model.line.row;
        model.update(row ? cols : rows, row ? rows : cols, solver.value, phase, this.damping);
      }
    }
    for (let v = 0; v < solver.n; v++) {
      const known = solver.value[2 * v];
      if (known) solver.phase[v] = known === 1 ? 0 : 1;
      else if (v < solver.cells) {
        const bias = rows[v] + cols[v];
        solver.phase[v] = bias > 0 ? 0 : 1;
        solver.score[v] += Math.abs(bias) * (initial ? 0.02 : 0.035 * solver.step);
      }
    }
    for (let j = solver.hsize >>> 1; j > 0; j--) solver.down(j);
    solver.effort += 1800 * iterations * models.length;
  }

  maybeRefresh(solver) {
    if (this.updates >= 28 || solver.conflicts >= 16000 || solver.decisions < this.milestone ||
        solver.top < this.fill + 160) return;
    this.fill = solver.top;
    this.milestone = solver.decisions + this.interval;
    this.updates++;
    this.refresh(solver, 5, false);
  }
}

// Static warm start, a steadier prior, and early conditioning. These are
// different deterministic branching preferences for the same exact CNF.
const profiles = [
  [24, 0.55, 0],
  [48, 0.55, 86],
  [16, 0.72, 70],
];

function beginSearch(puzzle, mode) {
  const cells = puzzle.w * puzzle.h;
  const f = encode(puzzle);
  const solver = new Solver(f, cells);
  if (cells >= 1000 && !solver.bad) {
    if (solver.propagate(Infinity) !== OK) solver.bad = true;
    else {
      const [rounds, damping, interval] = profiles[mode];
      const guide = new Guidance(f, cells, damping, interval);
      guide.refresh(solver, rounds, true);
      if (interval) solver.guide = guide;
    }
  }
  return solver;
}

function gridText(p, value) {
  const out = [];
  for (let y = 0; y < p.h; y++) {
    let row = "";
    for (let x = 0; x < p.w; x++) row += value[2 * (y * p.w + x)] === 1 ? "#" : ".";
    out.push(row);
  }
  return out.join("\n") + "\n";
}

function check(p, grid) {
  const lines = grid.trimEnd().split("\n");
  if (lines.length !== p.h || lines.some(line => line.length !== p.w)) return false;
  for (let i = 0; i < p.h + p.w; i++) {
    const row = i < p.h, clue = p.clues[i], n = row ? p.w : p.h;
    let k = 0, run = 0;
    for (let j = 0; j <= n; j++) {
      const ch = j === n ? "." : row ? lines[i][j] : lines[j][i - p.h];
      if (ch === "#") run++;
      else if (ch === ".") {
        if (run && run !== clue[k++]) return false;
        run = 0;
      } else return false;
    }
    if (k !== clue.length) return false;
  }
  return true;
}

function fallback(p) {
  return p.clues.slice(0, p.h)
    .map(clue => clue.map(n => "#".repeat(n)).join(".").padEnd(p.w, "."))
    .join("\n") + "\n";
}

function main() {
  const input = process.env.MAKEFUN_INPUT_DIR || "/input";
  const output = process.env.MAKEFUN_OUTPUT_DIR || "/output";
  const jobs = [];
  for (let i = 1; i <= 10; i++) {
    const id = "i" + String(i).padStart(3, "0");
    let text;
    try { text = readFileSync(join(input, id, "puzzle.txt"), "utf8"); }
    catch (err) { if (err.code === "ENOENT") continue; throw err; }
    const puzzle = readPuzzle(text);
    const dir = join(output, id);
    mkdirSync(dir, { recursive: true });
    const dest = join(dir, "solution.txt");
    const guess = fallback(puzzle);
    writeFileSync(dest, guess);
    if (!check(puzzle, guess))
      jobs.push({ puzzle, id, dest, area: puzzle.w * puzzle.h, choices: [null, null], done: false });
  }
  jobs.sort((a, b) => a.area - b.area || (a.id < b.id ? -1 : 1));
  // This budget counts deterministic search operations, not milliseconds.
  let budget = 3350000000;
  function trySlice(job, mode, allowance) {
    if (job.done || budget <= 0 || allowance <= 0) return;
    const old = mode < 2 ? job.choices[mode] : null;
    const solver = old || beginSearch(job.puzzle, mode);
    if (mode < 2) job.choices[mode] = solver;
    const before = old ? solver.effort : 0;
    const status = solver.run(before + Math.min(allowance, budget));
    budget -= solver.effort - before;
    if (status !== null) {
      job.done = true;
      job.choices[0] = job.choices[1] = null;
      if (status) {
        const result = gridText(job.puzzle, solver.value);
        if (!check(job.puzzle, result)) throw new Error("internal solver error");
        writeFileSync(job.dest, result);
      }
    }
  }

  for (const job of jobs) trySlice(job, 0, job.area < 1000 ? 25000000 : 32000000);
  for (const job of jobs) if (job.area >= 1000) trySlice(job, 1, 66000000);
  for (const job of jobs) if (job.area >= 1000) trySlice(job, 2, 78000000);
  for (const job of jobs) trySlice(job, 0, 240000000);
  for (const job of jobs) if (job.area >= 1000) trySlice(job, 1, 90000000);
  for (let pass = 0; budget > 0; pass++) {
    const pending = jobs.filter(job => !job.done);
    if (!pending.length) break;
    const slice = Math.min(360000000 + pass * 90000000, Math.ceil(budget / pending.length));
    for (const job of pending) {
      const mode = job.area < 1000 || pass < 2 ? 0 : (pass & 1);
      trySlice(job, mode, slice);
    }
  }
}

main();
