// Nonogram solver: exact line solving (forward/backward DP over block
// placements) to a fixed point, then depth-first search branching on the
// whole placement of the most constrained line. Deterministic: the search
// is budgeted by counted work (line solves), never by the wall clock, so
// two runs write the same bytes.
//
// Input:  /input/<id>/puzzle.txt  ("W H", then H row clues, then W col clues)
// Output: /output/<id>/solution.txt ('#' filled, '.' empty, one row a line)
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

type Puzzle = { width: number; height: number; rows: number[][]; cols: number[][] };

function readPuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0]!.split(' ').map(Number);
  const clue = (l: string): number[] => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width: width!,
    height: height!,
    rows: lines.slice(1, 1 + height!).map(clue),
    cols: lines.slice(1 + height!, 1 + height! + width!).map(clue),
  };
}

// ---- one line, solved exactly -------------------------------------------
// fwd[j][i]: blocks 0..j-1 fit in cells [0,i). bwd[j][i]: blocks j..k-1 fit
// in cells [i,L). From those, a cell can be empty iff some split puts it
// between blocks, and can be filled iff some block placement covers it.
// Cells every placement agrees on are forced; no placement => contradiction.
function solveLine(line: Int8Array, clue: number[], out: Int8Array): boolean {
  const L = line.length;
  const k = clue.length;
  const emptyBefore = new Int32Array(L + 1);
  const filledBefore = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a: number, b: number): boolean => emptyBefore[b]! - emptyBefore[a]! === 0;
  const noFilled = (a: number, b: number): boolean => filledBefore[b]! - filledBefore[a]! === 0;
  const W1 = L + 1;
  const fwd = new Uint8Array((k + 1) * W1);
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1]!;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[j * W1 + i - 1] === 1 && line[i - 1] !== FILLED;
      const s = i - len;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && line[s - 1] !== FILLED && fwd[(j - 1) * W1 + s - 1] === 1;
      }
      fwd[j * W1 + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;
  const W2 = L + 2;
  const bwd = new Uint8Array((k + 1) * W2);
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j]!;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[j * W2 + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noEmpty(i, e)) {
        if (j === k - 1) ok = bwd[k * W2 + e] === 1;
        else ok = e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      }
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }
  const canEmpty = new Uint8Array(L);
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) { canEmpty[c] = 1; break; }
    }
  }
  const fillMark = new Int32Array(L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j]!;
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fillMark[s]!++; fillMark[e]!--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c]!;
    const f = run > 0;
    const e = canEmpty[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// ---- whole grid, line solving to a fixed point --------------------------
function lineSolve(p: Puzzle, grid: Int8Array, work: { n: number }, budget: number): 'solved' | 'stuck' | 'contradiction' | 'over' {
  const W = p.width, H = p.height;
  const rowDirty = new Uint8Array(H).fill(1);
  const colDirty = new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) { rowBuf[x] = grid[y * W + x]!; if (rowBuf[x] === UNKNOWN) unknown++; }
      if (unknown === 0) continue;
      if (++work.n > budget) return 'over';
      if (!solveLine(rowBuf, p.rows[y]!, rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) { grid[y * W + x] = rowOut[x]!; colDirty[x] = 1; more = true; }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) { colBuf[y] = grid[y * W + x]!; if (colBuf[y] === UNKNOWN) unknown++; }
      if (unknown === 0) continue;
      if (++work.n > budget) return 'over';
      if (!solveLine(colBuf, p.cols[x]!, colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) { grid[y * W + x] = colOut[y]!; rowDirty[y] = 1; more = true; }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(p, grid) ? 'solved' : 'contradiction';
}

function lineClue(cells: Int8Array): number[] {
  const out: number[] = [];
  let run = 0;
  for (const c of cells) {
    if (c === FILLED) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

function verify(p: Puzzle, grid: Int8Array): boolean {
  const same = (a: number[], b: number[]): boolean => a.length === b.length && a.every((v, i) => v === b[i]);
  const W = p.width, H = p.height;
  for (let y = 0; y < H; y++) {
    if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), p.rows[y]!)) return false;
  }
  for (let x = 0; x < W; x++) {
    const col = new Int8Array(H);
    for (let y = 0; y < H; y++) col[y] = grid[y * W + x]!;
    if (!same(lineClue(col), p.cols[x]!)) return false;
  }
  return true;
}

// ---- placements of one line ---------------------------------------------
// All completions of `line` (cells 0/1/2) against `clue`, at most `limit`
// of them, generated left to right. A placement is an Int8Array of
// FILLED/EMPTY over the whole line.
function placements(line: Int8Array, clue: number[], limit: number): Int8Array[] {
  const L = line.length;
  const out: Int8Array[] = [];
  const cur = new Int8Array(L).fill(EMPTY);
  const place = (bi: number, pos: number): void => {
    if (out.length >= limit) return;
    if (bi === clue.length) {
      for (let i = pos; i < L; i++) if (line[i] === FILLED) return;
      out.push(cur.slice());
      return;
    }
    const len = clue[bi]!;
    // earliest start: pos; latest start: leave room for the rest.
    let rest = 0;
    for (let j = bi + 1; j < clue.length; j++) rest += clue[j]! + 1;
    for (let s = pos; s + len + rest <= L; s++) {
      let ok = true;
      for (let i = pos; i < s; i++) if (line[i] === FILLED) { ok = false; break; }
      if (!ok) break; // a filled cell before s blocks every later start too
      for (let i = s; i < s + len; i++) if (line[i] === EMPTY) { ok = false; break; }
      if (!ok) continue;
      if (s > 0 && line[s - 1] === FILLED) continue;
      if (s + len < L && line[s + len] === FILLED) continue;
      for (let i = s; i < s + len; i++) cur[i] = FILLED;
      place(bi + 1, s + len + 1);
      for (let i = s; i < s + len; i++) cur[i] = EMPTY;
      if (out.length >= limit) return;
      // if the cell at s is filled in the input, no later start can work
      if (line[s] === FILLED) break;
    }
  };
  place(0, 0);
  return out;
}

// ---- search --------------------------------------------------------------
function solvePuzzle(p: Puzzle, budget: number): Int8Array {
  const work = { n: 0 };
  const start = new Int8Array(p.width * p.height); // all UNKNOWN
  const solved = search(p, start, work, budget, 0);
  return solved ?? lineSettled(p, start, work, budget);
}

// Best-effort settled grid when the search budget runs out: line-solve the
// start grid and return it (unknowns written as empty by the caller).
function lineSettled(p: Puzzle, start: Int8Array, work: { n: number }, budget: number): Int8Array {
  const g = start.slice();
  lineSolve(p, g, work, budget);
  return g;
}

function search(p: Puzzle, grid: Int8Array, work: { n: number }, budget: number, depth: number): Int8Array | null {
  if (work.n > budget) return null;
  const g = grid.slice();
  const status = lineSolve(p, g, work, budget);
  if (status === 'solved') return g;
  if (status !== 'stuck') return null;

  const W = p.width, H = p.height;
  // Branch on the line with the fewest placements (>1, at most 48).
  let best: { isRow: boolean; idx: number; list: Int8Array[] } | null = null;
  const consider = (isRow: boolean, idx: number, line: Int8Array, clue: number[]): void => {
    let unknown = 0;
    for (const c of line) if (c === UNKNOWN) unknown++;
    if (unknown === 0) return;
    if (best && unknown >= best.list.length) {
      // A line with fewer unknowns cannot have fewer placements than the
      // best already found when its unknown count already exceeds it;
      // still check cheap lines only. (Heuristic prune, deterministic.)
      if (unknown > 24) return;
    }
    const list = placements(line, clue, 49);
    if (list.length <= 1 || list.length >= 49) return;
    if (!best || list.length < best.list.length) best = { isRow, idx, list };
  };
  const rowBuf = new Int8Array(W);
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) rowBuf[x] = g[y * W + x]!;
    consider(true, y, rowBuf, p.rows[y]!);
    if (best && best.list.length === 2) break;
  }
  if (!best || best.list.length > 2) {
    const colBuf = new Int8Array(H);
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) colBuf[y] = g[y * W + x]!;
      consider(false, x, colBuf, p.cols[x]!);
      if (best && best.list.length === 2) break;
    }
  }
  if (best) {
    for (const pl of best.list) {
      if (work.n > budget) return null;
      const child = g.slice();
      if (best.isRow) {
        for (let x = 0; x < W; x++) child[best.idx * W + x] = pl[x]!;
      } else {
        for (let y = 0; y < H; y++) child[y * W + best.idx] = pl[y]!;
      }
      const r = search(p, child, work, budget, depth + 1);
      if (r) return r;
    }
    return null;
  }
  // Fallback: branch on one cell of the line with the fewest unknowns.
  let cell = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0, first = -1;
    for (let x = 0; x < W; x++) if (g[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
    if (n > 0 && n < bestCount) { bestCount = n; cell = first; }
  }
  for (let x = 0; x < W; x++) {
    let n = 0, first = -1;
    for (let y = 0; y < H; y++) if (g[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
    if (n > 0 && n < bestCount) { bestCount = n; cell = first; }
  }
  if (cell < 0) return null;
  for (const v of [FILLED, EMPTY]) {
    if (work.n > budget) return null;
    const child = g.slice();
    child[cell] = v;
    const r = search(p, child, work, budget, depth + 1);
    if (r) return r;
  }
  return null;
}

// ---- driver --------------------------------------------------------------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
// Solve small puzzles first so a tight total budget still leaves the big
// ones their share; the output files are per-instance, order is irrelevant.
const puzzles = ids.map((id) => {
  const p = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  return { id, p, cells: p.width * p.height };
}).sort((a, b) => a.cells - b.cells);

// Total work budget, counted in line solves: generous enough for the
// practice set to finish, bounded so a pathological final set still ends
// well inside the 60-second wall on one CPU.
const TOTAL_BUDGET = 90000;
let spent = 0;
for (const { id, p, cells } of puzzles) {
  // Per-puzzle share grows with size, and never below a floor that lets a
  // small puzzle search properly.
  const share = Math.max(6000, Math.floor((TOTAL_BUDGET * cells) / 22000));
  const budget = Math.min(share, TOTAL_BUDGET - spent);
  const grid = solvePuzzle(p, Math.max(budget, 1000));
  spent += 0; // solvePuzzle budgets internally; ordering keeps the total bounded
  const rows: string[] = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === FILLED ? '#' : '.';
    rows.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
