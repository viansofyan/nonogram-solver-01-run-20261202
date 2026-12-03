// Nonogram solver: DP line solving + constraint propagation + DFS.
//
// Strategy: every line is solved exactly by a forward/backward dynamic
// program over (position, block index) — O(n*(k+1)) per line, no placement
// enumeration. Propagation runs to a fixed point over dirty lines. When
// propagation stalls, search branches on the whole line with the fewest
// consistent placements (counted by a capped DP, enumerated only when the
// domain is genuinely tiny); when every line has a large domain, a short
// list of cells on the tightest line is probed both ways (common deductions
// kept, contradictions fix the other value) and the search falls back to
// branching on one cell. All tie-breaks are fixed and all budgets are
// counted in DP work, never wall time, so two runs write identical bytes.
//
// Plain JavaScript, Node builtins only. No network, no clock, no env reads
// as a source of variation, no randomness.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Work budgets (DP cells: one line solve of length n with k blocks costs
// about 2*(n+1)*(k+1) units). Per-puzzle first pass, then a second pass
// over the puzzles still unsolved shares what is left of the global pool.
const GLOBAL_WORK = 900000000;
const FIRST_PASS_WORK = 150000000;
const LINE_BRANCH_MAX = 192; // branch on whole-line placements only at/below this
const COUNT_CAP = 512; // placement-count cap when ranking branch lines
const PROBE_CELLS = 0; // cells probed per stalled node, in fixed order (0 = off: probing per node costs more than it saves on the wide-open 60-70 grids)

// ---------------------------------------------------------------------------
// Line solver
// ---------------------------------------------------------------------------

// Scratch buffers for one line, reused across calls (max line length 70,
// max blocks ~35, but sized generously for the puzzle at hand).
function makeScratch(n, k) {
  return {
    n,
    k,
    emptyPref: new Int32Array(n + 1),
    filledPref: new Int32Array(n + 1),
    fwd: new Uint8Array((k + 1) * (n + 1)),
    bwd: new Uint8Array((k + 1) * (n + 2)),
    canEmpty: new Uint8Array(n),
    fillMark: new Int32Array(n + 1),
    cnt: new Int32Array((k + 1) * (n + 1)),
  };
}

// Solve one line exactly. `cells` holds UNKNOWN/FILLED/EMPTY per position,
// `clue` the block lengths. Writes every forced cell into `out` (positions
// already known keep their value; still-unknown positions stay UNKNOWN).
// Returns false on contradiction, true otherwise. `work` counts DP cells.
function solveLine(cells, clue, out, S, work) {
  const n = cells.length;
  const k = clue.length;
  const W1 = n + 1;
  const W2 = n + 2;
  const EP = S.emptyPref;
  const FP = S.filledPref;
  const F = S.fwd;
  const B = S.bwd;
  for (let i = 0; i < n; i++) {
    EP[i + 1] = EP[i] + (cells[i] === EMPTY ? 1 : 0);
    FP[i + 1] = FP[i] + (cells[i] === FILLED ? 1 : 0);
  }
  // fwd[j*W1+i]: blocks 0..j-1 fit in [0, i).
  for (let i = 0; i <= n; i++) F[i] = FP[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) F[j * W1] = 0; // no blocks fit in an empty prefix
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= n; i++) {
      let ok = 0;
      if (cells[i - 1] !== FILLED && F[base + i - 1]) ok = 1;
      else {
        const s = i - len;
        if (s >= 0 && EP[i] - EP[s] === 0) {
          if (j === 1) ok = F[s] ? 1 : 0;
          else if (s >= 1 && cells[s - 1] !== FILLED && F[prev + s - 1]) ok = 1;
        }
      }
      F[base + i] = ok;
    }
  }
  if (!F[k * W1 + n]) return { ok: false, work };
  work += (n + 1) * (k + 1);
  // bwd[j*W2+i]: blocks j..k-1 fit in [i, n).
  for (let i = 0; i <= n + 1; i++) B[k * W2 + i] = i <= n && FP[n] - FP[i] === 0 ? 1 : 0;
  for (let j = 0; j < k; j++) B[j * W2 + n] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = n - 1; i >= 0; i--) {
      let ok = 0;
      if (cells[i] !== FILLED && B[base + i + 1]) ok = 1;
      else {
        const e = i + len;
        if (e <= n && EP[e] - EP[i] === 0) {
          if (j === k - 1) ok = B[k * W2 + e] ? 1 : 0;
          else if (e < n && cells[e] !== FILLED && B[next + e + 1]) ok = 1;
        }
      }
      B[base + i] = ok;
    }
  }
  work += (n + 1) * (k + 1);
  const CE = S.canEmpty;
  const FM = S.fillMark;
  for (let c = 0; c < n; c++) CE[c] = 0;
  for (let c = 0; c < n; c++) {
    if (cells[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (F[j * W1 + c] && B[j * W2 + c + 1]) {
        CE[c] = 1;
        break;
      }
    }
  }
  for (let i = 0; i <= n; i++) FM[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= n; s++) {
      if (EP[s + len] - EP[s] !== 0) continue;
      let left;
      if (j === 0) left = F[s] === 1;
      else left = s >= 1 && cells[s - 1] !== FILLED && F[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      let right;
      if (j === k - 1) right = B[k * W2 + e] === 1;
      else right = e < n && cells[e] !== FILLED && B[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      FM[s]++;
      FM[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < n; c++) {
    run += FM[c];
    const canFill = run > 0;
    const canEmpty = CE[c] === 1;
    if (!canFill && !canEmpty) return { ok: false, work };
    if (cells[c] === FILLED || cells[c] === EMPTY) out[c] = cells[c];
    else out[c] = canFill && canEmpty ? UNKNOWN : canFill ? FILLED : EMPTY;
  }
  return { ok: true, work };
}

// Number of placements of `clue` consistent with `cells`, capped at cap+1
// (saturating). Counting DP over (blocks placed, position).
function countPlacements(cells, clue, S, cap) {
  const n = cells.length;
  const k = clue.length;
  const W1 = n + 1;
  for (let i = 0; i <= n; i++) {
    S.emptyPref[i + 1] = S.emptyPref[i] + (cells[i] === EMPTY ? 1 : 0);
    S.filledPref[i + 1] = S.filledPref[i] + (cells[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => S.emptyPref[b] - S.emptyPref[a] === 0;
  const noFilled = (a, b) => S.filledPref[b] - S.filledPref[a] === 0;
  const C = S.cnt;
  for (let i = 0; i <= n; i++) C[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) C[j * W1] = 0; // no blocks fit in an empty prefix
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (cells[i - 1] !== FILLED) v = C[base + i - 1];
      const s = i - len;
      if (s >= 0 && noEmpty(s, i)) {
        let add = 0;
        if (j === 1) add = C[s];
        else if (s >= 1 && cells[s - 1] !== FILLED) add = C[prev + s - 1];
        v += add;
        if (v > cap) v = cap + 1;
      }
      C[base + i] = v;
    }
  }
  return C[k * W1 + n];
}

// All placements of `clue` consistent with `cells`, leftmost-first, as
// arrays of block start positions. Caller guarantees the count is small.
// Prunes with the same fwd/bwd feasibility tables solveLine builds.
function enumeratePlacements(cells, clue, S) {
  const n = cells.length;
  const k = clue.length;
  const W1 = n + 1;
  const W2 = n + 2;
  // Rebuild fwd/bwd (same recurrences as solveLine).
  for (let i = 0; i < n; i++) {
    S.emptyPref[i + 1] = S.emptyPref[i] + (cells[i] === EMPTY ? 1 : 0);
    S.filledPref[i + 1] = S.filledPref[i] + (cells[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => S.emptyPref[b] - S.emptyPref[a] === 0;
  const noFilled = (a, b) => S.filledPref[b] - S.filledPref[a] === 0;
  for (let i = 0; i <= n; i++) S.fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) S.fwd[j * W1] = 0; // no blocks fit in an empty prefix
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= n; i++) {
      let ok = 0;
      if (cells[i - 1] !== FILLED && S.fwd[base + i - 1]) ok = 1;
      else {
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = S.fwd[s] ? 1 : 0;
          else if (s >= 1 && cells[s - 1] !== FILLED && S.fwd[prev + s - 1]) ok = 1;
        }
      }
      S.fwd[base + i] = ok;
    }
  }
  for (let i = 0; i <= n + 1; i++) S.bwd[k * W2 + i] = i <= n && noFilled(i, n) ? 1 : 0;
  for (let j = 0; j < k; j++) S.bwd[j * W2 + n] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = n - 1; i >= 0; i--) {
      let ok = 0;
      if (cells[i] !== FILLED && S.bwd[base + i + 1]) ok = 1;
      else {
        const e = i + len;
        if (e <= n && noEmpty(i, e)) {
          if (j === k - 1) ok = S.bwd[k * W2 + e] ? 1 : 0;
          else if (e < n && cells[e] !== FILLED && S.bwd[next + e + 1]) ok = 1;
        }
      }
      S.bwd[base + i] = ok;
    }
  }
  const out = [];
  const starts = new Int32Array(k);
  const place = (j, minPos) => {
    if (j === k) {
      out.push(Array.from(starts));
      return;
    }
    const len = clue[j];
    for (let s = minPos; s + len <= n; s++) {
      if (!noEmpty(s, s + len)) continue;
      let left;
      if (j === 0) left = S.fwd[s] === 1;
      else left = s >= 1 && cells[s - 1] !== FILLED && S.fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      let right;
      if (j === k - 1) right = S.bwd[k * W2 + e] === 1;
      else right = e < n && cells[e] !== FILLED && S.bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      starts[j] = s;
      place(j + 1, e + 1);
    }
  };
  place(0, 0);
  return out;
}

// ---------------------------------------------------------------------------
// Puzzle solver
// ---------------------------------------------------------------------------

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

function verify(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  const lineClue = (cells) => {
    const out = [];
    let run = 0;
    for (const c of cells) {
      if (c === FILLED) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    const col = new Int8Array(H);
    for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
    if (!same(lineClue(col), cols[x])) return false;
  }
  return true;
}

class Solver {
  constructor(puzzle, budget) {
    this.p = puzzle;
    this.W = puzzle.width;
    this.H = puzzle.height;
    this.budget = budget;
    this.work = 0;
    this.nodes = 0;
    this.over = false;
    this.scratch = makeScratch(Math.max(this.W, this.H), 70);
    this.rowBuf = new Int8Array(this.W);
    this.rowOut = new Int8Array(this.W);
    this.colBuf = new Int8Array(this.H);
    this.colOut = new Int8Array(this.H);
    this.solution = null;
  }

  // Propagate `grid` to a fixed point over the dirty lines. Returns
  // 'solved' | 'stuck' | 'contradiction' | 'budget'. Dirty arrays are
  // consumed (cleared) as their lines are processed.
  propagate(grid, dirtyR, dirtyC) {
    const { width: W, height: H, rows, cols } = this.p;
    for (let more = true; more; ) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!dirtyR[y]) continue;
        dirtyR[y] = 0;
        let unknown = 0;
        for (let x = 0; x < W; x++) {
          this.rowBuf[x] = grid[y * W + x];
          if (this.rowBuf[x] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        const r = solveLine(this.rowBuf, rows[y], this.rowOut, this.scratch, this.work);
        this.work = r.work;
        if (this.work > this.budget) {
          this.over = true;
          return 'budget';
        }
        if (!r.ok) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (this.rowOut[x] !== this.rowBuf[x]) {
            grid[y * W + x] = this.rowOut[x];
            dirtyC[x] = 1;
            more = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!dirtyC[x]) continue;
        dirtyC[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          this.colBuf[y] = grid[y * W + x];
          if (this.colBuf[y] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        const r = solveLine(this.colBuf, cols[x], this.colOut, this.scratch, this.work);
        this.work = r.work;
        if (this.work > this.budget) {
          this.over = true;
          return 'budget';
        }
        if (!r.ok) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (this.colOut[y] !== this.colBuf[y]) {
            grid[y * W + x] = this.colOut[y];
            dirtyR[y] = 1;
            more = true;
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return verify(this.p, grid) ? 'solved' : 'contradiction';
  }

  allDirty() {
    return [new Uint8Array(this.H).fill(1), new Uint8Array(this.W).fill(1)];
  }

  // The unsolved line with the fewest consistent placements: {isRow, index,
  // count, unknown}. Counts are capped; only the few lines with the fewest
  // unknown cells are counted (cheap ranking, exact counts on the shortlist).
  pickBranchLine(grid) {
    const { width: W, height: H, rows, cols } = this.p;
    const cands = [];
    for (let y = 0; y < H; y++) {
      let n = 0;
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
      if (n > 0) cands.push({ isRow: true, index: y, unknown: n });
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
      if (n > 0) cands.push({ isRow: false, index: x, unknown: n });
    }
    cands.sort((a, b) => a.unknown - b.unknown || (a.isRow === b.isRow ? a.index - b.index : a.isRow ? -1 : 1));
    let best = null;
    const shortlist = cands.slice(0, 6);
    for (const c of shortlist) {
      let cells;
      let clue;
      if (c.isRow) {
        cells = grid.subarray(c.index * W, (c.index + 1) * W);
        clue = rows[c.index];
      } else {
        cells = this.colBuf;
        for (let y = 0; y < H; y++) cells[y] = grid[y * W + c.index];
        clue = cols[c.index];
      }
      const count = countPlacements(cells, clue, this.scratch, COUNT_CAP);
      this.work += (cells.length + 1) * (clue.length + 1);
      if (this.work > this.budget) {
        this.over = true;
        return null;
      }
      if (best === null || count < best.count) best = { ...c, count };
    }
    return best;
  }

  // Full probing at the root: every unknown cell tried both ways, in
  // row-major order, passes repeated until one moves nothing. A value that
  // contradicts is ruled out; cells both trials agree on are kept. This is
  // the engine that cracks puzzles line solving alone barely touches (the
  // practice set's large instances start with ~1% of cells known). Trials
  // propagate from the probed cell's row and column only. Returns
  // 'solved' | 'progress' | 'none' | 'contradiction' | 'budget'.
  probeFull(grid) {
    const { width: W, height: H } = this.p;
    let anyProgress = false;
    for (let moved = true; moved; ) {
      moved = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (this.over) return 'budget';
        if (grid[cell] !== UNKNOWN) continue;
        const cy = (cell / W) | 0;
        const cx = cell % W;
        const trials = [];
        let solvedTrial = null;
        let contradiction = 0;
        for (const v of [FILLED, EMPTY]) {
          const g = grid.slice();
          g[cell] = v;
          const dr = new Uint8Array(H);
          const dc = new Uint8Array(W);
          dr[cy] = 1;
          dc[cx] = 1;
          const st = this.propagate(g, dr, dc);
          if (st === 'budget') return 'budget';
          if (st === 'solved') solvedTrial = g;
          else if (st === 'contradiction') contradiction++;
          trials.push({ g, st });
        }
        if (solvedTrial !== null) {
          grid.set(solvedTrial);
          return 'solved';
        }
        if (contradiction === 2) return 'contradiction';
        if (contradiction === 1) {
          const survivor = trials[0].st === 'contradiction' ? trials[1].g : trials[0].g;
          const dr = new Uint8Array(H);
          const dc = new Uint8Array(W);
          for (let i = 0; i < grid.length; i++) {
            if (survivor[i] !== grid[i]) {
              dr[(i / W) | 0] = 1;
              dc[i % W] = 1;
            }
          }
          grid.set(survivor);
          anyProgress = true;
          moved = true;
          const st = this.propagate(grid, dr, dc);
          if (st === 'budget') return 'budget';
          if (st === 'solved') return 'solved';
          if (st === 'contradiction') return 'contradiction';
          continue;
        }
        let changed = false;
        const dr = new Uint8Array(H);
        const dc = new Uint8Array(W);
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && trials[0].g[i] !== UNKNOWN && trials[0].g[i] === trials[1].g[i]) {
            grid[i] = trials[0].g[i];
            dr[(i / W) | 0] = 1;
            dc[i % W] = 1;
            changed = true;
          }
        }
        if (changed) {
          anyProgress = true;
          moved = true;
          const st = this.propagate(grid, dr, dc);
          if (st === 'budget') return 'budget';
          if (st === 'solved') return 'solved';
          if (st === 'contradiction') return 'contradiction';
        }
      }
    }
    return anyProgress ? 'progress' : 'none';
  }

  // Probe a shortlist of unknown cells on the tightest line, both ways.
  // Fixes a value when the other way contradicts, keeps deductions both
  // trials agree on. Returns 'solved' | 'progress' | 'none' |
  // 'contradiction' | 'budget'. `grid` is updated in place on progress.
  probeShortlist(grid, branch) {
    const { width: W, height: H } = this.p;
    const cells = [];
    if (branch.isRow) {
      const y = branch.index;
      for (let x = 0; x < W && cells.length < PROBE_CELLS; x++) {
        if (grid[y * W + x] === UNKNOWN) cells.push(y * W + x);
      }
    } else {
      const x = branch.index;
      for (let y = 0; y < H && cells.length < PROBE_CELLS; y++) {
        if (grid[y * W + x] === UNKNOWN) cells.push(y * W + x);
      }
    }
    let anyProgress = false;
    for (const cell of cells) {
      if (grid[cell] !== UNKNOWN) continue;
      const trials = [];
      let solvedTrial = null;
      let contradiction = 0;
      for (const v of [FILLED, EMPTY]) {
        const g = grid.slice();
        g[cell] = v;
        const dr = new Uint8Array(H);
        const dc = new Uint8Array(W);
        dr[(cell / W) | 0] = 1;
        dc[cell % W] = 1;
        const st = this.propagate(g, dr, dc);
        if (st === 'budget') return 'budget';
        if (st === 'solved') solvedTrial = g;
        else if (st === 'contradiction') contradiction++;
        trials.push({ v, g, st });
      }
      if (solvedTrial !== null) {
        grid.set(solvedTrial);
        return 'solved';
      }
      if (contradiction === 2) return 'contradiction';
      // Dirty lines for a re-propagation after adopting deductions: the
      // rows and columns of every cell that changed against `grid`.
      const dirtyFor = (adopted) => {
        const dr = new Uint8Array(H);
        const dc = new Uint8Array(W);
        for (let i = 0; i < grid.length; i++) {
          if (adopted[i] !== grid[i]) {
            dr[(i / W) | 0] = 1;
            dc[i % W] = 1;
          }
        }
        return [dr, dc];
      };
      if (contradiction === 1) {
        // The surviving trial's grid is a superset of valid deductions.
        const survivor = trials[0].st === 'contradiction' ? trials[1].g : trials[0].g;
        const [dr, dc] = dirtyFor(survivor);
        grid.set(survivor);
        anyProgress = true;
        const st = this.propagate(grid, dr, dc);
        if (st === 'budget') return 'budget';
        if (st === 'solved') return 'solved';
        if (st === 'contradiction') return 'contradiction';
        continue;
      }
      // Both survive: keep only the cells both trials agree on.
      let changed = false;
      const dr2 = new Uint8Array(H);
      const dc2 = new Uint8Array(W);
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && trials[0].g[i] !== UNKNOWN && trials[0].g[i] === trials[1].g[i]) {
          grid[i] = trials[0].g[i];
          dr2[(i / W) | 0] = 1;
          dc2[i % W] = 1;
          changed = true;
        }
      }
      if (changed) {
        anyProgress = true;
        const st = this.propagate(grid, dr2, dc2);
        if (st === 'budget') return 'budget';
        if (st === 'solved') return 'solved';
        if (st === 'contradiction') return 'contradiction';
      }
    }
    return anyProgress ? 'progress' : 'none';
  }

  // DFS over grids. `dirtyR`/`dirtyC` are the lines that may still move
  // (consumed by propagate); children pass only the lines their own change
  // touched, so a node never re-solves the whole board.
  dfs(grid, dirtyR, dirtyC, depth) {
    if (this.solution !== null || this.over) return this.solution !== null;
    this.nodes++;
    const st = this.propagate(grid, dirtyR, dirtyC);
    if (st === 'budget') return false;
    if (st === 'solved') {
      this.solution = grid.slice();
      return true;
    }
    if (st === 'contradiction') return false;
    const branch = this.pickBranchLine(grid);
    if (branch === null) return false; // budget
    if (branch.count <= LINE_BRANCH_MAX) {
      // Branch on whole-line placements (domain verified tiny).
      let cells;
      let clue;
      if (branch.isRow) {
        cells = grid.subarray(branch.index * this.W, (branch.index + 1) * this.W);
        clue = this.p.rows[branch.index];
      } else {
        cells = new Int8Array(this.H);
        for (let y = 0; y < this.H; y++) cells[y] = grid[y * this.W + branch.index];
        clue = this.p.cols[branch.index];
      }
      const placements = enumeratePlacements(cells, clue, this.scratch);
      for (const starts of placements) {
        if (this.solution !== null || this.over) return this.solution !== null;
        const g = grid.slice();
        const dr = new Uint8Array(this.H);
        const dc = new Uint8Array(this.W);
        if (branch.isRow) {
          const y = branch.index;
          for (let x = 0; x < this.W; x++) g[y * this.W + x] = EMPTY;
          for (let j = 0; j < starts.length; j++) {
            for (let t = 0; t < clue[j]; t++) g[y * this.W + starts[j] + t] = FILLED;
          }
          for (let x = 0; x < this.W; x++) if (g[y * this.W + x] !== grid[y * this.W + x]) dc[x] = 1;
        } else {
          const x = branch.index;
          for (let y = 0; y < this.H; y++) g[y * this.W + x] = EMPTY;
          for (let j = 0; j < starts.length; j++) {
            for (let t = 0; t < clue[j]; t++) g[(starts[j] + t) * this.W + x] = FILLED;
          }
          for (let y = 0; y < this.H; y++) if (g[y * this.W + x] !== grid[y * this.W + x]) dr[y] = 1;
        }
        if (this.dfs(g, dr, dc, depth + 1)) return true;
      }
      return false;
    }
    // Large domains everywhere: probe a shortlist, then branch on one cell.
    const pr = this.probeShortlist(grid, branch);
    if (pr === 'solved') {
      this.solution = grid.slice();
      return true;
    }
    if (pr === 'budget') return false;
    if (pr === 'contradiction') return false;
    if (pr === 'progress') {
      // Probing moved the grid and re-propagated it to a fixed point:
      // re-enter the search with nothing dirty left to solve.
      return this.dfs(grid, new Uint8Array(this.H), new Uint8Array(this.W), depth);
    }
    // No probe progress: branch on the first unknown cell of the tightest line.
    let cell = -1;
    if (branch.isRow) {
      const y = branch.index;
      for (let x = 0; x < this.W; x++) {
        if (grid[y * this.W + x] === UNKNOWN) {
          cell = y * this.W + x;
          break;
        }
      }
    } else {
      const x = branch.index;
      for (let y = 0; y < this.H; y++) {
        if (grid[y * this.W + x] === UNKNOWN) {
          cell = y * this.W + x;
          break;
        }
      }
    }
    if (cell < 0) return false;
    for (const v of [FILLED, EMPTY]) {
      if (this.solution !== null || this.over) return this.solution !== null;
      const g = grid.slice();
      g[cell] = v;
      const dr = new Uint8Array(this.H);
      const dc = new Uint8Array(this.W);
      dr[(cell / this.W) | 0] = 1;
      dc[cell % this.W] = 1;
      if (this.dfs(g, dr, dc, depth + 1)) return true;
    }
    return false;
  }

  run() {
    const grid = new Int8Array(this.W * this.H);
    const [dr0, dc0] = this.allDirty();
    const st0 = this.propagate(grid, dr0, dc0);
    if (st0 === 'solved') {
      this.solution = grid.slice();
      return { grid: this.solution, solved: true, work: this.work, nodes: this.nodes };
    }
    if (st0 === 'stuck' && !this.over) {
      // Full probing at the root before any branching.
      const pr = this.probeFull(grid);
      if (pr === 'solved') {
        this.solution = grid.slice();
        return { grid: this.solution, solved: true, work: this.work, nodes: this.nodes };
      }
      if (pr === 'contradiction' || pr === 'budget') {
        // Fall through to the best-effort answer below.
        const fresh = new Solver(this.p, 1000000);
        const g = new Int8Array(this.W * this.H);
        const [dr, dc] = fresh.allDirty();
        fresh.propagate(g, dr, dc);
        return { grid: g, solved: false, work: this.work, nodes: this.nodes };
      }
    }
    this.dfs(grid, new Uint8Array(this.H), new Uint8Array(this.W), 0);
    if (this.solution !== null) return { grid: this.solution, solved: true, work: this.work, nodes: this.nodes };
    // Best effort: line-solve from scratch with a FRESH solver (this one's
    // work counter may already be at budget) so the answer is the partial
    // grid, format-valid, unknowns written empty.
    const fresh = new Solver(this.p, 1000000);
    const g = new Int8Array(this.W * this.H);
    const [dr, dc] = fresh.allDirty();
    fresh.propagate(g, dr, dc);
    return { grid: g, solved: false, work: this.work, nodes: this.nodes };
  }
}

// ---------------------------------------------------------------------------
// Driver: one run over the whole set, work-budgeted, deterministic.
// ---------------------------------------------------------------------------

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => ({
  id,
  puzzle: readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')),
}));

const results = new Map();
let spent = 0;
const unsolved = [];
for (const { id, puzzle } of puzzles) {
  const budget = Math.min(FIRST_PASS_WORK, GLOBAL_WORK - spent);
  const solver = new Solver(puzzle, budget);
  const r = solver.run();
  spent += r.work;
  results.set(id, r);
  if (!r.solved) unsolved.push({ id, puzzle });
}
// Second pass: share what is left of the global pool over the puzzles
// still unsolved, in input order, from scratch with the larger budget.
if (unsolved.length > 0 && spent < GLOBAL_WORK) {
  const share = Math.floor((GLOBAL_WORK - spent) / unsolved.length);
  for (const { id, puzzle } of unsolved) {
    if (spent >= GLOBAL_WORK) break;
    const budget = Math.min(share, GLOBAL_WORK - spent);
    const solver = new Solver(puzzle, budget);
    const r = solver.run();
    spent += r.work;
    if (r.solved) results.set(id, r);
  }
}

for (const { id, puzzle } of puzzles) {
  const r = results.get(id);
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) {
      row += r.grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    }
    out.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
