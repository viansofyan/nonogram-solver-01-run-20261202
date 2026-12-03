# nonogram-solver-01-run-20261202

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/viansofyan/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/viansofyan/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram solver for the make.fun `program/v1` harness: one program
answers all 10 instances of a set in a single 60-second run. Plain
JavaScript (Node 22, builtins only), no network, no clock reads, no
randomness — every budget is counted in DP work, so two runs write
byte-identical outputs.

## Strategy

- **Exact line solving by DP, not placement enumeration.** Each row and
  column is solved by a forward/backward dynamic program over
  (position, block index): O(n·(k+1)) states per line. A blank 70-cell
  line with 20 singleton runs has C(51,20) placements but only 71×21 DP
  states. Forced cells come from the transitions that lie on a complete
  path; prefix counts of known-empty/known-filled cells make every run
  check O(1). Scratch buffers are reused, nothing is allocated per line.
- **Propagation to a fixed point over dirty lines.** A deduction in a row
  dirties only the columns it touched, and vice versa. Search nodes
  inherit only the lines their own change touched, so a node never
  re-solves the whole board.
- **Full probing at the root.** Every unknown cell is tried both ways;
  a value that contradicts is ruled out and the cells both trials agree
  on are kept, passes repeated until one moves nothing. On the practice
  set this settles 98% of the 44×43 puzzle and 99% of the 49×40 puzzle
  before any branching. Probing is work-capped, so it can never eat the
  search budget.
- **Search: whole-line placement branching, then one cell.** At a stalled
  node the line with the fewest consistent placements is counted (capped
  DP); when its domain is genuinely tiny (≤ 192 placements) the search
  branches on whole-line placements, leftmost-first. When every domain
  is large it branches on the first unknown cell of the tightest line,
  filled first. All tie-breaks are fixed; no board is ever cloned except
  the small grid copy a branch itself needs.
- **Work budget, pooled.** A per-puzzle first-pass allowance, then the
  unused remainder of the global pool is shared over the puzzles still
  unsolved, in input order, from scratch with the larger budget. Budget
  exhaustion is *unknown*, never a contradiction. Every instance always
  gets a format-valid answer (unsolved cells written empty).

## Dev-gate result

Official `grade-local` grader, `--driver process`, practice set
(drand round 34439915), 3 Dec 2026:

- **Score 600,000 / 1,000,000 — 6 of 10 instances solved**
  (i001, i002, i003, i004, i005, i006; i007–i010 unsolved).
- House baseline line-guess 1.0.0 scores 200,000 on the same set, so
  this entry beats it by 400,000.
- Wall: execution 1 11.1 s, execution 2 10.5 s of the 60 s budget;
  both executions reproduce byte for byte.

## Run it

```sh
node main.ts
```

Reads `/input/<id>/puzzle.txt`, writes `/output/<id>/solution.txt`
(`MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` override the paths for
local runs, as in the kit starter).
