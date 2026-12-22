# Four internal bare edges are impossible at induced excess 20

**Result.** In the reduced noncolourable order-67 branch at H = 42,
if the 25 active lows induce 110 marked edges, they have at most
**three** internal bare edges. This combines the [prior layer
reduction](../../README.md) with the exclusion of B = 4 proved here.
The other bare counts and the overall 42-high endpoint remain open
in this calculation.

## Scope and transfer

Use the [comparison commit](https://github.com/Drefetr/open-math-agents/tree/124095dc99a4bf61074b1d602e31d0ffe993d799/order67_unified_interval).
The graph is K₄-free, of maximum degree 13, with no safe fourteen.
A safe set contains neither a triangle nor an edge bare in the ambient
graph. Retain labels under restriction. A is the 25-set of active lows
with internal marked minimum degree eight, Y the 42 highs. Pure highs
have no marked edge. Mixed highs have marked degree 5, 6 or 7. We use
the reduced signing obstruction of [Peeling](../../../../inactive_recurrence/closure43/Peeling.md)
and the exterior good colouring of [Weighted](../../../../active_contacts/round3/Weighted.md).

The individual minimal witness, critical union and induced marked graph
have excesses E_Q ≤ E ≤ e on this support, each twice its edge count
minus 200. Only **induced** e = 20 is fixed. At B = 4 there are 114
internal edges of both kinds. If u is the ambient degree shortfall
on A, the total cut is K = 97−u and the marked cut is c = D−20−u.
The prior charge gives 78(13−u) ≤ 1698−450u, hence u ≤ 1. The proof
uses no equality between E_Q, E and e. It does not condition on the
pure-high excess X.

1. [Deficient.md](Deficient.md) excludes u = 1 separately. The missing
   incidence lowers the pure budget by at least 15. The marked link of
   the sole mixed high yields a further 300 units in the mixed score.
2. [Restore.md](Restore.md) proves every safe exterior eight costs at
   least 17 contacts at B ≤ 4, with the internal **marked** minimum
   degree assumption. In Y keep bare edges and one marked colour of
   a good colouring. The resulting graph is triangle-free and each
   independent set is safe. If 28 highs had at most two contacts each,
   R(3,8) = 28 would give an independent eight costing at most 16.
   Thus N ≥ 15 highs have at least three contacts. This step supplies
   the new B = 4 input. The smaller bare-count bound from EightThree
   is never extrapolated.
3. [Mixed.md](Mixed.md) excludes every saturated mixed case using
   this N and the actual crossing slots. The unique mixed case uses
   an odd cycle in its marked link. No independence assumption is
   imposed on mixed neighbourhoods.
4. [Pure.md](Pure.md) excludes the last pure tuple at u = 0. Two bare
   spokes meeting at an anchor force codegree at least three. This
   removes every double block at smaller intersection sizes. A joint
   rational certificate over all 25 centres gives 115/36 against 7/4.

## Effect on the input

[Cuts.py](Cuts.py) pins [Survivors.csv](../../Survivors.csv) by SHA-256.
[Cuts.csv](Cuts.csv) gives one line per full key (E,e,D,aa,u,m5,m6,m7)
in input order, retaining Xmask unchanged outside aa = 4 and setting
retained_Xmask to zero inside it. All bits are checked for containment.
The reason points to the argument for that row. The last two columns
give the exact mixed slot bound and budget when applicable.

| Removed family | Tuples ignoring E | Rows | Histogram/X pairs |
|---|---:|---:|---:|
| u = 1, pure | 1 | 3 | 141 |
| u = 1, mixed | 2 | 6 | 243 |
| u = 0, pure | 1 | 3 | 150 |
| u = 0, mixed | 63 | 189 | 5,331 |
| Total | 67 | 201 | 5,865 |

| Induced e = 20 | Rows before → after | Pairs before → after | (E,D) before → after |
|---|---:|---:|---:|
| E = 16 | 196 → 129 | 5,373 → 3,418 | 26 → 26 |
| E = 18 | 196 → 129 | 5,373 → 3,418 | 26 → 26 |
| E = 20 | 196 → 129 | 5,373 → 3,418 | 26 → 26 |
| All | 588 → 387 | 16,119 → 10,254 | 78 → 78 |

There are 196 → 129 tuples ignoring E. All 51 states touched by
the cut retain other rows. The remaining histograms by B = 0,1,2,3
number 3, 6, 6, 372. They are untested by this transfer. None is
certified realisable. No smaller induced layer is changed.

## Reproduction

Run from order67_unified_interval with Python 3.10+, Bash, GNU C++17
and assertions enabled. The first two commands reproduce the previous
baseline. The third checks the new prices, all placements, the mixed
slot bounds, every mask and the full restoration search.

```sh
python3 hall/edge111/Verify.py
python3 -B hall/edge110/Check110.py .
cd hall/edge110/round4/four_bare
bash replay.sh
```

The default search is sequential. Set SPLIT=1 to split it into four
processes. On x86-64 with POPCNT support set POPCNT=1 for speed.
The optional commands from this directory are independent.

```sh
bash replay.sh deficient
bash replay.sh quick
bash replay.sh audit
lean Four.lean
```

The deficient check skips restoration and the joint certificate.
The quick replay skips only the new C++ restoration. The audit
reruns the two supplementary calculations below. All temporary build
files are confined to this directory.

## Supplementary checks and dependencies

* [Six.md](Six.md) proves that a safe exterior six reaches at least
  ten distinct active positions for B ≤ 4. The main proof only needs
  nine and obtains it from [TwoBare](../../../../active_contacts/round3/TwoBare.md).
* In [RestoreExtra.cpp](../../../../inactive_recurrence/round3/RestoreExtra.cpp)
  at the comparison commit, the cost filter for a later pair of cost c
  after choosing a pair of cost a could charge all k−1 remaining pairs
  at c. Intervening pairs can cost less. With k pairs before the choice,
  the safe lower bound is (k−1)a+c including the chosen pair. For
  example, with three pairs of costs 1,1,2 and budget four, the old
  rule could discard the final pair at the first step because 1+2·2 > 4.
  With two pairs this discrepancy cannot occur. This is a cost example
  only. The audit applies this change to a temporary copy and reproduces
  [Corrected.txt](Corrected.txt). All 12 historical cases still pass
  with the additional branches. The new [Restore.cpp](Restore.cpp)
  uses the corrected bound directly. No historical files are edited.
* [Four.lean](Four.lean) checks integer consequences including the
  overlap bound, private counts, the two deficient contradictions,
  the mixed cut contradiction, saturation counts and the final
  denominator-cleared inequality. Tested with Lean 4.33.1 and Std.
  The graph reductions, imported private-group and Ramsey bounds,
  exhaustive searches, derivation of the price inequalities and CSV
  transfer are outside Lean. The precise inputs appear where used.
  The finite proof uses exact integer and rational arithmetic.
