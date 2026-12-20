# Individual order-27 witness floor

**Conditional result.** Import `order67_lean.floor125.Floor125` and open
`Erdos151.Order67.Floor125`. The checked declaration is

```lean
theorem floor125 (host : HostInput G) (early : Enumeration false) (late : Enumeration true) :
    Exterior41.Floor125 G
```

The input fields below remain open. The independent importing
[consumer](Consumer.lean) expands the conclusion to the live signature.
The next consumer is `Exterior41.exclude27`. The last theorem `exclude`
makes that application with `Complete G`, `Hall27 G` and `Histogram27 G`.
Those three hypotheses play no role in the floor. Use `floor125 host early late`
as the second conjunct after the R13 book in `Threshold.combine`'s inputs.

The sparse checkout began at `02424758be60e12bb98985a76fb1b838c0d8c092`.
Historical sources refer to `order67_unified_interval` (U) at Round 17
`1a9cb153674c52b2dcffd1f548fa3be8e15a7915`, with Rk denoting
`critical_transfer/roundk`. See [manuscript §9](../../order67_unified_interval/manuscript/README.md#9-reproduction)
for the incremental bundle. Both prerequisites and the bundle SHA-256
were verified in a separate repository.

## What remains

The graph hypotheses in `HostInput` are K₄-freeness, the safe-set cap,
ambient degrees at most 13 and 33–40 highs. In the public theorem the
supplied upper endpoint is 43. For the particular witness, the checked
inequality `order Q + highCount G ≤ 67` gives the sharper 40 before using
`HostInput`. Its four fields are required only at order 27.

| Field | Required construction | Source and first use |
|---|---|---|
| `GraphInputs.private40` | At M ≤ 124 choose the private group counts on the actual 40 exterior vertices for roots of degree 8–11. Prove the single split, selected count, degree-11 slot inequality and private table for these choices. | U/integration/round3/Private.md, R5/Exterior.md, R14/Caps.py → `caps40` in [Caps](Caps.lean). A result restricted to 41 positions cannot instantiate this. |
| `GraphInputs.prescription` | At M ≤ 124 provide `Failure65 Q` on colourable subgraphs of Q with the actual triangle-free prescription of size ≤ 9. | R11/Proof.md and its orientation census → `remainder_exists` in [Joint](Joint.lean). A theorem with N ≤ 26 in its hypotheses is insufficient. |
| `GraphInputs.path` | Only at M = 124, give `RemainderInput.path` on colourable subgraphs of order ≤ 16 with a triangle-free prescription of size ≤ 3. | U/critical_transfer/Path17.md, R3/Local.md → `remainder_bound` in [Remainder](Remainder.lean). The head enumeration is external. |
| `GraphInputs.reversals` | Only at M = T = 124, construct `Switch.Local` for a minimum two-cycle assignment. This includes the rings, main-tree switch or drop at doubles, valid individual reversals, distinct interior and mark groups and the nested gain subtrees. | U/active_contacts/Rank.md, R5/Rank26.md, R15/README.md → `light_gap` in [Switch](Switch.lean). No global charge inequality or light gap is an input. |
| `Enumeration false` and `Enumeration true` | For each round specify candidate rows before small-root offers. Prove `Places` by covering every actual packed star up to permutation, and `Census` for the same rows after the offer check and three matching passes. | R13/README.md §3, R14/Deficit.cpp, R15/Joint.cpp and R13/Match.cpp → `realised`, `certified` and `impossible` in [Floor125](Floor125.lean). |

In particular `Places` still needs the small-root seed and larger-link
isomorphism coverage, the earlier local star filters and the passage
from the recursive integer enumeration to the predicates in Lean.
`Census.twelve` asks for literal membership among the supplied degree-12
rows. `Census.smaller` asks that each remaining row falls under the supplied
net payment bound at its degree and ordered link size, for every applicable
price system. Proving the finite inclusions from the raw catalogue is
separate from the mathematical proof of `Places`. The deterministic replay
checks these data externally. The Lean proof does not accept a hash or
the replay's exit status as a proof of either field.

## Checked mathematics

All counts use one spanning witness Q with isolates, its nonisolated order N,
its edges M and its triangles T. No step identifies Q with the induced
marks or the active union. Ambient bare edges keep their original meaning.

* `exterior40` uses `seven_outside`, `small_colourable` and the existing
  nine-vertex bound. R14 needs no prior order-27 result about other
  witnesses. `degree12` and `twelve_excess` need no private-group input.
  At degree 13 clipping requires at least 67 contacts and allows 65.
  At twelve the bare singles and twice the count with at most one hit
  and no bare hit cost at most 26. Thus 54 contacts are necessary.
  With `Private40`, the caps on neighbour excess for degrees 8–12 are
  16,16,15,14,6, including the refinements at 9,10,11.
* `prescribe_size40` uses two distinct common neighbours. The prescribed
  graph begins in Q−v, which has an unrestricted good colouring by
  minimality. `remainder_exists` minimises while retaining X and proves
  strong links at every unprescribed retained vertex. `losses` is the
  least closed subset in the link. `Remainder.start_cost` and
  `Remainder.survives` pay for losses on one failure at a time.
  [Preliminary](Preliminary.lean) proves the heavy and large masks,
  cut and room inequalities, degree-11 penalty and the absence of a
  surviving unsupported start after intersecting the accepted masks.
* [Deficit](Deficit.lean) excludes 65 or fewer edges when all but at
  most one position closes at degree 8 or 9. Two adjacent starts suffice
  at a deficient vertex of remainder degree four. If each sees two
  prescribed neighbours, their disjoint pairs give a bipartition.
  At degree 8 with all starts, `remainder67` proves the stronger R14
  floor without the path lemma. `remainder_pair` finds two jointly
  deletable vertices. At up to 68 remainder edges the path input yields
  the R15 shortage bound. `screens` in [Survival](Survival.lean) transports
  the actual edge count to the enumeration budget.
* `request_offered` fixes one start losing the whole requested subset.
  [Joint](Joint.lean) counts distinct subsets including the empty subset
  when required. R15 uses all subsets at codegree ≤ 3 and the R14 empty
  and singleton convention otherwise. `twoLight` proves codegree ≤ 3
  between adjacent eights. [Packing](Packing.lean) checks R13's unchanged
  token layout, five hexadecimal counts, two decimal digits and the
  smaller label bound for the offer array. `initial_survival` and
  `survives` prove reverse support on actual edges at every iteration.
* `floor124` uses only R14. At 124 edges `triangle_rank` separates
  `strict124` from `equal124`. At equality [Assignment](Assignment.lean)
  constructs the triangle assignment by integer elimination and proves
  that no reassignment has an even directed cycle. [Switch](Switch.lean)
  uses `Reversals` to minimise the two-cycle count. It proves ring lengths,
  counts the gains against drops and sums the directed charges. Its
  arithmetic forces at most 8 or at least 12 lights. The strict branch
  works with any number of lights.

## Integer checks

[Prices](Prices.lean), [Matching](Matching.lean) and [Aggregate](Aggregate.lean)
prove signed cancellation, monotonicity of cumulative payments, and
the sum over the witness with zero contribution from isolates. The
unadjusted total is 27A − B(2M−216) + 6C(T−M) plus the signed light
term. At M = 124 the excess is exactly 32 for either sign of B.
R14 uses nonnegative B and excess at most 30.

| Branch | Additional term guaranteed beyond the vertex and excess contribution | Lower bound | Largest replayed row |
|---|---:|---:|---:|
| M ≤ 123 | 0 | 26,997,180 | −100 |
| M = 124, T > M | 6C | 13,801,760 | −100 |
| M = 124, at most 8 lights | −8P | 8,331,130 | −100 |
| M = 124, at least 12 lights | 12P | 10,616,302 | −100 |

[Numeric](Numeric.lean) kernel-checks all 84 R14 and all 141 R15
degree-12 rows from the packed tokens, the latter under all three
schedules. It also checks the 34 degree/link bounds per schedule
for smaller degrees. Every checked score is ≤ −100. The countertests
include 123, 124 and 125, a reversed excess sign on a real row,
omitting either light branch, and changing one simultaneous subset
in R15 row 51 while preserving the count.

| Matched rows | Degree 8 | 9 | 10 | 11 | 12 | Total |
|---|---:|---:|---:|---:|---:|---:|
| R14 | 15,377 | 110,042 | 487,979 | 506,137 | 84 | 1,119,619 |
| R15 | 17,264 | 168,482 | 544,290 | 561,200 | 141 | 1,291,377 |

## Reproduction

From the repository root, use Lean 4.33.1 at
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6` on PATH, or set LEAN to
its absolute executable. The driver follows only Init and local imports,
writes temporary objects outside the checkout, uses one thread and
treats warnings as errors.

```sh
python3 -B order67_lean/floor125/check.py
```

For the independent replay, use Python ≥ 3.11 with assertions enabled,
Git and GNU C++17. With a full checkout containing the historical bases,
recover the archive using manuscript §9. Set HISTORY to the detached
Round 17 worktree, not the live branch. Use a temporary filesystem with
space for the generated catalogues.

```sh
f=order67_lean/floor125
tmp=$(mktemp -d)
python3 -B "$f/replay.py" "$HISTORY" --save-matched "$tmp/rows"
python3 -B "$f/extract.py" "$HISTORY" "$tmp/rows" "$tmp/Data.lean"
cmp "$tmp/Data.lean" "$f/Data.lean"
```

[replay.py](replay.py) pins source, link and output SHA-256 values and
reads historical Git objects. It supports `--links DIR` for verified seeds
and catalogue, or `--matched DIR` for matched14 and matched15. The latter
skips row generation and the independent pruning audit. [extract.py](extract.py)
pins the price files and both matched catalogues. It writes [Data](Data.lean)
deterministically, including the complete sparse price trees. No optimiser,
projection or broad build is used.

The serial regeneration with the initial scoring checks took 10 min 03 s.
The additional independent pruning and pricing pass took 27.6 s and
39.8 s on the two raw outputs. It checked inclusion of every final row,
mutual support, then removed the nonfinal rows in three iterations
by grouping the tokens without a final reverse offer. R14 had 4,364,723
raw lines and the remaining group counts were 143070 → 245 → 20 → 0.
R15 had 5,361,290 lines and 137661 → 241 → 11 → 0. Rescoring the two
matched files took 18.4 s. Regeneration of the Lean data took 19.5 s
and the byte comparison passed.

The final clean serial Lean run took 70.9 s for 49 modules, including
the importing consumer. All 122 public theorem reports passed with
only `propext`, `Classical.choice` and `Quot.sound` permitted.
