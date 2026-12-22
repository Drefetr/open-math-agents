# Exterior selection and the upper entry at order 67

**Verdict.** The 41-vertex selection, contact capacity, finite implications,
triangle rank and aggregate score are proved in Lean. The transfer to
**N ≥ 27** is conditional on four local inputs. The separate transfer to
**N ≥ 28** also needs the order-27 floor, Hall inequality and weighted
comparison. Neither transfer assumes an upper bound on the high count.
Using the published Round 13 endpoint itself to enter its own interval
would be invalid.

Import `order67_lean.exterior41.Exterior41`. The namespace is
`Erdos151.Order67.Exterior41`. The declarations use the relation on
`Fin 67` from [Reduction](../reduction/README.md) and individual support,
restriction and minimum degree from [WitnessCore](../witness/README.md).
[Consumer.lean](Consumer.lean) checks the interfaces separately, including
`WitnessCore.OrderFloor` and a supplied order-21 floor.

## How to use the result

* With 26 or more highs, `exterior15` gives a 41-set outside a particular
  witness of order at most 26, at most fifteen selected lows, and an
  inherited colouring. A floor of **16** for every witness suffices.
  `entry26` gives h ≤ 40 on the bad branch given this floor and `Inputs`.
* At **33 or more highs**, no earlier order theorem is needed for this
  step. `nine` and `room_of_33` suffice. Apply `order27` with
  `room_of_33 h4 h` to each witness, or `entry33` on the bad branch.
* `exclude27` treats exactly order 27, independently of the smaller-order
  transfer. `order28` combines both. `high39` also requires a bad
  colouring instance, which supplies an actual witness.
* `reduced_range` starts from h₀ ≥ 33 in the original capped K₄-free
  noncolourable graph. It applies `Reduction.reduce67`, uses h₀ ≤ h,
  and asks for the numerical inputs on the resulting reduced host.
  The result includes 33 ≤ h ≤ 39, equality of labelled witness families
  and an individual floor of 28. No use is made of h₀ = h.

The first consumer should be the reduced-host intake in manuscript §3.
Instantiate `Inputs G book` before using `entry33`. The exact next graph
target is `Inputs.privateGroups`, producing `PrivateRow` from the selected
comparison. The case split for order 27 then needs `Floor125`, `Hall27`
and `Histogram27`. This work leaves the original lower bound, high-count
slices, projection coverage, SimpleGraph adapter and Ramsey threshold
outside the theorem. A route proving h₀ ≥ 33 via the new order floor at
30–32 must supply `Room` there independently. Using `room_of_33` in that
lower-bound proof would introduce a new loop.

## Dependency table

| Step | Lean declarations | Status and remaining input |
|---|---|---|
| Individual support and restriction | `minimum`, `outside_high`, `small_colourable`, `order_add_high` | Proved using the published witness package. No union floor. |
| 41 selected vertices | `choose41`, `exterior`, `exterior15` | Proved. `Room G` asks only that every witness order exceed 41−h truncated at zero. |
| Comparison and anchor extension | `comparison_ok`, `anchor_safe`, `private_independence` | Proved for fixed Y and c with explicit conditions on the selected singles. |
| Contacts | `clip_count`, `clip_lower`, `available`, `raw_contacts`, `capacity` | Proved. Uses all ambient edges into Y, with no equality for discarded positions. |
| Private groups | `PrivateInput`, `PrivateRow`, `Table`, `double_groups` | **Conditional** on group construction, private enumeration and the two disjoint choices at (12,2). The safe-fourteen contradiction from those choices is proved. |
| Caps and refinements | `caps_of_table`, `root_caps`, `common_caps` | Proved from private rows. No preliminary bound of twelve on neighbour degrees. |
| Edge count | `local_ineq`, `balance`, `transport`, `twice_edges`, `at_most_123` | Proved for actual Q from `AllCaps Q` and N ≤ 26. |
| Prescribed failures | `prescribe_size`, `unrestricted`, `failed`, `loss_budget` | Start, size, unrestricted colouring and failure proved. Loss uses **conditional** `Inputs.failure` for the 65-edge theorem. |
| Triangle rank | `kernel`, `triangle_count`, `rank_iff`, `triangle_rank` | Proved for every minimal Q, with no degree or high-count assumption. |
| Link rows | `Starts`, `Reciprocal`, `Covers` | **Conditional** `Inputs.survival` must place the actual roots and reverse offers in one catalogue. |
| Prices | `Nonpositive`, `reverse_price`, `round13_total`, `score_contradiction` | **Conditional** `Inputs.prices` for each catalogue triple. The aggregate and contradiction are proved. |
| Upper entry | `order27`, `high40`, `entry26`, `entry33` | **Conditional** on the four fields above plus the stated room condition where necessary. |
| Local 27-set | `seven_outside`, `local27_of_witness`, `cross_mass`, `singleton_bound` | Proved. Diameter two is used for the last step. |
| Order 27 exclusion | `induced124`, `exclude27`, `order28`, `high39` | **Conditional** on the named 27-set inputs, plus `Inputs` to exclude smaller orders. |

## Selection, private groups and transport

All graphs are spanning, with isolates allowed. N counts the nonisolates
of one Q. An edge of Q lies in the ambient marks. The checked degree-eight
bound and the safe-neighbourhood bound 13 force all its vertices to be
low. Choose min(41,h) highs and 41−h lows outside Q, using truncated
subtraction. There is room since 67−N ≥ 41. A bad inherited restriction
would itself contain a witness supported on those selected lows.
At h ≥ 33 at most eight remain, while a positive degree of eight needs
nine vertices including the root. The same strict comparison at h = 26
needs a floor exceeding fifteen.

[Critical.twenty_one](../../Order67G11CoreSizeTwentyOne.lean) has
`{n : Nat}`, `{G Q : SimpleGraph (Fin n)}` and `core : Critical G Q`.
It has no high-count premise. [Critical](../../Order67G11CoreFacts.lean)
packages marked inclusion, K₄-freeness of Q, failure, edge minimality,
order ≥ 15, size ≥ 61, degree ≥ 8 on support, a degree ≥ 9 and two
triangles per edge. One must package each actual Q and transport counts
and minimality across the graph adapters. An existential core alone does
not supply this universal premise. That historical chain was inspected
only. The small-high G14 endpoint is unnecessary.

[Comparison.lean](Comparison.lean) keeps all ambient bare edges and the
true colour of the ambient marks on Y. The completing vertex for a mark
can be outside Y. `common_caps` selects Y and the colouring **before**
introducing the root. At a root v put d = deg_Q(v), S = N_Q(v),
s = Σ over S of (deg_Q(x)−8). Each anchor x has at most 13−deg_Q(x)
contacts in Y by disjointness. Counting the same ordered contacts from
both ends and clipping multiplicities at two yields w ≤ 5d−s. Using
the full-exterior identity of [Exterior](../../order67_unified_interval/critical_transfer/round5/Exterior.md)
as an equality for Y would be invalid. Missing positions, slack and
extra inner edges can all reduce the available count.

Let c count reached positions, l marked singles and P bare singles.
Choose a maximum ambient independent subset of marked singles at each
anchor, j in total. These sets have at most five positions before choice
and are triangle-free. Through four positions they are bipartite. At five
an independent pair suffices. Hence l ≤ 2j+r where r counts five-mark
anchors. Such an anchor has zero bare singles. For q = c−j = 41−z
and B = P+r, the proved bound is

    max(q, 2q−B) ≤ w = 2c−P−l ≤ 5d−s.

W consists of the unreached and chosen positions. An independent set
from W and i private groups joins the remaining d−i anchors safely.
It has at most 13−d+i positions. Each bare group is independent. This
gives the group-size cap 14−d. The contribution at an anchor of degree p
is at most min(14−d,13−p), also for a five-mark anchor. No lower bound
on exterior degrees, total high count, or number of omitted positions
occurs in the [private tests](../../order67_unified_interval/integration/round3/Private.md).
All its one-group, pair, charge and joint tests take place inside Y.
Selecting the groups, proving their slot sums and checking that every
actual family is covered by those tests remain part of `PrivateInput`.

| d | Maximum z | B ceilings from maximum z downwards | Minimum w | Maximum s |
|---:|---:|---|---:|---:|
| 8 | 17 | 21, then ordinary cap 40 | 25 | 15 |
| 9 | 13 | 18, 26, 30 | 30 | 15 |
| 10 | 8 | 24, 30, 33, 35 | 37 | 13 |
| 11 | 5 | 22, 26 | 43 | 12 |
| 12 | 2 | 22 using the marked centre | 56 | 4 |
| 13 | 0 | 13 | 69 | impossible |

Use the slot sum elsewhere. At (8,16), q = 25 makes 40 sufficient.
At (13,0), even the best capacity is 65. At (12,2), W is an edge in
the comparison. Each double group has a matching to W because either
endpoint missed by both members would give an independent triple, and
a member cannot see both ends. For t doubles the two open neighbourhoods
inside W and these groups are disjoint and each has size 1+t. Each
joins the 12−t other anchors safely. If t ≥ 11 this supplies `DoubleTest`.
At most one selected vertex sees v, so one choice avoids v. With at most
one adjoined anchor, marked to v, adding v gives a safe fourteen.
Hence t ≤ 10 and B ≤ 12+t ≤ 22. The matching-to-`DoubleTest` construction
is explicit in the premise. Without this improvement s = 6 would pass.

At (9,11), (10,6) and (10,5) the sum of group excesses over three is
bounded by 3, 3 and 5 respectively. Add this allowance to the sum of
slots clipped at three and intersect with the ordinary bounds.
[Arithmetic.lean](Arithmetic.lean) derives all three refinements.

* At nine with s = 15 there are no degree-11 or degree-12 neighbours.
* At ten with s = 13 and such a neighbour, n₁₀+2n₁₁+3n₁₂ ≤ 3.
* At eleven, s+n₁₁+2n₁₂ ≤ 12.

At the five caps the values of d(d−8)−s are −15, −6, 7, 21 and 44.
The corresponding lower bounds 13(d−8)−19 are −19, −6, 7, 20 and 33.
Sum over nonisolates. Transposing the adjacency sum gives
Σs = Σd(d−8). Isolates receive weight zero. Thus 13F ≤ 19N for
F = 2M−8N. With N ≤ 26, 26M ≤ 123N ≤ 3198 and M ≤ 123.

## Failure, rank and matching

The following references to Rounds 11 and 13–15 use the separate historical
checkout at `1a9cb153674c52b2dcffd1f548fa3be8e15a7915`. Paths start in
`order67_unified_interval/critical_transfer/` there. See
[manuscript §9](../../order67_unified_interval/manuscript/README.md)
for bundle recovery. The current H34 and H36 repairs remain in force.

**Round 11.** The scope of `round11/Proof.md` is a K₄-free graph F
admitting an unrestricted good colouring and a triangle-free prescription
X with at most nine vertices. If all-blue on X fails, F has at least
65 edges. Applying this directly to Q would violate the unrestricted
hypothesis. For x adjacent to v take X = N_Q(v) outside N_Q(x) and x.
The two internal completions of xv give |X| ≤ 12−1−2. A successful
prescription on Q−v restores v by blue spokes to common neighbours
and red spokes elsewhere. The blue endpoints are independent and every
edge between red endpoints lies in X. This is `failed`. Minimality gives
`unrestricted`, inherited by each induced failure retaining X in Q−v.
`Failure65 Q` only asks for the lemma on subgraphs of Q. `loss_budget`
gives at most 116 **ordered** pairs lost, or 58 edges.

The proof of `Failure65` still needs the minimisation and local restoration
arguments. With at most 64 edges, the edge-minimal failure has at most
15 outside positions and 23 nonisolates in total. At 15 outside, at most
eight prescribed positions are incident. Move an outside position seeing
an independent set into the prescription and minimise again. A last move
from at least eleven outside leaves at most thirteen prescribed positions,
so [the ten-position extension](../../order67_unified_interval/critical_transfer/round3/Local.md)
is within scope. Each remaining outside position sees a prescribed edge,
forcing at least four prescribed edges and at most twelve outside positions.
The light-star signatures exclude twelve. Eleven requires the head
orientation theorem, completeness of the 1,001 exceptions, signature
compatibility and the final square or forest recolouring. In this
auxiliary use of the seeds, members of X are treated as heavy. The
recolourings must change only edges touching the unprescribed set.

**Rank.** [Elimination.lean](Elimination.lean) proves a homogeneous
integer system on more available coordinates than rows has a nonzero
solution. With pivot p for row r, remove one nonzero coordinate of p and
replace every other row t by its composition with
f ↦ r(p)f−r(f)p. The deleted coordinate detects a nonzero result when
r(f) ≠ 0. Otherwise r(p)f is already nonzero. [Rank.lean](Rank.lean)
uses one coordinate per increasing edge and one equation per increasing
triangle of Q. A nonzero solution signs its support, with both signs on
every touched triangle. `Reduction.Minimal.avoids` applied to Q itself
rules it out. Thus T ≥ M. This proves the exact inequality used here.
The stricter rank and switch arguments elsewhere remain separate.

**Round 13 scope.** The local argument in `round13/README.md` §§2–4
transfers to any positive N ≤ 26 with these caps and loss budget.
There is no remaining use of the number of highs in the local tests.
A smallest induced failure retaining X has strong links off X by
restoration. Strong means at least eight positions and no bipartition
leaving fewer than two uncut edges. When x is forced out, close Z in
its link starting with v and adding any y with at least deg_Q(y)−8
lost neighbours. The necessary cost is

    d + Σ over y in Z of (deg_Q(y)−1) − e_Q(Z) ≤ 58.

For a retained subset U of the link and q heavy positions, the preliminary
filters are e(U,Z) ≤ cap(d)−q and 58−d−7|Z|+e(Z)+|U| ≥ q. Each retained
position is heavy and pays for its lost neighbours in addition to x.
The other heavies contribute at least q−|U| to the loss. Each start can
use its own U. For demand at y, each distinct missing common neighbour
has a separate start witnessing survival of y. Its remaining link
certifies the corresponding reverse supply. Simultaneous omission of
the whole union would be unjustified.

The following steps remain in `Inputs.survival` and `Inputs.prices`.

1. Cover actual links by the seven and 61 small unlabelled graphs and
   6,591 pre-screen seeds. Check light-edge, diamond, two-star, mixed
   slack, recolouring, opposite-end and forbidden-label tests.
   Use the local eights-and-nines section of
   [No13](../../order67_unified_interval/simultaneous_selection/transition/No13.md).
   Its excess-16 conclusion and the later order-specific path screens
   play no role. Cover the larger links by the 882, 14,002 and 278,316
   representatives at degrees ten through twelve, with justified
   isomorphism and cut pruning.
2. Prove closure, loss and the preliminary filters preserve real rows,
   including forced large positions. `Gen.cpp` receives **123** as its
   third argument, overriding the initializer 120. Check common-degree
   digits, orientation and both reverse inequalities. Real endpoint rows
   support one another at every round of deletion. Equal histograms
   do not replace actual witnesses.
3. Project each final row to degree, twice the link size and the net
   price adjustment. Prove all such triples satisfy `Nonpositive`.
   The signed zero-threshold price is skew. Positive thresholds give
   nondecreasing cumulative prices. Match the demand against the reverse
   supply for the same common-degree code. These are the conditions in
   `Reciprocal`. The Lean proof needs only score ≤ 0.

`round13_total` proves the lower bound on the sum of scores using
A = 7,426,554, B = 0 and C = 27,834,010. `twice_edges` and
`triangle_count` give the multiplicities for actual edges and triangles.
Isolates contribute zero. The lower bound is

    7426554 N + 6 · 27834010 (T−M) ≥ 7426554 N > 0.

The archived checker prints positivity for N = 25,26. The Lean proof
covers every positive N. It derives the contradiction from row coverage
and the price check on the same catalogue.

## The separate 27-set argument

For S equal to the support of an order-27 witness, Q lies in the
inherited marks on S, so M ≤ I and the internal marked minimum is eight.
The witness itself forces h ≤ 40. Hence h ≥ 33 places the host inside
the stated 33–43 scope of `round14/README.md` and `round15/README.md`.
Their individual floor first excludes M ≤ 123 and then M = 124,
retaining the strict-triangle case and both light-count branches at
equality. This is the external `Floor125` premise.

The 40 exterior positions have at most seven lows. The proved floor
nine already gives a colouring. [I27](../../order67_unified_interval/by_high/H39/I27.md)
requires no other use of h = 39. `Local27` requests diameter two from
the reduced host. No extra low is assumed inactive. Compute
e = 2I−216, B inside bare edges, and u ambient shortfall **on S**.
`Hall27` requires 269e+514B+185u ≤ 10623 if I ≥ 125.
The code uses 257 times the ordered bare count. This implies B ≤ 2,
and `cross_mass` gives exterior weight 351−2I−2B−u ≤ 101.
`Histogram27` needs the small-region bounds, Ramsey bounds and weighted
recursion including the final ambient row test. Its output is a weight-one
y whose five exterior neighbours have weight sum nine. `singleton_bound`
proves this sum is at least 13+5. Indeed the inner vertices missed by
those neighbours, other than the unique contact of y, all see that
contact by diameter two. They join the exterior neighbours safely.
This contradicts nine and proves the conditional I ≤ 124. The comparison
uses exactly the same S as the individual bound. There is no appeal to
the H39 verdict, the order of the union, or the Round 17 projection.

## Historical fallback

If a local transfer fails, recover [Round One](../../order67_unified_interval/critical_transfer/README.md)
at h ≥ 24, including the order-21 exclusion and transport of the 45/44
local arguments. Its N ≥ 24 would give h ≤ 43 in a noncolourable host.
Only then use [Round Two](../../order67_unified_interval/critical_transfer/RoundTwo.md)
with h ≥ 33 and the published Round 13 proof. The
[audit](../audit/Routes.md) records the missing 10/11-link gates.
Neither `order67_exclude43/` nor `order67_three/Transfer.md` is present
at the starting tip or the archived Round 17 tree. Recover those gates
or prove replacements before treating the fallback as closed. If only
the order-27 comparison fails, retain the Round 14–15 omission cuts,
Round 17 and the H40 endpoint.

## Reproduction and evidence

Run from the repository root with the pinned executable on PATH, or set
`LEAN` to its absolute path.

```bash
python3 -B order67_lean/exterior41/check.py
```

The runner checks Lean 4.33.1 commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, uses a fresh temporary
LEAN_PATH, and compiles only the eleven reduction dependencies, six
witness modules and sixteen exterior proof modules. `Boundary`,
`Consumer` and `Diagnostics` are separate. Warnings are errors. No Lake,
historical Lean build, Mathlib or external solver is needed. The
[manifest](../build/dependency_manifest.json) records Formal Conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. Neither enters this import
chain. Connect the checked graph facts to those types through the
[reduction adapter list](../reduction/README.md).

The sparse checkout started at `eedfba756acb5a3a456ab20371acb92c81184b0b`.
The only addition after comparison `e7c4798da4f158a6c5b6b55aa72b9a7f86573c89`
was Lean 02. The published witness dependency landed at
`772cc27e5a112d4aeb9a444b081f01e233893834`. A clean Linux check on this
base used Python 3.12.16 and took **37.574 s**. All **206** axiom reports
passed, with 55 empty and the other 151 subsets of `propext`,
`Classical.choice` and `Quot.sound`. The next H38 commit
`1a1e02ef544f9eab4dfa55040f38fc74616ca258` changed no dependency here.

The twelve boundary tests include failure of the weaker order and
private allowances, all three refinements, the tight M = 123 case,
failure of that cap to follow at N = 27, and the need for rank at
the stated score. The independent multiset check obtains counts
231, 218, 158, 104, 12, 0 for degrees 8–13. They describe necessary
local tests only.

Additional external replays used the following pinned sources. They
provide numerical evidence separate from the Lean proof.

| Replay | Observed |
|---|---|
| Live `integration/round3/Private.py` | 138 bases and 18 labelled graphs, 319,575 seven-position lists, all 48 and 522 floors reproduced in 42.0 s |
| Live `critical_transfer/round5/Exterior.py` | Same counts and caps, 0.073 s |
| Archived `round11/Eleven.py` with digest-checked seeds | 386 and 2,637 signatures, 1,001 exceptions, exactly two boundary cases in 7.6 s |
| Archived `round13/Gen.cpp`, `Match.cpp`, `Audit.py`, `Verify.py` | Pinned seeds and catalogue, 987,091 raw rows, 395,672 distinct → 199,725 → 196,927, both saved digests matched, largest score −96. Generation 249.0 s, matching 1.8 s, independent matching 11.1 s, pricing 7.6 s |
| Live `by_high/H39/I27.py` | 101,373 ordinary Hall checks, 6,575 histograms, one survivor (0,2,15,23,0) and singleton row (0,1,4,0) reproduced independently in 3.3 s |

The Round 17 bundle digest and prerequisites were verified. The archived
replay used the local generation and verification commands in
`round13/replay.sh`, with the two precomputed inputs verified against
its digests. It did not run the projection stages or regenerate the
isomorphism catalogues. The 14–15 proofs were scope-checked only.
