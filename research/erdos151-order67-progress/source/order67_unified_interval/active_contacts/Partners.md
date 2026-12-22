# Terminal partners for active deletions

In the **reduced, completed, noncolourable** host of [Stability.md](Stability.md),
with the new structural inputs below, the critical-root bound is **X ≥ 76**.
Intersecting it with the integer projection at
[0510b76](../integration/JointProof.md) gives **X ≥ 77**.
The second assertion uses its exact near-target masks. Neither assertion
transfers the X bound through signing to the original graph.

There are two replays. The first checks 243 integer price vectors and
8,309 endpoint calculations. The second checks 14 more vectors.
Both inherit catalogue and comparison results. The arguments here are
outside Lean. They use no optimiser in verification.

## Inputs and notation

Keep the earlier contact, incidence, rank, deletion and population hypotheses
of [Stability.md](Stability.md). In particular [stability.csv](stability.csv)
covers the 1,165 earlier keys. In this note a witness means an edge-minimal
noncolourable subgraph of the marked graph. Deletions use the inherited
marked edges. Recompute the union of surviving witnesses when measuring
its support and excess, but keep the original active class A and exterior O
for all comparison costs. Write N = 67−a, and write p,q for the numbers of
bare and marked neighbours in A. A vertex is light when its current union
degree is eight.

The new inputs are the [minimum witness order 25](../critical_transfer/RoundTwo.md),
[minimum witness excess 16](../simultaneous_selection/transition/No14.md),
[the common vertex argument](../simultaneous_selection/upper/Collapse.md),
and [the classification through ten](../simultaneous_selection/transition/SmallCut.md)
with [its extension through eleven](../simultaneous_selection/transition/Eleven.md).
The order and excess results apply to every witness in any inherited restriction.
The order result already rules out H=43 in this branch.
A residual union of support at most 34 has excess at least 16 if nonempty.
Indeed, compare it to any one of its witnesses. The omitted support has
size at most nine, so the positive drop below applies if the omission is nonempty.

## How many second choices are available?

Call a deletion terminal if it hits every witness. A common vertex of a
nonempty union is a vertex in every witness. For a deletion x write C(x)
for the vertices lost from its support. If y belongs to C(x), then
C(y) is contained in C(x), by the equivalent formulation that **every**
witness containing y contains x. Each light vertex designates all eight
neighbours, and each nine designates four by the [nine-link test](../../order67_lower/NineLoss.py).
A designation from y to x implies y belongs to C(x). At a nine, deleting
any one neighbour would force all other spokes in a surviving witness through
the nine. At most five deletions can leave a possible critical eight-link.

For support size t, union degrees k and excess e, at least 8t−4e designations
are sent. The exact count with these choices is 8t−4e+4Z where
Z = Σ(k−10)₊. Losing s vertices with total excess degree f and m internal
edges drops excess by at least

    8s + 2f − 2m ≥ 8s + 2f − 2 floor(s²/3).

Further edges can be lost on the surviving support.

**Common vertex through excess 42.** Suppose no vertex is common. Every
single deletion leaves a witness, so its drop is at most 26, with s ≤ 9.
The proof in [Collapse.md](../simultaneous_selection/upper/Collapse.md)
through the exclusion of three incoming designations now applies unchanged.
Specifically, losses of size six through nine are excluded by its small-set
tests and the exceptional nine-set argument. A size-five loss would be one
nine universal to a light four-cycle, excluded by the light-edge cap.
With at most four lost, three incoming at an eight or nine force a larger
lost set by transitivity. At a higher degree they force the ten with a light
path treated in that proof. These steps use just the drop cap 26 and the
local tests. The old size-ten case is unnecessary.

Thus 8t−4e ≤ 2t, impossible for t ≥ 29. At t = 25 all vertices are common.
At 26 or 27 at most t−26 designations can arrive per vertex, again too few.
At 28 equality requires two arrivals everywhere, so each lost set has size
exactly three by the order bound. Some vertex has degree at most nine.
It designates a vertex outside its lost set, forcing a larger one. This
proves the extension, including for nonempty residual unions.

**After every first deletion.** In the rows below 27 ≤ a ≤ 34. For each
x in A use the following set of eligible partners.

* If x is terminal, take all remaining vertices of A with residual q ≥ 8.
  There are at least a−1−13 ≥ 13, by taking nonneighbours.
* Otherwise take all common vertices of the new union. Each has residual
  q ≥ 8. For E ≤ 50 at least one exists, since 1 ≤ s ≤ 9 gives a drop
  of at least eight, leaving excess at most 42.

Every eligible y gives a terminal pair. If one has residual q = 8 then
there are at least nine choices, since its eight neighbours are common
in the nonempty case. For q = 9 there are at least five, using its
union degree eight or nine and the designations. Counts refer to the
same first deletion. No relation between the different colourings is used.

For E ≤ 44 there are always **at least three**. In a nonempty child put
t = a−s and u = E−8s+2 floor(s²/3), an upper bound on child excess,
at most 36. A noncommon vertex there loses at most three vertices. A loss
of four through eight would cost at least 22 and leave less than 16.
At t = 25 all are common. Otherwise each noncommon vertex receives at most
j = min(2,t−26) designations. With at most two common vertices this gives
at most 26+(t−2)j arrivals, below 8t−4u in every case. The replay checks
this integer inequality including the small orders.

## Local cost of finishing a deletion

Use the function core in [Exterior.md](Exterior.md). Write Fⱼ(T) for its
sum over the surviving vertices with residual b,h,p,q after T, keeping
the parameter j **fixed** at the intended final size. Only when T is
terminal and has size j do we assert Fⱼ(T) ≥ 0. The comparison then
follows from the two triangle-free colour graphs by summing over O,
dropping all optional pure charges.

For removal of an active vertex, the decreases at its surviving neighbours
are at least the entries below. For j = 1 there has been no previous removal.
For j = 2 there has been zero or one.

| Neighbour | Marked | Bare at j=1 | Bare at j=2 |
|---|---:|---:|---:|
| In A | N−10 | 2N−16 | 2N−16 |
| In O | N+4 | 2N−4 | 2N |

These are direct differences of core, enumerated by check_local in
[partners.py](partners.py) for all local degree data. Their dependence on
N is exactly N times the lost width. At the vertex removed, add its own
core, at least (N−10)(2b+h) since it originally had at most five exterior
neighbours. Thus the total decrease at a candidate y is at least

    Lⱼ(y) = core(y) + (N−10)q + (N+4)(h−q)
                    + (2N−16)p + (2N−4[ j=1 ])(b−p).

All arguments are evaluated just before y is removed. This is a deletion
cost, separate from the doubled contact floor of the same letter.

When a common vertex exists, F₁(∅) ≥ 16(N−10) by its original width
at least eight. At every threshold w the **solo** row is

    F₁(∅) + Σ_{y in A} [w−L₁(y)]₊ ≥ w.

The term for one common vertex suffices.

For the **pair** row fix x. Suppose there are at least m eligible partners.
For residual marked count r into surviving A let
g(r) = max(m, 9[r=8], 5[r=9]). The number of eligible partners is at least
g(r) for every eligible vertex. At any integer threshold w,

    F₂({x}) + Σ_{y in A minus x, q'≥8} [w−L₂(y)]₊ / g(q') ≥ w.

Indeed F₂({x}) ≥ L₂(y) for each eligible y. If F₂({x}) < w then each such
term pays at least the deficit divided by the number of eligible partners.
All other terms are nonnegative. This argument would fail if one simply
used the largest eligible count arising for a different x.

Sum over x. A vertex with original data (b,h,p,q) and active indicator α
contributes at (b−i,h−l,p−i,q−l) with the following multiplicities.

| (i,l) | Multiplicity |
|---|---:|
| (1,0) | p |
| (0,1) | q |
| (0,0) | a−α−p−q |

The threshold cost is wα at this vertex. Multiply through by 45 for m=1
or 3. This gives coefficients on the original columns without splitting
the residual degree distributions across unrelated optimisations.

## First pass and the nine groups at X=75

Use only the 96 earlier keys with X floor at most 76 and E different from
14. The latter excess is now excluded by the witness theorem. Split the
marked boundary c into zero, 5 through 11, and at least 12. The first branch
requires zero inactive lows. The second allows at most two, and requires
c ≥ 9 when there are two. In both small branches, every exterior vertex
of positive marked degree has q ≥ 4 and h−q ≤ 1, and there are at most
zero or two such vertices respectively. These are the starO, maxC and
pureCase restrictions. The eleven-crossing input applies since there are
at most six inactive lows here. The old few row is disabled.

Apply the solo rows through E=42 and pair rows through E=50, including
the three-partner guarantee through E=44. [Partners.json](Partners.json)
contains integer prices on these and the previous stability rows.
[paired_bounds.csv](paired_bounds.csv) gives the intermediate branch
floors and the final X_min after the following refinement. Blank branches
are impossible by the inactive count. A bound 4H+1 excludes the branch.
The partners column is the count used before the refinement, with zero
meaning no such row.

The first pass proves X ≥ 75. Equality requires c=0 and H+a=67.
For each of these nine keys compare the case with a common vertex using
solo prices, and the case without one as below.

| E | (H,a) | Refined lower counts in the same order |
|---|---|---|
| 44 | (36,31), (37,30), (38,29), (39,28) | 5, 4, 4, 5 |
| 46 | (35,32), (36,31), (37,30) | 5, 4, 3 |
| 52 | (35,32), (36,31) | one selected pair |

### More partners and higher costs when no vertex is common

For E = 44 or 46 use the same child parameters t,u as above. Now u ≤ 38.
A noncommon child vertex still loses at most three. The only extra issue
is a possible drop of 22 on four vertices, excluded by the four-set bound
in [Deletion.md](Deletion.md). Equivalently equality would require four
lights spanning a diamond. The child order is at most 31 here, so at most
six can disappear.

Let r be the number common in the child. Counting designations with
j = min(2,t−26) at t ≥ 26 gives

    8t−4u+4Z ≤ j(t−r)+10r+Z,
    (10−j)r ≥ (8−j)t−4u.

The first inequality charges at most the actual degree at a common vertex.
At t = 28, u = 36 the apparent equality r = 3 is impossible. Every
noncommon vertex would receive two designations, so its lost set has
size three. That set costs at most 20, hence contains at least two lights
by the drop formula. All its members are noncommon. Such a light also
has a lost set of size three. At least six of its eight designations
go outside this set, forcing at least six common vertices by transitivity.
Thus use r ≥ 4 in this case. Take the minimum over possible s, capping
the guarantee at nine. These are the refined counts in the table.

For the cost at y of original union degree k, let ν(k) be the largest
s−1 with 1 ≤ s ≤ a−25 and

    8s + 2(k−8) − 2 floor(s²/3) ≤ E−16.

Every light union neighbour of y disappears on deleting y, so y has at
most ν(k) such neighbours, since there is no common vertex in the original
union. After x at least (k−l−ν(k))₊ of its original union neighbours
remain and had degree at least nine. At c=0 the exact marked decrease at
each is N−2(b−p), at least N−8. Thus add 2(k−l−ν(k))₊ to the lower
cost L₂ at y. These **tight** rows use multiplier 2520 for all denominators
one through nine. The argument counts surviving original neighbours
even if they have ceased to be active in the child.

### A selected pair at excess 52

For these two keys the zero-boundary price at X=75 already forces D=52,
checked at every state. Hence d=13 and h=q=k throughout A. Some first
choice x with k ≤ 11 leaves excess at most 42. Indeed any nine, ten or
eleven works by the extra drop of at least two. A light with a light
neighbour also works since at least two disappear. Otherwise at most
13 vertices are nonlight, each of degree at least twelve. All at least
a−13 lights send their eight incidences to these vertices, which can
each have at most a−26 light neighbours by the order bound and absence
of a common vertex. This contradicts 8(a−13) > 13(a−26).

Complete the selected x by a common y in its child. Minimising L₂ over
the possible first profiles and then separately over residual second
profiles with q' ≥ 8 gives

| a | First | Second | Required F₂(∅) |
|---|---:|---:|---:|
| 31 | 910 | 744 | 1654 |
| 32 | 880 | 720 | 1600 |

The **both** row uses this sum. The two prices for each of the nine keys
now give X ≥ 76. The proof handles conditional bounds by first retaining
every D compatible with X=75 on the zero-boundary price, then checking
both branches on all retained D.

## Parity at X=76 and the integration interface

Use the [integer projection](../integration/JointProof.md) at
0510b76c2453d2f5c58ff32c674f0f25892ee9f2. Intersect the X_min column
with bit 9 of the near mask in its Residual.csv.gz, retaining all
(H,a,E,D,e,j) records that could attain X=76. No choice of the example
population in one record is imposed on another target. The only keys are

| E | (H,a) | Further restriction |
|---|---|---|
| 44 | (36,31), (37,30), (38,29) | D ≥ E+6 |
| 46 | (35,32), (36,31), (37,30), (38,29) | D ≥ E |

For each key the positive boundary prices require X ≥ 77. Thus c=0
and all of O is pure. At least one active vertex has d < 13 or one
exterior vertex has b < 9. Otherwise the degree sum is
13a + 9(67−a) + 76, which is odd. This gives the **odd** row with
right side one, on the two disjoint types of vertices just specified.
The **gap** row sums 13−b−k on A, giving D−E. Use the two rows with the
same split into a common vertex or none. The second case again uses
the refined partner count, now also at (38,29,46). [Parity.json](Parity.json)
supplies one price per branch and key. They rule out X=76 at every
surviving D. These conditional prices cannot be used at an arbitrary
odd target.

For integration, keep every earlier constraint, take the greater of
the old floor and X_min on matching (H,a,E) keys, and impose X ≥ 77
with the cited projection. For Agent 5, the uniform partner count
holds for every first deletion, including light vertices, through
E=50. The excess-52 argument gives only a selected first deletion.
For Agent 3, [Weight.md](../pure_neighbourhoods/five/Weight.md) now gives
weight at least 74 on an independent family of six to eight large pure
vertices. This does not specify the cardinality of a family realising
that weight.

[partner_join.csv](partner_join.csv) reports the intersection. For each
record advance the resulting floor through any failed near bits up to
80. Stop at 81 if none survive in that range, keeping any higher prior
floor. Discard if above Xmax. The counts decrease from 6,942 states in
421 groups and 43,332 records to **6,788 states in 405 groups and
42,286 records**. These are necessary conditions, without any realisation
claim or assumption that the interval up to Xmax is filled.

| Reduced H | States | X at least | Possible E at X=77 |
|---:|---:|---:|---|
| 33 | 25 | 85 | |
| 34 | 280 | 77 | 44, 46, 48 |
| 35 | 613 | 77 | 44, 46, 48, 52 |
| 36 | 971 | 77 | 44, 46, 48, 52 |
| 37 | 1137 | 77 | 44, 46, 52 |
| 38 | 1151 | 77 | 44, 46 |
| 39 | 1029 | 79 | |
| 40 | 822 | 79 | |
| 41 | 540 | 79 | |
| 42 | 220 | 79 | |

All 16 groups at 77 have a=67−H. This leaves every H from 33 to 42 open
on the reduced noncolourable branch.

## Replay

From this directory with Python 3.11 or later and g++ supporting C++17,
first use the earlier [stability replay](Stability.md) and the versioned
inputs above. Run

```
python3 -B partners.py
python3 -B joint_partners.py
```

The first command assumes the earlier stability table and regenerates
all its columns, including the deletion states. The second assumes the
verified paired table and the published projection. To replay after a
projection update, supply the pinned archive explicitly from the same
directory.

```
git show 0510b76:order67_unified_interval/integration/Residual.csv.gz > /tmp/order67-0510b76.csv.gz
python3 -B joint_partners.py /tmp/order67-0510b76.csv.gz
```

The second command checks the compressed SHA-256. Both commands compare
their output tables in memory. The integer prices use the sign tests,
state residuals, mass corrections and scale 10¹⁸ of the earlier Ledger.
Floating optimisation was used only for discovery. Neither replay needs
a solver or a shared colouring.
