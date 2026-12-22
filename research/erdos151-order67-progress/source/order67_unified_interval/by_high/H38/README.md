# Reduced H = 38 at order 67

**Excluded in the reduced noncolourable branch.** See the
[final proof and replay](spanning/README.md) and
[empty residual](spanning/After.csv.gz). All 31,072 Round 17
record/X pairs are accounted for. Every remaining witness would
span all 29 lows and require at least 130 edges. The host forces
at most 129 induced marked edges on those lows. This result is
computer-assisted outside Lean and concerns reduced H only.

Run these commands in order from the repository root for the H38
steps, using Python 3.11+, GNU C++17 and an LF checkout.

    python3 -B order67_unified_interval/by_high/H38/Check.py
    python3 -B order67_unified_interval/by_high/H38/overlap/Replay.py
    python3 -B order67_unified_interval/by_high/H38/spanning/Replay.py

The first checkpoint below is historical. The
[28-active exclusion](active28/README.md) and
[overlap argument](overlap/README.md) then leave 55 records and
619 record/X pairs, all removed in the final step.

## Initial reduction

Every individual edge-minimal noncolourable
witness has order 28 or 29. It has at least 125 edges at order 28
and at least 127 at order 29. The union has at most 136 edges on the
projected records. A second greedy deletion requires order 29 for the
initial union, a last witness of order 28 and at least 133 union edges.
The deductions and computations in this directory are outside Lean.

## Exact result

| Unit | Round 17 | Surviving |
|---|---:|---:|
| (H,a,E,D) | 508 | 216 |
| (H,a,E) | 30 | 15 |
| (H,a,E,D,e,j) | 2,993 | 714 |
| Record/X pairs | 31,072 | 6,100 |

Here are **all 74** surviving (a,U,I,j) groups. Within each row take
every integer U shown and every indicated I for that U.

| a | Inactive lows | j | U | I |
|---:|---:|---:|---|---|
| 28 | 1 | 1 | 125–129 | U through 129 |
| 29 | 0 | 1 | 127–132 | U through 135 |
| 29 | 0 | 1 | 133–136 | U through 136 |
| 29 | 0 | 2 | 133–136 | U through 136 |

The first line contains 140 records and 781 bits. The next two together
contain 520 records and 5,040 bits. The last has 54 records and 279 bits.
The lexicographically first key (38,28,26,31,26,1) has U=I=125 and
X=92 through 109. Here every witness spans, and necessarily equals
the full induced marked graph on A. The inactive low is the sole
positive marked exterior vertex, with five crossings and a five-cycle
as its marked link by the reduced cut condition and nonbipartiteness.
This is an unresolved necessary profile. No graph is certified.
The lowest X in any remaining record is 83.

## Replay and provenance

From the checkout root, with Python 3.11 or later and GNU C++17, run

    python3 -B order67_unified_interval/by_high/H38/Check.py

Use --emit only to regenerate tables. Builds and seed generation use a
temporary directory. No optimisation solver is required. Audit.py also
runs independently to verify just the published partition.

The first GitHub fetch gave 5e293561975f2316af44f4aab2c2822dc96a08ac.
The shared Order67-40High.bundle comparison tip
1a9cb153674c52b2dcffd1f548fa3be8e15a7915 was 29 commits ahead.
We checked that revision separately and ran python3 Impact.py and
python3 Frontier.py in critical_transfer/round17. The fresh publication
worktree uses 3c85b078c0dc89c619d86f4d8eed6b85cbcf1ddf. This adds
the [H39 calculation](../H39/README.md) to the first remote revision.
The new 39-position bounds are incorporated in [Coverage](Coverage.md).
That commit does not contain the historical Round 17 source tree.
The checker uses its [identical snapshot](../H39/Round17.csv.gz)
when the original is absent. Both it and Populations.csv are hash
checked. The After.csv.gz input digest is

    306697cf17ff448cacfc17aded7ed00839643169dd35890c640f5e6d0bcdb0d6

The publication checkout then advanced to
a7791e83fc69e8372c3fe3f38189e69462dde303. Changes since 3c85b07
were confined to H35 and H40. They do not change the inputs here.

References to critical_transfer rounds 11–17 in the notes refer to
the comparison tip. In particular the 65-edge prescribed failure
theorem (Round 11), forced losses (12–14), minimum order 27 (13)
and individual floor 125 there (14–15) are imports. The replay
verifies our new cuts conditional on those results. It does not
reconstruct the complete historical graph or catalogue proofs.

## Graph and edge sets

Use [MiddleAudit](../../integration/MiddleAudit.md),
[Proof](../../integration/Proof.md) and [JointProof](../../integration/JointProof.md).
The completed reduced graph on 67 vertices is K₄-free, has degrees
six through thirteen, diameter at most two, no safe fourteen and no
nonempty signing. An ambient edge in no triangle is bare. Safety
forbids both triangles and bare edges. High means bare degree at
least six. H=38 concerns the reduced host only. H₀ denotes the
original count. X is the pure excess, the sum over pure vertices of
the positive part of bare degree minus nine.

All restrictions keep the inherited markings. The marked graph has
no red/blue edge colouring avoiding monochromatic triangles. Each
edge-minimal witness Q has minimum degree eight on its support and
hence contains only lows. Write R for their edge union, A for its
support, a=|A|. In particular each active has at least eight internal
marked neighbours. Use M=e(Q), U=|E(R)|=4a+E/2 and I=4a+e/2 for
the induced marked size on A. Thus M≤U≤I. The total active bare
deficit from five is D=e+c+u with marked cut c and total active
ambient shortfall u. At a=27 or 28 the two or one inactive lows
are in the exterior. Each has positive marked degree by reduction.
The [small cut](../../simultaneous_selection/transition/SmallCut.md)
requires c≥9 or c≥5 respectively. Neither exterior calculation
silently assigns high degree constraints to those lows.

## Deletion and overlap

For s actives outside one order-27 witness, summing their union
degrees gives U≥125+8s−floor(s²/3) by Turán. A stronger ordered
bound holds for every sequence deleting currently active vertices.
A witness minimal in the remainder is also minimal in the original
graph. At each step before the last, charge eight surviving union
edges at the vertex actually deleted. They are distinct over the
steps and disjoint from a last witness. Hence

    U ≥ M_last + 8(j−1).

At a=29,j=3 only order 27 fits at the last step. All six records have
U=I=140, below 141. Equivalently the two omitted degree eights
required by unordered equality are adjacent. The second link would
lose one of its eight spokes before its vertex is deleted. This
simultaneous obstruction precedes any link choice inside Q. Check.py
applies it to each of the eight 125-edge populations with IDs
41,51,52,53,54,62,63,64. Both a=28,j=2 records have U=I=133.
There the deleted vertex has exactly eight union spokes, and the
remaining 125 edges coincide with Q. [Coverage](Coverage.md)
rules out the entire 27-set even without that equality. This also
disposes of a=27 and the order-27 part of a=29,j=2.

[Floor28](Floor28.md) proves M≥124 at order 28.
[Raise28](Raise28.md) then rules out equality by strict triangle
rank, shared incidences and prescribed losses. [Floor29](Floor29.md)
gives M≥127 at order 29. These concern individual witnesses, even
when they have different edge sets on a common support.

For a=29 let Q be any order-28 witness omitting x, necessarily the
first deletion if Q survives the first step of a length-two run.
Choose a witness P through x. For k=deg_R(x) put L=U−M−k. Then

    k≥8,   L≥0,   U≥133,
    |E(P) ∩ E(Q)| ≥ |E(P)|+M−U,
    |E(P) outside E(Q) away from x| ≤ L.

The overlap graph uses at most the common vertices, and each witness
must miss an edge of the other by minimality. At U=133 we have k=8,
M=125 and L=0. P uses every spoke at x and misses at least one edge
of Q. If P has order 28 as well, its omitted vertex y cannot be
adjacent to x. Removing y costs at least eight in Q, forcing exactly
eight, |E(P)|=125 and P−x=Q−y on 27 vertices. This common remainder
has 117 edges and is colourable. If P spans 29, it has 127 to 132
edges and uses 119 to 124 of the edges of Q. More generally the
two order-28 case needs a common 27-set with induced union size at
least max(M−deg_Q(y), |E(P)|−deg_P(x)). These constraints use no
assumption that the whole union is critical.

If j=1, the chosen vertex is common to all witnesses. Every vertex
is common at a=28, and at a=29 with U≤132. In the other cases
there is still a common vertex. Indeed U≤140 on the initial slice,
so some union degree is eight or nine. An eight designates all
eight neighbours, and a nine at least four by the
[nine-link test](../../../order67_lower/NineLoss.py) used in
[Partners](../../active_contacts/Partners.md). A designation means
that every witness containing the source contains the target.
No witness can omit both, so all designated targets are common.
Some common vertex has union degree at least nine. Otherwise all
neighbours of every common vertex would again be common and light.
Connectivity of a minimal witness would force it to be eight-regular,
contradicting the individual floors. This proves the two stopping
rules used in [Stop](Stop.md), independently of which greedy run
was recorded.

The ordered bound and overlap identities transfer to other supports.
In particular under the same H=39 comparison and critical inputs,
the 27-set contradiction still applies, and the order-28 proof
requires only the 39-position exterior. Hence all 28 lows must be
active there and M≥125. This is a transfer implication for the
coordinator. No H=39 records were edited or reprojected here.

## Accounting

[After.csv.gz](After.csv.gz) keeps the original schema and decimal
bit X of Xmask. Xmin and Xmax are the first and last set bits, near
is bits 67 through 80 shifted down by 67. [Groups.csv](Groups.csv)
counts records and bits for each grouping, with the bitwise union
and its extrema. [Removed.csv.gz](Removed.csv.gz) contains the
six-key records, removed masks and the following certificate IDs.

| ID | Records exhausted | Bits removed |
|---|---:|---:|
| ORDERED | 6 | 44 |
| NO27 | 25 | 86 |
| FLOOR28 | 601 | 7,121 |
| FLOOR29 | 216 | 2,882 |
| OVERLAP28 | 491 | 5,496 |
| COVER38 | 940 | 9,343 |

COVER38 denotes the joint fixed-X test, including 644 partial masks.
[Check.py](Check.py) verifies the historical [Wide](../../integration/round5/Wide.md)
cache and source prefix, replays its unmodified search on the
remaining keys and checks inclusion of every incoming bit. It then
adds [Hall38](Hall38.md), the exterior inequalities and the stopping
prices **before** projecting out B, m and the four pure degree counts.
The same-m dominance remains valid since the new checks use only
those counts, the row, c,u,X and B. For fixed choices the rich floor
only rises. All subsequent costs are nondecreasing in rich, so the
smallest feasible value over permitted B still suffices. Intersect
the resulting masks with the pinned input, never filling gaps.
Two recursions check every weighted floor and [Stop.py](Stop.py)
rebuilds all 65,306 stopping keys with Python integers. [Audit.py](Audit.py)
independently expands the labelled and surviving masks, checking
disjointness, exact coverage and every group. There are no timeouts
in these tests. The remaining bits are unresolved.
