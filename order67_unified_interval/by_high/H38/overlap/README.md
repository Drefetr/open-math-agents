# Reduced H = 38 forces a spanning witness at every start

Every minimal noncolourable marked witness in this slice spans all
29 lows. Its size M is at least 128. In particular every single
active deletion is terminal and j=1 throughout. These conclusions
concern the completed, reduced graph. The existence question
remains open. This is a computer-assisted reduction outside Lean.

## Replay

From the repository root, with Python 3.11 or later, GNU C++17,
an LF checkout and assertions enabled, run

    python3 -B order67_unified_interval/by_high/H38/overlap/Replay.py

This verifies the [28-active exclusion](../active28/README.md),
the imported 125-edge and order-29 price steps, the stronger
prescription bound, the new 126-edge exclusion and the additional
projection. Optionally supply an absolute directory with seeds and
catalogue as a final argument. The same two hashes are enforced.
Builds use temporary directories. For only the final two price layers
and bit audit, run

    python3 -B order67_unified_interval/by_high/H38/overlap/Span29.py

Append --emit to regenerate CSVs. No numerical solver is used in
verification. The earlier [input ledger](../README.md) and imports
remain in force, including the minimum-order, prescribed colouring
and local seed theorems from the Round 17 checkout. To replay the
previous H38 reduction from its pinned Round 17 input first, run
python3 -B order67_unified_interval/by_high/H38/Check.py.

## Witness floors

Base da214219b3d51037423cfbcb79b4fd7321ff385c includes
3a7ec8314653d19416fa0a346e5db3e3e39d2e8f from H39 and
c53a340ca6216b5cb7eb74434019b77f83303cca from H36.
The a=29 input is [After.csv.gz](../active28/After.csv.gz),
SHA-256 5d98548f0058139fc4ebdbd9f34e617a77358eb7e204bd351d2b6b1eac3ba21f.
Here and below, a is the union support, M the edge count of an
individual edge-minimal witness Q, U=116+E/2 the union edge count
and I=116+e/2 the induced marked edge count on the support.
Use inherited labels even after deletion. We keep reduced H separate
from H₀ and use X only for pure excess.

* At order 28, Q leaves 39 vertices including one low, even though
  that low is active elsewhere. Its inherited marked exterior is
  colourable by the minimum degree eight of any minimal obstruction,
  since highs have at most seven marked neighbours. The argument
  excluding M=125 at [H39](../../H39/Step125.md) therefore applies.
  The [new step](Step126.md) excludes M=126 by a shared remainder
  for several failed prescriptions and an additional incidence
  payment for the necessary reverse link. It uses the optional
  [63-edge boundary](../../H39/Boundary63.md). All five degree
  maxima are negative against an aggregate lower bound of 32,934.
  Thus M≥127 at order 28. This transfers wherever the same
  individual critical, exterior and lower-floor hypotheses hold.
* At order 29, use the [closed-star proof](../../H36/Star.md#order-29-needs-at-least-128-edges)
  for M≤127. Its 38-vertex exterior is entirely high here and
  therefore colourable. The private-group bounds depend on that
  colouring, exterior size, degree cap, no safe fourteen and
  K₄-freeness. The common-neighbour refinement at degree twelve
  uses at most one exterior contact at the root. The same cap
  computation gives 19,19,18,18,10,2 at degrees eight through
  thirteen. All other tests are internal to Q, including the
  prescription and [path tests](../../H36/Small.md). The minimum
  path gap is 1,740. The replay checks maxima −5,−4,−3,−13,−1
  at degrees eight through twelve against aggregate lower bound
  1,789,975,995. Consequently M≥128. We import no conclusion
  about the H36 or H39 projected hosts.

The earlier H38 work already rules out order 27. If a 28-witness
omits x, some other witness contains x and supplies at least eight
distinct union edges incident with it. Thus U≥127+8=135.
At equality x has union degree eight and all remaining union
edges are exactly those of Q. This applies to any omission. In
particular a witness surviving the first deletion of a length-two
run would have to omit that active.

## Excluding the overlap before using common deletions

First take every record with U≥135. Then e≥38 and D≤43 on the
pinned input. There are at most five marked crossings. There are no
inactive lows, so the mixed cut is c. By the light cut theorem or
the checked exterior enumeration the only possibilities are no mixed
highs, or one of marked degree five. We can rule these out without
choosing either of the two overlapping witnesses.

Take the [28-active incidence construction](../active28/README.md)
with the following adjustments. Change the four population totals
to (29,0,m,38−m). The positive order remains 29+m. The redundant
inactive types have zero total mass. Each active still has eight
guaranteed marked neighbours in the union and a critical sublink.
Thus the original local floor, path, link, restoration and conflict
arguments apply, with hR credits for the bare-spoke issue. The
[Hall price](../Hall38.md) gives

    2008 B_A ≤ 58340 − 1220e − 812u − 10c.

Already e≥24 implies B_A≤14, so the old allowance B=14+8m
is valid for the bare edge count inside C at both stages.
Only this coarser allowance is used.

In [Omit.json.gz](Omit.json.gz) the two vectors by m have **zero**
prices on phi, joint and every individual closed-deletion row sh.
Width 1500 is an unused placeholder. The checker enforces those
zeros. The adjusted right sides are at most −5,420,413,157 and
−101,502,505,646 respectively. Thus U≤134. Now **every** Q spans,
since any order-28 witness would require U≥135. In particular the
125-edge five-cycle endpoint at 28 actives and the possibility of
an order-28 witness within a larger union have both been removed.

## Repricing after every witness spans

The second stage uses the same four population totals and zero
phi price. There are no inactive lows. The only nonactive
positive anchors are mixed highs. The joint and sh rows are now
valid since any active deletion suffices and a remaining witness
that survives a pure closed deletion has a vertex of marked
degree at least nine. The reimbursement for p=m+1 in the earlier
table may overpay since at least one anchor is active then.
Keeping it is safe. The width bound becomes

    W ≤ 1206−D−u+8m−T+2X,    W ≡ e+c+T (mod 4).

The active part is 522−D−u and the mixed part at most 26m−T.
Again the checker also uses the ordinary degree-sum parity.
For each bit enumerate 0≤m≤38−⌈X/4⌉, 0≤c≤D−e and
T=c+2z with z internal mixed marked edges. Check both the direct
enumeration of z and the [general placement test](../../../inactive_recurrence/round5/Placement.py).
Here X≥83 gives m≤17, and all m mixed vertices have marked
degree at most seven. The [Peeling](../../../inactive_recurrence/round5/Peeling.md)
tests are within their range. We use the joint cut c≥10m−T.
Only m≤8 reaches a price. Test [Common.json.gz](Common.json.gz)
at every applicable width cap on the same placement. The bit
survives if some placement passes every applicable price.

All vectors are verified twice with integers, by the sparse columns
and by the separate scalar audit of all link sizes and private
counts. The sign and 20,000 mass bound are as in active28. Each row of
[Prices.csv](Prices.csv) gives the phase, mixed count, width cap,
number of columns, minimum column value capped at zero, number
of newly eliminated placements and maximum adjusted right side
on those placements. A placement counts once per (m,Wcap,e+c,D,X,T,u),
where the cap for this deduplication is the exact rounded upper
bound of the placement. The price can cover multiple such bounds.

## Exact residual

| Stage | (H,a,E,D) | (H,a,E) | Records | Record/X |
|---|---:|---:|---:|---:|
| Round 17 | 508 | 30 | 2,993 | 31,072 |
| Previous H38 | 216 | 15 | 714 | 6,100 |
| After excluding 28 actives | 152 | 10 | 574 | 5,319 |
| After this step | 30 | 4 | 55 | 619 |

The [residual](After.csv.gz) has a=29 and j=1. Its ten
[groups](Groups.csv) are exactly all integer pairs 128≤U≤I≤131.
Thus in every remaining case 128≤M≤U≤I≤131. There are at most two
mixed highs. At the smallest key (38,29,24,24,24,1), X is every
integer from 91 through 113. There c=u=0, all highs are pure, and
Q equals the entire induced marked graph, with 128 edges. This
remains open. The residual is a set of necessary conditions.
Surviving a linear test does not construct a graph.

[Removed.csv.gz](Removed.csv.gz) keys each decimal removed mask by
(H,a,E,D,e,j) and certificate. The IDs are as follows.

| ID | Keys touched | Bits removed | Reason |
|---|---:|---:|---|
| OMIT | 18 | 70 | U≥135 impossible even without deletion prices |
| LAST126 | 29 | 168 | U=133 and j=2 contradict M≥126 at order 28 |
| LAST127 | 16 | 76 | U=134 and j=2 contradict M≥127 at order 28 |
| SPAN128 | 135 | 1,666 | U=127 contradicts the spanning floor |
| COMMON | 376 | 2,720 | No common placement passes all applicable prices |

Masks keep the original bit indexing. Xmin and Xmax are the actual
extrema, and near consists of bits 67 through 80 shifted down by 67.
The ledger checks disjointness and exact coverage, including the
preceding 28-active ledger against the 6,100-bit checkpoint.
No interrupted search is counted as a removal.

The 25 common-deletion prices exclude 9,855 of 10,327 distinct
projected placements. [Placements.csv.gz](Placements.csv.gz)
separates e and c again, giving 479 rows (268, 141 and 70 at
m=0,1,2). Join on e,D,X. Here m is the mixed count, T the sum
of mixed marked degrees, c the marked cut and Wcap the rounded
upper bound on W. Several records can use the same row. No gaps
in the masks are filled.
