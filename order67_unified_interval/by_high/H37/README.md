# Reduced H = 37 is excluded

**Theorem.** Under the [middle audit](../../integration/MiddleAudit.md)
and the imported projection and graph lemmas below, a completed reduced
noncolourable order-67 host cannot have 37 highs. Together with the
[repaired H36 result](../H36/README.md), this gives **$H\ge38$**.
The conclusion concerns the reduced high count. Signing and completion
can increase it, so this gives no corresponding lower bound of 38
on the original count $H_0$. The proof is computer-assisted outside Lean.

## Closing all 23 records

The starting branch revision is `8e88589913fe88fc87013ce4a719b8d18fe096fb`.
[Transfer.csv](Transfer.csv) preserves the exact 23-record checkpoint of
`52f0f2a` including all eight masks with holes. Each row below removes
the indicated records and record/X pairs from the preceding remainder.

| Exclusion | Records removed | Pairs removed | Pairs left |
|---|---:|---:|---:|
| [Order 30 requires 132 edges](Floor30.md) | 14 | 112 | 50 |
| [One mixed high](Mixed.md) | 1 | 2 | 48 |
| [Unmixed, D greater than 24](Pure.md) | 7 | 37 | 11 |
| [Saturated, D = e = E = 24](Pure.md#the-saturated-case-at-132-edges) | 1 | 11 | 0 |

Every individual minimal witness spans the 30 lows by the transfer
argument below. The new individual floor excludes $U=131$ because
$M\le U$. The mixed case has a single marked five outside the lows.
For it and both pure cases we strengthen the [closed-neighbourhood
comparison](Add.md) by counting degrees within each class after
further deletions. Where $D=e=24$ the whole marked graph is one
critical witness. For a zero at a pure vertex of degree twelve,
the double groups impose a minimum internal degree when $z+k\ge10$.
Equality forces two marked positions to dominate the zero's link.
Counting how often the same pair can occur suffices.
The two-charge correction in [Contact](Contact.md) is retained.

The [integer verifier](Closure.py) checks all 720 class comparison
vectors, two mixed prices and 27 unmixed prices. It aligns the 48
unmixed pairs with 38 distinct $(e,D,X)$ points. Both possible union
sizes at a shared point use the same contradiction. [Residual.csv](Residual.csv)
and [Groups.csv](Groups.csv) now have only their headers. The public
replay below also checks the new individual floor on the hashed seed file.

## Incoming spanning result

At the Transfer stage every minimal noncolourable marked witness
spans all 30 lows. In particular every single active deletion gives a
good colouring with inherited labels. Before the new floor the
projection is as follows.

| a | inactive lows | edge bounds | j | records | record/X pairs |
|---:|---:|---|---:|---:|---:|
| 30 | 0 | 131 ≤ M ≤ U ≤ I ≤ 133 | 1 | 23 | 162 |

Every integer pair U ≤ I in the indicated ranges occurs in the projection. The six groups can be read from [Transfer.csv](Transfer.csv). M is the size of **one** edge-minimal witness Q, U the size of the union R of all their edges, I the induced marked size on its support A. These outer bounds do not show any particular value of M is realised. At order 30 and M ≤ 132 a further [link argument](Thirteen30.md) rules out degree thirteen in Q.

| Stage | (H,a,E,D) | (H,a,E) | records | pairs |
|---|---:|---:|---:|---:|
| Round 17 | 527 | 41 | 2,768 | 20,804 |
| Transfer | 15 | 3 | 23 | 162 |
| After all tests | 0 | 0 | 0 | 0 |

The first transfer key (H,a,E,D,e,j) is (37,30,22,22,22,1). Here X belongs to {91} ∪ [93,108] over the integers. In particular X=92 is absent. All 30 lows are saturated, the marked cut is empty, all 37 highs are pure and the 131-edge Q is the entire marked graph. Indeed D=e forces c=u=0, and any mixed highs alone would have a positive marked subgraph with minimum degree five. The mixed cut bound in [Placement](../../inactive_recurrence/round5/Placement.py) excludes them at c=0. The order-30 floor now excludes this key. Across the projection eight masks have holes.

### Exterior at Transfer

The checker intersects the allowed placements of the price tables with the transfer masks. With no inactive lows, all **19 records with D−e<5** (143 pairs) require every high to be pure. In the **other four records** (19 pairs) there must be exactly one mixed high. Its marked degree equals c and its marked neighbours are all active. A second mixed high would require at least eight edges to A since their two degrees sum to at least ten and they can share just one edge. Three or more would need at least nine edges by the mixed cut. Here D−e≤6.

| E | D | e | surviving X | necessary c |
|---:|---:|---:|---|---|
| 22 | 27 | 22 | 95–104 | 5 |
| 22 | 28 | 22 | 98–102 | 5, also possibly 6 at X=99 |
| 22 | 29 | 24 | 99,101 | 5 |
| 24 | 29 | 24 | 99,101 | 5 |

The additional c=6 option is only a price-table possibility. Join checks the existence of an allowed placement per bit, without asserting that every choice in the table passes every further test. For c=5 the mixed link is a five-cycle, by nonbipartiteness and triangle-freeness on five vertices.

## Provenance and replay

The isolated checkout of research/order67-ten-high at Drefetr/open-math-agents began at 5e293561975f2316af44f4aab2c2822dc96a08ac. That tip predates Round 17. A separate worktree at 1a9cb153674c52b2dcffd1f548fa3be8e15a7915 was recovered from Order67-40High.bundle. The historical commands run in critical_transfer/round17 were

    python3 Impact.py
    python3 Frontier.py
    python3 Mix.py

[Round17.csv.gz](Round17.csv.gz) is the unchanged After.csv.gz with SHA-256 306697cf17ff448cacfc17aded7ed00839643169dd35890c640f5e6d0bcdb0d6. [Populations27.csv](Populations27.csv) is the population input from that revision. The replay independently recovers the entire H=37 input from [the earlier projection](../../integration/round5/update/Reduced.csv.gz) using the minimum order, the order-27 edge bound and the historical last-step condition. All six fields and all bits must agree. The first publication checkout was fast-forwarded to 3c85b078c0dc89c619d86f4d8eed6b85cbcf1ddf. Its additions concern H=39 only. We did not apply any H=39-specific cuts.

**Audit correction after the first upload.** The publication branch also received the H=35 and H=40 work at 11d91a4 and a7791e8, and the H=38 work at 180f9a3. Their endpoint conclusions and record masks are separate. The [H=35 audit](../H35/Proof.md) identifies a bare-spoke case in the earlier restoration estimate. This revision supersedes a53d6d3. It pays h min(2,R) instead of h[R>0] in the positive-start row and rechecks every certificate with that change. [Contact.md](Contact.md) proves the revised two-charge limit for an oriented marked edge. The archived prices are just proposals. In particular a column deficit under the revised model is charged in full before any deletion, including on all retained older vectors. The stars and split files contain additional proposals and the endpoint vector was recomputed. The two individual witness enumerations use none of this row.

The revised publication checkout includes c53a340ca6216b5cb7eb74434019b77f83303cca. We use two individual-witness results from that H=36 directory, with the transfer justified below. Neither the H=36 incidence calculation nor its endpoint verdict is an input.

Run from the repository root on Linux with Bash, Python 3.11+, GNU C++17 and sha256sum, with assertions enabled.

    bash order67_unified_interval/by_high/H37/replay.sh

The script regenerates the two historical link catalogues once in temporary storage, verifies both hashes, checks the order-28 and order-29 proofs, runs the transferred order-29 and order-30 tests, rebuilds the incidence columns and checks every saved output. Optionally set LINKS to an absolute directory containing seeds and catalogue. For regeneration pass --emit. No solver or external Python package enters the replay. A second optional check, run from this directory with NumPy and SciPy installed, is `python3 -B Crosscheck.py`. For the historical prices it uses the same column generators and projection, with independent sparse matrix products, a verified absolute bound on every 64-bit partial sum, and unbounded integers for the resulting linear forms. It compares all four CSV files byte for byte. The underlying graph lemmas and earlier historical computations are imports. In particular this command does not reprove the Round 11 prescription lemma or Rounds 13–17. References to those rounds in the supporting notes use the comparison revision above, even on a publication branch lacking the historical directories.

## Hypotheses and coordinates

Use the [middle audit](../../integration/MiddleAudit.md), [proof](../../integration/Proof.md) and [joint proof](../../integration/JointProof.md). G is the reduced completed K₄-free host on 67 vertices, with no safe fourteen, maximum degree 13, diameter at most two, no nonempty partial signing and no good red/blue edge colouring of its marked graph. Good means avoiding monochromatic triangles. Bare edges lie in no triangle. Safe sets contain neither triangles nor bare edges. Keep marks fixed under restriction. There are 37 vertices with bare degree b ≥ 6 and 30 lows. This is the reduced H, with no claim about the original H₀.

Write h for marked degree, w=2b+h and W=Σw. Pure vertices have h=0. X=Σ(b−9)₊ is pure excess. Active vertices support R. Put a=|A|, E=2U−8a, e=2I−8a, D=Σ_A(5−b), c the marked cut of A and u=D−e−c the total active degree shortfall from thirteen. There are r=30−a inactive lows and m mixed highs, of marked degree sums S and T respectively. Every witness is connected after dropping isolates, since a noncolourable component alone would suffice. Its minimum degree is eight by the critical link restoration theorem, so it uses only lows. Any minimal witness in an inherited restriction was already a minimal witness of the original marked graph.

## One remainder for successive deletions

If Q omits the set Z of s actives, let k be the original degree in R and f the number of R edges internal to Z. With J the count of union edges on A minus Z missing from Q,

    U = M + 8s + Σ_Z(k−8) − f + J.

Take t of the omissions that were deleted while live, in chronological order. Each had at least eight union neighbours still present at its deletion, since some witness containing it was then alive. Thus each back edge among these t vertices consumes one unit of excess at its later end. This remains valid if the first p ≤ t deletions were instead an independent active set, even without liveness. They have no back edges. For s ≤ 3 the exact minimum charge from these conditions is

    U ≥ M + 8s − binom(s,2) + binom(t,2).

Indeed only pairs outside the first t by at least one endpoint can save a unit. Equality in the relaxed minimisation allows every such pair. [Path.py](Path.py) enumerates every internal graph, and [Replay.py](Replay.py) checks the formula also for every independent prefix. For a run of j deletions take the **one** witness immediately before the last deletion and t=j−1. This avoids summing overlapping cuts. The same argument with an independent prefix shows why the closed-neighbourhood bound in [Stars.md](Stars.md) may use the first impossible t as a hitting threshold g. A noncolourable remainder after those deletions would supply a contradicting Q.

The two j=4 keys are (37,30,52,52,52,4) at X=82–86 and (37,30,52,53,52,4) at X=84,85. Their last live remainder has order 27. Even without the back-edge term U ≥ 125+24−3=146. At equality M=125, J=0 and all three omitted vertices are eights forming a triangle. Every witness containing one includes all three since it requires all eight spokes at that vertex. No second vertex of the triple can be live after the first deletion. This also proves the incompatibility of the three proposed links with every earlier witness on this same host.

## Individual edge floors and final spanning test

* The Round 13 theorem applies at 33–43 highs with the present order, degree, safety and K₄ hypotheses. It gives order at least 27. Round 15 under these same hypotheses gives M ≥ 125 at order 27. At a=27 all witnesses span. At U=125 test the eight populations at 125. At U=126 allow both those eight and the 49 at 126, permitting the extra union edge. Mix.py verified the 57 rational assignments separately. Contact leaves the fourteen record/X pairs at a=27 and Scores eliminates all fourteen even without restricting the individual degree counts. This common contradiction covers every allowed population with three inactive lows.
* For a=28 a nonspanning witness would already require 133 union edges, above the incoming ceiling 130. The new [order-28 proof](Support28.md) gives M ≥ 125. The [order-29 proof](Support29.md) gives M ≥ 127. Both use the same prescription on one remainder for all starts that close a light link. They apply to individual witnesses on proper supports as well. The exterior has only two or one lows, so the required inherited good exterior colouring exists by minimum degree eight. The K₄ and no-safe-fourteen hypotheses apply to the full host. The elementary order-30 floor M ≥ 130 uses [PathRank](../../simultaneous_selection/round5/PathRank.md) at n=30 and excess ≤18, with even excess and degree ceiling thirteen.
* Before the final width and transfer tests, at a=29 even a single omission requires at least 125+8=133, above 128. At a=30 one omission requires at least 127+8=135, two require 125+16−1=140, and three require 125+24−3=146. The ceiling at this intermediate stage is 134. Thus **all** individual witnesses span in these cases, independently of the recorded greedy choice.

### Closing support 29 and the 130-edge boundary

The **Tight** stage uses additional integer prices on the same split inequalities. In particular after Split at a=29 and U=128 there is just (37,29,24,29,24,1), X=99. The unique remaining placement fails the exact width test in [Stars.md](Stars.md). This also removes its U=127 counterpart at that X. The other order-29 survivors have U=127.

The **Transfer** stage applies the following two individual floors after checking that the only possible witness order is a.

* At order 29, [Star](../H36/Star.md) proves M ≥ 128. Its exterior is still of order 38. Here only one exterior vertex is a low, so there is no noncolourable marked witness there by minimum degree eight and the maximum host degree. The exterior coverage and safe-neighbourhood argument retains all 38 positions. Its contact and degree estimates use the same degree cap, K₄ exclusion and no safe fourteen. The subsequent path omissions, critical links, closed-star tests and triangle rank use the individual graph Q. Replay checks the degree caps (19,19,18,18,10,2), order-29 path gap at least 1740 and the negative maxima −5,−4,−3,−13,−1 at degrees eight through twelve against a positive total target 1789975995.
* At order 30, [Small](../H36/Small.md) excludes 2M−240=20. Its path, triangle-rank, label and common-remainder tests use only a single minimal Q with these degree bounds and K₄-freeness. The prescription bound applies to the colourable proper restriction of Q with the original markings. The path gap is at least 160 and there are 9472 order-30 closed-star tests. With the preliminary M ≥ 130 this gives **M ≥ 131**. An order-29 witness omitting one active would now require at least 136 union edges.

Neither argument assumes that the exterior of a proper witness is entirely inactive. Both apply to any individual minimal witness in the reduced H=37 host.

## Mask ledger

[Residual.csv](Residual.csv) retains the original schema. [Removals.csv](Removals.csv) uses the key (H,a,E,D,e,j), with the decimal removed_mask and certificate stage. Bit X is 1 shifted left X places. Xmin, Xmax and near are recomputed from the remaining bits, with near representing bits 67–80 shifted down by 67. The disjoint audit reads the outputs back and recovers all 20,804 input pairs from 20,642 earlier removals and 162 final removals. [Counts.csv](Counts.csv) gives the projection after each stage.

LiveTriangle and Support are the preceding tests. [Contact](Contact.md) retains the full exterior placement (c,m,S,T) through all later stages. Scores adds the current maximum weight greedy bound in the integration proof. The initial maximum is at least 18−floor((D+u)/a). At step i>0 with q active vertices the debt is at most D+5i. The current union has at least the order-q floor F(q) in edges, since a proper witness with its incident charge costs at least as much. Average w ≥ 18−2(5−b)+(k−8) and use q between 27+j−1−i and a−i. Charge each step at weight w at least 2w in width and 51w+56 in the penalty score. The terminal scores use the overlap floors. On the upper side take the maximum mixed bonus 76f+52g+26h over allowed counts of fives, sixes and sevens at the given totals. With L=D+u+|S−8r| and P ≤ 37−m large pure vertices, the score is at most

    522·67 − 29L + bonus + 44X + min(8X,4X+4P,12P).

This follows from the joint score formula since B, the number of pure degrees at least eleven here, satisfies B ≤ P and P+B ≤ X. Use W ≤ 1206−L+8m−T+2X separately.

[Stars, Individual, Endpoint, Split, Tight and Omit](Stars.md) and [T11](T11.md) use integer certificates. Each mask is checked both by interval arithmetic and direct bit substitution. [Join](Join.md) runs two versions of the fixed-X historical test on exactly the permitted placements. No timeout, floating-point decision or failed search deletes a bit. Omit adds the actual triangle-closure count to the repair test, local supply at every positive type and a common omission inequality after deleting each pure neighbourhood. This lowers the induced ceiling from 134 to 133 before Transfer. The four final stages then remove every bit.

**Formal status.** All new work here and the imported order-27 bounds are computer-assisted outside Lean. Earlier Lean files in the integration tree establish selected arithmetic and cut interfaces. No Lean check of the new witness enumerations, incidence prices or this conclusion is claimed.
