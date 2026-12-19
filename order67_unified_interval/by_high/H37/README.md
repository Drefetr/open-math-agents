# Reduced H = 37 at order 67

**Narrowed, still open. Every minimal noncolourable marked witness spans the active support.** In particular every single active deletion gives a good colouring with inherited labels. The only projected possibilities are

| a | inactive lows | edge bounds | j | records | record/X pairs |
|---:|---:|---|---:|---:|---:|
| 29 | 1 | 127 ≤ M ≤ U ≤ I ≤ 128 | 1 | 6 | 19 |
| 30 | 0 | 130 ≤ M ≤ U ≤ I ≤ 134 | 1 | 70 | 638 |

Every integer pair U ≤ I in the indicated ranges occurs in the projection. See [Groups.csv](Groups.csv) for all 18 groups. M is the size of **one** edge-minimal witness Q, U the size of the union R of all their edges, I the induced marked size on its support A. These outer bounds do not show any particular value of M is realised. At order 30 and M ≤ 132 a further [link argument](Thirteen30.md) rules out degree thirteen in Q.

| Stage | (H,a,E,D) | (H,a,E) | records | pairs |
|---|---:|---:|---:|---:|
| Round 17 | 527 | 41 | 2,768 | 20,804 |
| After all tests | 40 | 7 | 76 | 657 |

The lexicographically first residual key is (37,29,22,27,22,1), with X=98 through 103. It requires a spanning 127-edge Q equal to R and to the induced marked graph on A. There is one inactive low. The cut c is at most five, hence exactly five by the positive exterior and the cut bound. The sole positive exterior vertex is this low and has a five-cycle link. The active degree slack is zero. Compatibility of all prescribed links, restorations and pure neighbourhoods on one labelled graph remains undecided. The smallest X anywhere is 87. Thirteen masks have holes.

## Provenance and replay

The isolated checkout of research/order67-ten-high at Drefetr/open-math-agents began at 5e293561975f2316af44f4aab2c2822dc96a08ac. That tip predates Round 17. A separate worktree at 1a9cb153674c52b2dcffd1f548fa3be8e15a7915 was recovered from Order67-40High.bundle. The historical commands run in critical_transfer/round17 were

    python3 Impact.py
    python3 Frontier.py
    python3 Mix.py

[Round17.csv.gz](Round17.csv.gz) is the unchanged After.csv.gz with SHA-256 306697cf17ff448cacfc17aded7ed00839643169dd35890c640f5e6d0bcdb0d6. [Populations27.csv](Populations27.csv) is the population input from that revision. The replay independently recovers the entire H=37 input from [the earlier projection](../../integration/round5/update/Reduced.csv.gz) using the minimum order, the order-27 edge bound and the historical last-step condition. All six fields and all bits must agree. The publication checkout was fast-forwarded to 3c85b078c0dc89c619d86f4d8eed6b85cbcf1ddf. Its additions concern H=39 only. We did not apply any H=39-specific cuts.

Run from the repository root on Linux with Bash, Python 3.11+, GNU C++17 and sha256sum, with assertions enabled.

    bash order67_unified_interval/by_high/H37/replay.sh

The script regenerates the two historical link catalogues once in temporary storage, verifies both hashes, checks the order-28 and order-29 proofs, rebuilds the incidence columns and checks every saved output. Optionally set LINKS to an absolute directory containing seeds and catalogue. For regeneration pass --emit. No solver or external Python package enters the replay. The underlying graph lemmas and earlier historical computations are imports. In particular this command does not reprove the Round 11 prescription lemma or Rounds 13–17. References to those rounds in the supporting notes use the comparison revision above, even on a publication branch lacking the historical directories.

## Hypotheses and coordinates

Use the [middle audit](../../integration/MiddleAudit.md), [proof](../../integration/Proof.md) and [joint proof](../../integration/JointProof.md). G is the reduced completed K₄-free host on 67 vertices, with no safe fourteen, maximum degree 13, diameter at most two, no nonempty partial signing and no good red/blue edge colouring of its marked graph. Good means avoiding monochromatic triangles. Bare edges lie in no triangle. Safe sets contain neither triangles nor bare edges. Keep marks fixed under restriction. There are 37 vertices with bare degree b ≥ 6 and 30 lows. This is the reduced H, with no claim about the original H₀.

Write h for marked degree, w=2b+h and W=Σw. Pure vertices have h=0. X=Σ(b−9)₊ is pure excess. Active vertices support R. Put a=|A|, E=2U−8a, e=2I−8a, D=Σ_A(5−b), c the marked cut of A and u=D−e−c the total active degree shortfall from thirteen. There are r=30−a inactive lows and m mixed highs, of marked degree sums S and T respectively. Every witness is connected after dropping isolates, since a noncolourable component alone would suffice. Its minimum degree is eight by the critical link restoration theorem, so it uses only lows. Any minimal witness in an inherited restriction was already a minimal witness of the original marked graph.

## One remainder for successive deletions

If Q omits the set Z of s actives, let k be the original degree in R and f the number of R edges internal to Z. With J the count of union edges on A minus Z missing from Q,

    U = M + 8s + Σ_Z(k−8) − f + J.

Take t of the omissions that were deleted while live, in chronological order. Each had at least eight union neighbours still present at its deletion, since some witness containing it was then alive. Thus each back edge among these t vertices consumes one unit of excess at its later end. This remains valid if the first p ≤ t deletions were instead an independent active set, even without liveness. They have no back edges. For s ≤ 3 the exact minimum charge from these conditions is

    U ≥ M + 8s − binom(s,2) + binom(t,2).

Indeed only pairs outside the first t by at least one endpoint can save a unit. Equality in the relaxed minimisation allows every such pair. [Path.py](Path.py) enumerates every internal graph, and [Replay.py](Replay.py) checks the formula also for every independent prefix. For a run of j deletions take the **one** witness immediately before the last deletion and t=j−1. This avoids summing overlapping cuts. The same argument with an independent prefix shows why the closed-neighbourhood bound in [Stars.md](Stars.md) may use the first impossible t as a hitting threshold g. A noncolourable remainder after those deletions would supply a contradicting Q.

For the two j=4 records the remainder has order 27. Even without the back-edge term U ≥ 125+24−3=146. At equality M=125, J=0 and all three omitted vertices are eights forming a triangle. Every witness containing one includes all three since it requires all eight spokes at that vertex. No second vertex of the triple can be live after the first deletion. This also proves the incompatibility of the three proposed links with every earlier witness on this same host.

## Individual edge floors and final spanning test

* The Round 13 theorem applies at 33–43 highs with the present order, degree, safety and K₄ hypotheses. It gives order at least 27. Round 15 under these same hypotheses gives M ≥ 125 at order 27. At a=27 all witnesses span. At U=125 test the eight populations at 125. At U=126 allow both those eight and the 49 at 126, permitting the extra union edge. Mix.py verified the 57 rational assignments separately. Contact leaves four record/X pairs at a=27 and Scores eliminates all four even without restricting the individual degree counts. This common contradiction covers every allowed population with three inactive lows.
* For a=28 a nonspanning witness would already require 133 union edges, above the incoming ceiling 130. The new [order-28 proof](Support28.md) gives M ≥ 125. The [order-29 proof](Support29.md) gives M ≥ 127. Both use the same prescription on one remainder for all starts that close a light link. They apply to individual witnesses on proper supports as well. The exterior has only two or one lows, so the required inherited good exterior colouring exists by minimum degree eight. The K₄ and no-safe-fourteen hypotheses apply to the full host. The elementary order-30 floor M ≥ 130 uses [PathRank](../../simultaneous_selection/round5/PathRank.md) at n=30 and excess ≤18, with even excess and degree ceiling thirteen.
* In the surviving rows at a=29 even a single omission requires at least 125+8=133, above 128. At a=30 one omission requires at least 127+8=135, two require 125+16−1=140, and three require 125+24−3=146. The ceiling is 134. Thus **all** individual witnesses span in every surviving case, independently of the recorded greedy choice.

## Mask ledger

[Residual.csv](Residual.csv) retains the original schema. [Removals.csv](Removals.csv) uses the key (H,a,E,D,e,j), with the decimal removed_mask and certificate stage. Bit X is 1 shifted left X places. Xmin, Xmax and near are recomputed from the remaining bits, with near representing bits 67–80 shifted down by 67. The disjoint audit reads the outputs back and recovers the input exactly. [Counts.csv](Counts.csv) gives the projection after each stage.

LiveTriangle and Support are the preceding tests. [Contact](Contact.md) retains the full exterior placement (c,m,S,T) through all later stages. Scores adds the current maximum weight greedy bound in the integration proof. The initial maximum is at least 18−floor((D+u)/a). At step i>0 with q active vertices the debt is at most D+5i. The current union has at least the order-q floor F(q) in edges, since a proper witness with its incident charge costs at least as much. Average w ≥ 18−2(5−b)+(k−8) and use q between 27+j−1−i and a−i. Charge each step at weight w at least 2w in width and 51w+56 in the penalty score. The terminal scores use the overlap floors. On the upper side take the maximum mixed bonus 76f+52g+26h over allowed counts of fives, sixes and sevens at the given totals. With L=D+u+|S−8r| and P ≤ 37−m large pure vertices, the score is at most

    522·67 − 29L + bonus + 44X + min(8X,4X+4P,12P).

This follows from the joint score formula since B, the number of pure degrees at least eleven here, satisfies B ≤ P and P+B ≤ X. Use W ≤ 1206−L+8m−T+2X separately.

[Stars, Individual, Endpoint and Split](Stars.md) and [T11](T11.md) use integer certificates. Each mask is checked both by interval arithmetic and direct bit substitution. [Join](Join.md) runs two versions of the fixed-X historical test on exactly the permitted placements. No timeout, floating-point decision or failed search deletes a bit. The final result is a necessary projection. A passing bit need not have a common fractional solution, much less a graph.

**Formal status.** All new work here and the imported order-27 bounds are computer-assisted outside Lean. Earlier Lean files in the integration tree establish selected arithmetic and cut interfaces. No Lean check of the new witness enumerations, incidence prices or this conclusion is claimed.
