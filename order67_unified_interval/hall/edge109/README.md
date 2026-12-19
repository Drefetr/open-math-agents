# Reduced H = 42 at 109 edges

Base 2fd34a70901242305b4b705a00f63db243b2f218. Use the historical completed noncolourable branch and [the endpoint deduction](../../path_boundary/Endpoint42.md). Write Q for the induced marked graph on A, J for the graph including all internal bare edges, Y for the 42 exterior highs. Q is a single edge-minimal witness. Degrees in Q and J can differ. These are computer-assisted necessary conditions outside Lean.

* Every recorded two-edge prescription in the small links of Q needs all 24 remaining vertices to fail.
* At most five edges inside A are bare. With five, Y is pure and all actives have ambient degree thirteen. The cut has 97 edges. Five possible exterior contact counts are given below.
* This leaves all nine candidate degree populations unexcluded by the present work. No independence of the critical and exterior choices is asserted.

## Replay

Run here with assertions enabled, Python 3.10+ and the dependencies of the round-three seeds.

    python3 -B Paths.py
    python3 -B Exchange.py | diff -u Cuts.csv -
    python3 -B PureFive.py | diff -u PureFive.csv -
    python3 -B Join.py

Paths.py also accepts a cached seed file and checks its SHA-256. Join.py optionally takes the path to Agent 6's integration/round4/Masks42.csv.gz (bundle tip 5fc83ec). All rows use the eight original keys, checking masks before intersection. The gap is a lower cost minus the budget, in unscaled units in pure cases and units scaled by 30 in mixed cases. A positive gap rejects all bits of the row. No other bit changes.

| Input at E = e = 18 | Rows before | After | Pairs before | After | Distinct D before and after |
|---|---:|---:|---:|---:|---:|
| Published v3 | 2782 | 2066 | 60968 | 44626 | 38 |
| Agent 6 round four | 1451 | 1160 | 34023 | 27052 | 37 |

The second line is a separate intersection. Its surviving counts by B from zero through five are 55, 184, 59, 614, 247, 1. The new cuts do not remove an entire D value.

## All recorded paths require the full vertex set

Use the simultaneous small-link seeds of [Cascade](../../critical_transfer/round3/Cascade.md). At a root v of Q-degree eight or nine fix a recorded path P. In a smallest induced failure of its red prescription after deleting v use the omitted set O, k, R and S of [Joint108](../../path_boundary/Joint108.md). The derivation through the boundary inequality is independent of excess. At excess 18 it gives

    760(22−k)+312 ≤ 1524(18−8k+2R+S)+368(20−S),
    R = e_Q(O)−E_O,   S = e_Q(O,P)−E_P,

where E counts Q-degree excess over eight. The right side increases in both arguments. By Path19, k ≤ 5. We recall the short order bounds from Agent 4's Path20 argument. For k = 5 use (8,12) if O has eight edges, since it contains a triangle, and (7,15) otherwise. For k = 4 use (4,12), since five edges form a diamond which cannot be all light. For k = 3 use (3,3), (2,6), (1,9). Indeed R = 3 makes O an all-light triangle. A light path vertex sees at most one triangle member by the all-light diamond prohibition, and a heavy one sees at most two before paying its excess. At R = 2 there is a triangle or an all-light three-vertex path, which no light path vertex can see in full. All corners fail, so at most one extra vertex is omitted.

Every light neighbour outside P must be omitted by the cut restoration. If there is exactly one, x, every common neighbour of v and x outside P must have Q-degree at least ten because it loses both. Combine these compulsory large positions across all prescriptions at v. They concern the same Q. In each such path test k = 2 with R = 9−deg(v) and S at most three plus the number of contacts from x to P minus the counts of heavy and compulsory large positions on P.

Paths.py removes 5,553 of the 6,591 initial seeds by two or more forced lights and 568 more by this boundary test. The 470 remaining seeds include 6 eights and 67 nines with recorded paths. Every light neighbour lies in every recorded path. An eight with a recorded path has no light neighbour at all.

Finally, if v is a nine, a second omission gives R ≤ −1 unless it is an adjacent light, already ruled out outside P. Even (−1,6) fails. If v is an eight then P consists of heavy vertices, so S ≤ 3 and R ≤ 0 for any possible second omission. This corner fails too. Hence every such induced failure is Q−v. Only the vertex set is forced. Different prescriptions can have different edge-minimal failures.

## Exterior proof

See [Exchange.md](Exchange.md) for the new payment and cost verification. The pure calculation uses [Pure](../edge110/round4/four_bare/Pure.md) parts 1–3 with all bare-degree sums allowed in the enumeration. The resulting pure budget is 659−22(18+2B)−15u. At B = 5, u = 0 it is 43. Let n_i count exterior vertices with i contacts. Subtract (11/4)(i−2) at each exterior vertex. The remaining budget is 29/4. The cost of a zero is at least 15/2, of a one at least 11/4, of a four at least 7/2 and of any i ≥ 5 at least 35/4 by 8i−23. Thus n_0 = 0. The refinement below excludes two fours. Only the following tuples (n_1,n_2,n_3,n_4) remain by order and cut size.

    (0,29,13,0)  (1,27,14,0)  (2,25,15,0)
    (0,30,11,1)  (1,28,12,1)

The four-bare restoration theorem giving at least fifteen highs with three or more contacts is not assumed at B = 5. A natural next test is to restore an independent eight among the cheap highs when there are at least 28, retaining the actual five bare edges and the Q-degree data.

### Four contacts cost at least 37/4

At a pure high with four contacts subtract the four prices from 2 and add the loss and payments, as in Pure. The raw bound 9 follows from fitting the union into 21 and d−p(d) ≥ 7. If any degree is above nine or the integral loss exceeds the union lower bound, this already gives at least 10. Otherwise all multiplicities are at most two, the union has size 21, and the sum of pair intersections is exactly 11+t, where t counts degree-nine contacts.

We may pay at this incidence the best gain from just one of the three partners, divided by T. The single-partner exchanges use only their two independent contacts and so apply at four as well. Do this at all incidences with four contacts, keeping the same nonnegative centre margins. At intersection zero or one some direction is free by the no-double-block argument, giving at least 1/4. At intersection two incident to a nine the nine can take the partner as private since all partner bare degrees are at most one. This also pays at least 1/4. Without either event every pair has intersection at least two and every pair incident to a nine at least three. Their sum is at least 12+6−binom(4−t,2), strictly above 11+t. This proves the claim. Two fours would now cost at least 2 times (37/4−11/2) = 15/2 from the residual 29/4.

### Consequences for the marked witness

PureFive.py checks that a degree-twelve contact at any of the four possible sizes would itself require more than the entire residual 29/4 in addition to the baseline. At four use the raw excess d−p(d)−7. Thus every saturated centre has internal degree at most eleven. In particular its bare degree is at most 11 minus its degree in Q.

In the case (1,28,12,1), subtract 11/4 per three and **9** for the four, leaving one unit. At a degree-eleven centre there are two distinct incidences. At most one is a one. The minimum additional charges according to size one through four are at least 1/2, 5/6, 7/4, 5/2. The two cheapest available sum to more than one. Therefore J and Q have maximum degree at most ten here. This rules out the three degree populations with an eleven in the nine-row list from Agent 4's bundle bee78b1 for this profile alone. The script's degree-eleven test uses the raw four-contact bound when pricing that contact, so it does not charge its extra quarter twice.
