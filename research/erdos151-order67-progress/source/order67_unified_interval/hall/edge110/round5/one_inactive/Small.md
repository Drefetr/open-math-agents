# The small-bare argument with an arbitrary exterior

Let A be a 25-set of internal marked minimum degree eight in the completed order-67 graph of diameter two. Assume K₄-freeness, safe cap thirteen and exactly 110 marked edges in A. Assume the inherited marked graph on Y outside A admits a good two-edge-colouring. All labels below are ambient. **Then A contains at least three bare edges.** The result is conditional on the finite checks in [round four](../../round4/pure/README.md) and their cited dependencies. It uses no lower bound on the bare degree of an exterior vertex.

The good colouring is available in the reduced critical-union setting. A noncolourable exterior would contain an edge-minimal noncolourable graph disjoint from the critical union, contradicting its definition. This works with any number of inactive lows. There is no marked-degree cap on Y beyond the ambient bound thirteen. No exterior vertex has to be pure.

## Sets and the two sorts of neighbourhood rows

Retain every bare edge in Y and the marked edges of one colour, obtaining a triangle-free comparison graph. Each independent set is safe in the host. Put k(y) equal to the number of *all* neighbours in A and call k ≤ 2 cheap. A comparison degree is at most 13−k. All the [weighted recursion](../../../../active_contacts/round3/Weighted.md) floors and population tests apply with this comparison. Use the [strengthened eight floor](../../../edge111/Saturation/README.md) at B = 2. The three rows of floors for safe sets of sizes 5 through 8 are (7,12,15,18), (6,11,15,18), (6,11,14,18) in increasing B. The restoration lemmas apply because the total internal excess 20+2B is at most 24. For the local neighbour tests, apply the opening paragraph of [Local](../../../../critical_transfer/round3/Local.md) on A with this same exterior colouring. Indeed every internal neighbourhood is safe and each of its members has at most five exterior contacts. This is precisely what the [coverage floors](../../../../inactive_recurrence/Coverage.md) use. A vertex of degree d in A has at most 13−d exterior contacts, so at degrees 8 through 13 one obtains the bounds 14,13,12,10,4,−6 on the sum of neighbouring internal degree excesses above eight. In particular the internal maximum degree is at most twelve.

The printed neighbour rows of Weighted.cpp are deliberately taken **before** the top-level partner and cut tests. For an exterior root x with k(x)=1 they also contain the histogram, restricted to weights at most three, of its **ambient** exterior neighbourhood L. Indeed L is safe by K₄-freeness and the fact that an edge in a neighbourhood belongs to a triangle. Every subset of L passes the weight tests, and the comparison graph restricted to the remaining vertices after deleting x and L avoids x even in the ambient graph. Thus each independent set in that restriction extends safely by x. This proves the necessity of the recursive non-neighbour test on the ambient row, with no claim that this row has comparison partners. Any weight-four class is added separately, allowing every possible neighbour count there.

Write q = |L| and w for its total weight. Let r be the sole active neighbour of x. Each active missed by L, except possibly r, must see r by diameter two. Those positions are a subset of the safe neighbourhood of r. They miss L, so joining them to L gives
`q+25−w−1 ≤ 13`, or `w ≥ 11+q`. This inequality allows r itself to be hit.

## Moving a private contact

For safe labels T in Y let F be the actives missed by T. A private active position sees exactly one label. If a private position sees its label by a marked edge, we can adjoin it to F for purposes of the safe-cap argument. Even two such positions with **different** labels can be adjoined. Every safe subset of this enlarged base joins T safely. A triangle across the cut would require a position seeing two labels or a label seeing two positions, neither of which occurs. This remains true if we drop other labels and restore their private positions. In all such tests the restored positions miss the retained labels. In particular the same degree test at a base vertex holds by retaining its neighbours in the base and in restored pairs and dropping the contributing labels. These arguments use only safety of T.

## B = 2

Every independent cheap seven in the comparison costs exactly 14 by [RestoreSeven](../../../../active_contacts/round3/RestoreSeven.md). The missed set has size 11 or 12. The bound 12 applies also after the moves just described, since those actives still have at most two internal bare edges and safe cap six.

* At size 12 no private marked move is possible. The five intact private pairs have bare spokes, hence are independent within each pair.
* At size 11 every position reached is private. If any spoke is marked, move its active endpoint to the base. Every other label has only bare spokes by the two-move argument. This leaves six intact private pairs against a base of size 12.
* At size 11 without a marked spoke all seven pairs qualify directly.

With b bare edges in the resulting base, drop at most 2−b pairs to remove all other bare edges on the base and retained pairs. At size 12 this leaves at least 3+b pairs and at size 11 at least 5+b. These are exactly the targets ruled out by [Seven](../../round4/pure/Seven.md), including its two-bare eleven-vertex enumeration. The final omitted-pair argument at size 11 has all contacts bare and still applies. Thus the cheap class has size at most 22 by R(3,7) ≤ 23. All B = 2 profiles through K = 101 have at least 23 cheap vertices.

## B = 1

A cheap independent six costing below twelve must hit exactly eleven positions by [TwoBare](../../../../active_contacts/round3/TwoBare.md). The fourteen missed actives already attain the cap-seven order bound, which also applies after a private move. No private marked move is possible, so all eleven contacts are bare. The five pairs therefore fail [Six](../../round4/pure/Six.md), also when a bare edge forces removal of one private member. Every cheap independent six consists of twos.

For a safe eight of cost 18, [RestoreOne](../../../../inactive_recurrence/closure43/RestoreOne.md) gives eighteen distinct bare contacts, or sixteen private bare contacts and one doubly reached position. In the latter case simply omit that shared position irrespective of its labels. The 15+b private-position contradiction in the [round-four proof](../../round4/pure/README.md) applies unchanged. Thus for t ≥ 10 independent vertices of weights at most three, equality at 3t−6 is impossible. Every pair of labels would lie in a tight eight, forcing every contact bare and all active ends distinct. Two of the at least four triples can be restored without an internal bare edge, giving t+4 safe vertices.

Use the strict weighted test of round four. Four remaining populations have at least 21 cheap vertices including a one. Its comparison neighbourhood contains at most six cheap vertices. At least fourteen cheap non-neighbours yield an independent five, contradicting the six result. For the other two populations the ambient row argument gives the same contradiction w < 11+q as in round four.

## B = 0

The [21-cheap argument](../../../../active_contacts/round3/Upper.md) already works in the comparison graph. In particular each of those 21 vertices extends to a cheap independent six, so [SixRestore](../../../../active_contacts/round3/SixRestore.md) forces two bare contacts on each. Two sharers therefore really are nonadjacent. In the smaller populations the ambient row test above leaves just the two q = 9, w = 21 possibilities of [Zero](../../round4/pure/Zero.md). The argument there applies to the safe labels L. Dropping any one triple produces a tight eight, forcing all 21 contacts bare and distinct since there are at least three triples. In particular r is now missed, as a contact yr for y in L would lie in the triangle xyr. The same four missed positions and three independent groups therefore fail the simultaneous restoration test.

The two additional populations at cost 104 have counts (0,0,22,20,0) and (0,6,10,26,0) in order of weight 0 through 4. The first fails the 21-cheap test. In the second the sole printed row for x has counts (0,3,2,0), giving q = 5 and w = 7, below 16.

## Transfer and verification

For the reduced record key (H,a,E,D,e,j) intersect each refinement at a = 25, e = 20 and B ≤ 2 with mask zero, independently of E, D, j, X, the exterior types and the identity of any deficient active. Keep all other refinements for separate tests. In particular no equality of the induced graph with a critical union or a single witness is used.

Let u sum the ambient degree deficits on A. The cut is K = 325−u−(220+2B) = 105−2B−u. The weighted search clips each weight at four. At the maximum budget for each B all passing populations have at most one weight in that last class, and all populations below the maximum have none. Thus K is exactly the clipped cost. [Small.csv](Small.csv) records the populations and exclusion reasons by (B,u,K,k0,k1,k2,k3,k4), with ki counting weight i. In increasing B the counts at u = 0 are 11,21,6 and at u = 1 they are 2,9,3. There are no others. All 52 are eliminated.

From `order67_unified_interval` with Python 3.10+ and GNU C++17 run

```sh
python3 -B hall/edge110/round5/one_inactive/Small.py
```

The checker pins the principal computational inputs at revision `96ac27ea986b23e75eeb0a1afb66978af37bc26c`, reruns the weighted and strict tests, checks the ambient rows and the simultaneous B = 0 restoration, and compares every byte of Small.csv. Add `--emit` to regenerate the table. The pair and saturation enumerations and the cited historical graph results are imported. Adding `--pairs 6` repeats the pair searches of [round four](../../round4/pure/Replay.py) using six workers. For the order-eight computation see [Saturation](../../../edge111/Saturation/README.md). These computer-assisted deductions have no new Lean formalisation.
