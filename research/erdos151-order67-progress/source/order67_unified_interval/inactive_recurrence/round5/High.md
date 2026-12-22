# Closing the isolated high-excess groups at reduced H = 34

Use the completed noncolourable host and inherited ambient labels. The four groups in the [frozen table](../../integration/round4/Groups4.csv) at H = 34 with E ≥ 44 are impossible. This removes 16 states and 72 records. E refers to the critical union. All the pricing below uses the **induced** marked excess e ≥ E, without identifying either graph with a minimal witness.

| a | inactive lows | E | states | records | upper 2B | upper X | imported minimum X |
|---:|---:|---|---:|---:|---:|---:|---:|
|32|1|44|1|2|17.393327|73.502455|80|
|33|0|44, 46, 48|15|70|23.261701|75.765530|77|

The two numerical columns are exact rational bounds with denominator one million. B counts internal bare edges in A. The second calculation uses the integer consequences B ≤ 8 and B ≤ 11, respectively. Every upper bound is uniform over the records in its row.

## The exterior

Use [MiddleAudit](../../integration/MiddleAudit.md), the [joint projection](../../integration/JointProof.md) and the [round-four ledger](../../integration/round4/Dependencies.md). In particular the minimum degree is six by completed diameter two, every exterior vertex of positive marked degree has at least five marked neighbours by the link argument, and every inactive low has positive marked degree. At each vertex write b,h for its bare and marked degrees, p,q for the numbers of those neighbours in A. Active vertices have q ≥ 8 and b ≤ 5. All have b+h ≤ 13.

The marked cut c equals D−e−u where u is the sum of active degree shortfalls. At a = 33, c ≤ 6 throughout these records. The nonpure exterior vertices are mixed highs of marked degrees five through seven. By [peeling](../closure43/Peeling.md) and [tightness](../closure43/Tight.md) a nonempty set of n such vertices has marked cut at least 3n+2. Hence at most one occurs, and then h=q is five or six.

At a = 32, c ≤ 5. If the inactive low has h ≤ 7 apply the same bound to it together with every mixed high. This leaves just the inactive low with h=q=5. If it has h ≥ 8 and there are n mixed highs, with w marked edges from them to this low, then c is at least h−2w plus the marked cut of the mixed highs. For n positive this is at least 8−2n+3n+2, impossible. For n zero the cut already costs h. Thus here the sole positive exterior vertex is the inactive low, with bare degree one through five.

All remaining exterior vertices are pure highs. In particular the total number of marked exterior neighbours at an active centre is at most one. The price uses the actual b,h at every vertex, including deficient vertices.

## Simultaneous restorations at one pure root

Let x be pure of degree i in {10,11,12,13}. Its neighbourhood T is independent since every spoke is bare. Among A outside T take the z vertices with zero bare contacts into T and all vertices with just one bare contact. Call the latter singles and group them by their unique bare anchor. Write s for the number of singles anchored outside A and t for those anchored in A. There are Y=i−p and p available groups respectively.

Deleting a collection of anchors allows simultaneous restoration of zeros and singles whose bare anchors have all been deleted, provided the users induce no triangle and no pair is in conflict. A conflict is a bare edge or a pair forming a triangle through **any** position in T. This overcounts obstructions when the witness is deleted. Indeed T itself has no edges and the stated conditions rule out every other bare edge or triangle in the new set. Thus deleting k anchors allows at most 13−i+k such insertions. In a single group the users are independent because their spokes are bare. Each group therefore has at most 14−i members. An independent set of zeros has size at most 13−i. The zero caps are 17,8,3,0 by K₄-freeness and the elementary Ramsey bounds R(4,4) ≤ 18 and R(4,3) ≤ 9, as in [PureClipping](../../active_contacts/PureClipping.md). Also z+s+t ≤ a−p.

Write n = (s−Y)₊ + (t−p)₊. The following bounds on the number C of required conflicts use the **same** groups and zeros.

* At i = 12 at least n groups are doubles. Each pair of zeros requires a conflict. A zero and a double require a conflict across them, or three users replace one anchor. Two doubles require a conflict across them, or four users replace two anchors. In both replacements the users induce a bipartite graph. These are disjoint charges and give C ≥ binom(z+n,2).
* At i = 11 the complement of the conflict graph on zeros is K₄-free. Indeed any conflict-free triple must be an ambient triangle, or it extends T to fourteen. Thus at least binom(z,2)−floor(z²/3) zero pairs conflict by Turán.
* Still at eleven, let n₂,n₃ count the groups of sizes two and three. Each double needs at least (z−3)₊ conflicts with zeros. The zeros missing all conflicts with it must be a clique since two nonadjacent ones and the double could replace one anchor. Each triple needs at least 2(z−3)₊ conflicts with zeros. Every zero must conflict with the triple, and those having the same sole conflict there form a clique by the same two-user replacement. This clique lies in the neighbourhood of that sole conflicting user, hence has size at most two. At most six zeros have just one conflict, giving the stated bound.
* A triple and a double need at least one conflict across them at eleven. Two triples need at least two since deleting one user can erase a single conflict. Otherwise five users inducing a bipartite graph replace two anchors. In total the between-group contribution is at least n₃(n₂+n₃−1). We have n₂+2n₃ ≥ n, n₂+n₃ ≥ ceil(n/2) and n₃ ≥ (s−2Y)₊ + (t−2p)₊. Consequently add (z−3)₊ n for zero-to-group interactions and add the last lower bound for n₃ times (ceil(n/2)−1)₊ for between-group interactions.

At ten and thirteen take C ≥ 0. In the formulas below C stands for the stated lower bound. Put l=2z+s+t. For a vertex v let L(v) count the edges among its q active marked neighbours, so 0 ≤ L(v) ≤ floor(q²/4) by Mantel. Put J equal to the sum of p(v) over active members of T. This counts distinct internal bare edges incident with T because T is independent. None is a conflict between users. Every triangle through a position v in T with two users uses an edge in L(v). We obtain

    t ≤ J,       C ≤ B − J + Σ_{v in T} L(v),
    Σ_{v in T} p(v) ≥ 2(a−p) − l.

The last inequality counts bare hits clipped at two. The same users cannot use hypothetical different zero sets in these tests.

## Marked paths and the cost of the links

Use the doubled contact floor strong(d,b) and outsider contributions min(4,2B'+U) in [MiddleAudit](../../integration/MiddleAudit.md). Here B' counts bare hits into a root neighbourhood and U counts nonisolates of the common neighbourhood. The floor is evaluated at actual d=b+h. Sum only over active starts.

As in [Contacts](../../active_contacts/Contacts.md), a middle vertex can initially supply 2p(b−1)+(2b+h−1)q units. A bare final step gives two units. A bare first step followed by a marked step gives none. Two marked steps give one potential unit, lost if their endpoints are adjacent or have no second common neighbour adjacent to the middle. In particular the two orientations of each edge among the q marked positions in A cost two units. At an active middle the link lemma of Contacts also costs at least 3h+[h odd]−(h−q)(h−1). That lemma uses the critical link inside the active link and the critical non-near-bipartite property. Take **the maximum** of this bound and 2L(v), using only 2L(v) outside A. This charges the actual same L(v) used to pay for conflicts.

For a large pure endpoint x let τ(x) be half the clipping loss from all active starts at this endpoint. For u in A outside T with B' bare and M' marked contacts into T, all B'+M' paths ending at x have a bare last edge. Thus τ(x) sums (B'+M'−2)₊ over these u. All q(v) marked contacts at positions v of T go outside T. Since l sums (2−B')₊, we have

    τ(x) + l ≥ Σ_{v in T} q(v).

Omit clipping at every other endpoint. Subtract the stated lost units, active floors and twice the sum of τ from the raw supply. The result must be nonnegative.

## Integer verifier and transfer

Run from order67_unified_interval with Python 3.10+ and assertions enabled.

```sh
python3 -B inactive_recurrence/round5/High.py
```

[High.py](High.py) pins [Reduced.csv.gz](../../integration/round4/Reduced.csv.gz) at comparison revision `96ac27ea986b23e75eeb0a1afb66978af37bc26c` with SHA-256 `a1cdc8217b37ba43587d5a8f5b38d7ac86cebb12a2832192a4cf15c81bef241e`. It checks all integer prices in [High.json](High.json) and regenerates [High.csv](High.csv) in memory for a byte comparison. The output contains only the 72 deleted records. Join on (H,a,E,D,e,j). Delete a matched record in full. Leave every unmatched record untouched. The near field is copied unchanged from the input, with historical bit X−67 for X through 80. No mask is constructed from the extrema. Only the lower endpoint Xmin is needed as a universal necessary bound for the record.

Here is the column specification in zero-based order. Write A and M in a vertex column for indicators of activity and of an exterior positive marked degree. For each i from ten through thirteen let v[i] count bare neighbours in degree class i, and x indicate that the current vertex belongs to that class. A position belongs to the class exactly when b=i. There are 16,081 vertex columns per price at a=32 and 17,371 at a=33.

* Rows 0–3 count order, active order and the two balances A(h−q)−Mh and p−Ab. Rows 4–7 sum v[i]−xb, rows 8–11 sum A v[i]−xp and rows 12–17 balance the six unordered pairs of degree classes. These are equalities.
* Rows 18–20 bound the sums of A(q−8), M and −M below by 44, 33−a and −1. Row 21 is the nonnegative path remainder just proved.
* Starting at 22, four rows per degree class sum the bare-hit inequality, J−t, the τ inequality and the conflict budget minus C. In the first price the last row is disabled. In the second price replace B by its certified integer upper bound. The auxiliary column at class i charges −2 on row 21 and +1 in the third row of the corresponding four. Its nonnegative multiplicity is the sum of τ over that class.
* The vector v is nonnegative with sum at most b−p. For fixed other data all coefficients are affine in v. Test zero and the four single-coordinate vectors with mass b−p. This includes the actual v by convex combination. In options the complete list of (l,t,C) is reduced only by allowing larger l and smaller t and C simultaneously. This increases or preserves every affected lower-bound row.

Each price has nonpositive coefficients on all lower-bound rows. For every column the dot product dominates one million times its objective, first Ap and then (b−9)₊, and is nonnegative on each auxiliary column. Summation therefore bounds the objective by the dot product with the right sides divided by one million. Numerical linear programming supplied the candidate vectors. The verification uses integers exclusively.

These are conditional computer-assisted graph arguments. No new Lean verification is claimed. The original endpoint H₀ = 33 is not an input to the deletion.
