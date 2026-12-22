# A 28-vertex witness has at least 125 edges

Apply this only to an individual edge-minimal noncolourable marked witness Q on 28 nonisolated vertices inside the reduced H=37 host. Suppose M≤124. The argument is computer-assisted outside Lean. Write d for Q-degree and w=d−8. The vertex, cut, codegree and link inputs are those of [Round 13](../../critical_transfer/round13/README.md). Every vertex is a low. The 39 exterior vertices have just two lows, hence inherited marked edges there are colourable.

For a safe Q-neighbourhood use [Exterior](../../critical_transfer/round5/Exterior.md) with 39 in place of 41. The upper bounds on neighbour weight sums at 8 through 13 are respectively 17,17,17,16,8,0. At eleven even the sum of w+max(w−2,0) over neighbours is at most 17. These follow by testing all neighbour multisets against the private-group ceiling of Exterior with 39 exterior vertices. The improvement at twelve uses the same one remaining exterior slot.

A thirteen therefore has only eights as neighbours. Every component of its link is nonbipartite, since alternating signs on a bipartite component's spokes contradict criticality by the [kernel argument](../../integration/MiddleAudit.md). Thus a largest component has at least seven vertices, as every component has at least five. In the closed-star test below, start at an eight in that component. Losing it forces the entire component to disappear, then the centre and all remaining eights. At most 26 link edges exist by codegree at most four. At least 13+7·13−26=78 edges are lost, contradicting the 65-edge lemma. So all degrees are at most twelve.

## Omission tests

At centre x let H be its Q-link and v a position. The [closed-star test](../../critical_transfer/round13/README.md) gives a failed blue prescription on X_v=N_Q(v) outside H and x, with |X_v|≤9 by codegree at least two and the degree cap. For the thirteen argument the start has degree eight. In an induced failure minimal outside X_v every retained unprescribed vertex has a strong link (order at least eight and at least two uncut edges for every bipartition). Indeed if the prescribed colouring existed after deleting v, restore its spokes to positions of H blue and all others red. The blue endpoints form an independent set by K₄-freeness and the only edges among red endpoints lie inside Xᵥ. The centre and H are unprescribed. Deleting v and cascading losses of adjacent eights within H forces x out if the remaining link is not strong. This covers every start at eight. At nine it suffices to test the presence of a light neighbour of v or failure of strength after deleting v alone.

Once x disappears, close Z in H starting at v under adding y with at least w(y) neighbours in Z, because y also loses x. By [Round 11](../../critical_transfer/round11/Proof.md) the lost edges satisfy

    d(x) + Σ_Z (7+w) − e(Z) ≤ 124−65.

The remaining induced graph is colourable without prescription by criticality and contains the failure. The same bound can be tested after one tentative extra omission. A contradiction makes that position compulsory for this start.

## Common remainder for a light centre

For x of degree eight collect C of all starts with Z=H. One may also include one additional start under its own tentative omission if that closes H. In the common graph R=Q−x−H on 19 vertices, each such prescription fails separately. Its edge count is at most 65+B with B=124−65−64+e(H)−Σ_H w. The seeds give B≤2. A negative B rules out nonempty C.

Each R vertex has positive degree there or it could copy the spokes of x by criticality. Delete vertices successively of current degree at most three. All failures persist on the restricted prescriptions by the low-degree restoration in [Round 14](../../critical_transfer/round14/README.md). At most B edges can disappear. The deleted vertices are pairwise nonadjacent. Otherwise the two original R degrees of an adjacent pair sum to at most B+1≤4. As in [Round 15](../../critical_transfer/round15/README.md), if the smaller Q degree is p, the pair shares at least 2p−12 positions in H. This exceeds p−4 if p>8. At p=8 both must be eights and the two-star bound is three, again impossible. Hence k deleted vertices cost at least k edges and together miss at most B incidences with H since each has Q-degree at least eight.

Any remaining vertex of degree below eight must see every start in C. Otherwise deletion for that start would cost at least four more edges, impossible. Its degree is at least l=4, improved to l=5 when C spans an edge. Indeed the only degree-four obstruction to prescribed restoration is a path whose two fixed endpoints are prescribed, and adjacent starts cannot both see the vertex and a fixed endpoint by K₄-freeness. Thus at least

    m = max(0, ceil((8(19−k)−2(65+B−k))/(8−l)))

deficient vertices remain. Each has Q degree at least l+|C|, costing every start at least max(0,l+|C|−8) neighbour weight in addition to its neighbours in H. At least max(m,4) prescribed vertices must remain for each start. For k=0 the deficit already gives m≥4. For k>0 this follows from the prescription of a path through order eighteen as in Round 15. Therefore

    Σ_{v in C} max(0,k+max(m,4)−|X_v|) ≤ B.

Small.cpp accepts if some k passes these tests. It never imposes the tentative omission on another start.

## Local rows and prices

Use the hashed unfiltered eight/nine seeds and ten through twelve link catalogue from [Round 17](../../critical_transfer/round17/README.md). For eights and nines split heavy positions by exact weights 1–4 respecting required large positions and the cap 17. For each incidence from an eight to a heavy record its demand as in Round 17. At codegree p≤3 count the union of all subsets of the common positions lost on starts where the heavy is compulsory, adding one if some such start is itself common and all common positions disappear. For p=4 count the empty subset and individual lost common positions when compulsory. The demand at weight w is at most the number of tested subsets of size below w since x is also lost. The extra unit is allowed only if w>p.

At a heavy root toward an eight upper-bound the reverse supply by counting those subsets whose removal with the eight and all light common positions leaves a strong link. Common positions are unprescribed and the light ones must disappear. Allow the extra unit whenever every subset passes at p≤3. At nine only the empty subset is possible. Thus supply dominates demand without requiring a simultaneous prescription across different starts.

At larger roots try all light masks with light codegrees at most four. Positions of codegree above five have weight at least two. Use weight budget 17,17,8 at ten, eleven, twelve, including the surcharge at eleven. For any start forcing x out there must be a possible retained subset U of heavy positions excluding the start. Write q for the heavy count, Z=H minus U, and c_i for the number of neighbours of i in Z. Retained positions need w_i≥1+c_i, hence c_i≤3. Therefore q+Σ_U c_i, plus Σ_U max(0,c_i−1) at eleven, must fit the budget. The lost edge bound needs d(x)+7|Z|+q−|U|−e(Z)≤59. Each start may have a different U.

W.txt has integer tuples (a,b,h,r,value). The three negative first fields −1,−2,−3 price respectively one vertex, minus its weight and 2e(H)−3d. For an eight to weight b use h=p+16 times the number of light common positions. At r=0 add the price on the eight and subtract on the heavy. At positive thresholds subtract (b,0,h,r) at the eight if demand reaches r and add at the heavy if supply reaches r. These threshold prices are nonnegative. The nonpositive (1,b,0,0) prices for b≥2 are added at nines per neighbour of weight b and subtracted at weight b for **every** heavy neighbour, giving nonnegative totals.

The triangle versus edge matrix of Q has independent columns by the kernel signing argument. Writing T for its triangle count, the sum of 2e(H)−3d is 6(T−M) ≥ 0.

Consequently the total score is at least

    28·18963232 − 24·21291795 = 19967416.

Verify28.cpp checks nonpositive scores using signed 64-bit integers. On larger roots the checker may skip further restrictions once an upper score is nonpositive. No optimizer is used in verification. Run `bash Replay28.sh` here with Python 3.11+, GNU C++17, assertions and sha256sum. Optionally pass the absolute directory of Round 17's seeds and catalogue.
