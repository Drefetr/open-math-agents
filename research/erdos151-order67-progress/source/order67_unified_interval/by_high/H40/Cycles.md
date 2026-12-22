# Opposite drops and a third charge

Let Q be a K₄-free edge-minimal noncolourable graph of order 27 (no isolates), with minimum degree 8, maximum degree at most 11 and M ≤ 126 edges. Then **T > M**. These hypotheses hold for the individual 125- and 126-edge populations of [Round 17](Populations.csv). Thus the strict prices there exclude M = 125 altogether, and an individual witness at 126 requires at least 127 triangles. The inequalities here concern the witness alone.

## The assignment

Suppose T = M by way of contradiction, using the rank lower bound. Use [Rank](../../active_contacts/Rank.md) and [Rank26](../../critical_transfer/round5/Rank26.md). Choose a bijection assigning to each edge a triangle containing it that minimises the number s of stars with two cycles. At x each neighbour y has successor i when xy receives xyi. Every directed cycle in every such assignment is odd and has length at least five. Reversing a cycle at x reassigns its triangles around that cycle. In a different star at v this changes only the successor of x, and only if v was on the reversed cycle.

A double is an edge xy cyclic at both ends. Reversing the cycle at y through x changes the successor of y at x to the old predecessor of x at y. If this new successor lies in a different component at x, this is a drop. If it first feeds into the old cycle at y, this is a switch. Otherwise the changed star still has y cyclic, with the **same predecessor** there. Indeed deleting y leaves the main tree directed towards its old predecessor, and the new successor is in that tree. By the double lemma of Rank each double allows a switch or a drop in at least one direction.

Write b for the double count, r for the number of doubles that allow no switch, Z for the number of edges cyclic at neither end, and L for total cycle length minus 5(27+s). Let l count degree-eight vertices and put m = 27−l−s, the number of single-cycle stars above degree eight. A two-cycle star has exactly two five-cycles and at most one off-cycle position. The cycle count, gain estimate and two-interior-position charge from the cited proofs give

    b = 135−M+5s+L+Z ≥ 9+5s+L+Z,
    r ≤ G ≤ 9+l−s,
    3b−2r−2Z ≤ m+10s.

Here G is the sum of d−9 over the m stars, at most 2M−216−m−2s. There are exactly ten cyclic positions per two-cycle star and no degree-thirteen exceptions. Consequently 27+5s ≤ m+2r, whence 8s ≤ 18+l. Also G ≤ 2m, so m+2G ≤ 5(m+G)/3 ≤ 5(36−2s)/3. Comparing with 27+5s gives 25s ≤ 99 and s ≤ 3 without any light-count assumption.

## Opposite drops

Assign each of the r nonswitchable doubles to one of its dropping ends. We show that at most five can be assigned to a given two-cycle star at x. Let A and B be the positions so assigned on the two five-cycles. If there is an extra position z it feeds directly to a cycle position α.

Take v in A and w in B that are nonadjacent in Q. In the stars at v and w the predecessors of x are k(v) and k(w) respectively. Reverse their cycles through x. These operations are independent because v,w are nonadjacent. In the star at x the only changes are v → k(v) and w → k(w). By the drops, each of these arrows leads to the opposite cycle, possibly via z, entering at h(v) and h(w) respectively. Thus x now has a simple directed cycle going from v to h(v), along the second cycle to w, then to h(w) and along the first cycle to v. Only one of the two paths can use z.

Suppose v has a one-cycle star in the initial assignment. Start again, this time reversing the first cycle at x before the two operations. At v this can be neither a switch by the choice of v nor a drop because v has only one cycle. Thus x remains cyclic there with the same predecessor k(v). The star at w is unchanged. We may again reverse at v and w, changing exactly the same two successors at x. The directed cycle just described has the same length except for the distance from h(w) to v on the first five-cycle. If positive, this distance changes from d to 5−d, contradicting oddness in both assignments. Hence h(w) = v. Since v,w are nonadjacent, k(w) cannot be v, so k(w) = z and α = v.

The symmetric conclusion holds for w if its star had one cycle. Thus both endpoints of every nonadjacent cross pair belong to the set of the other s−1 two-cycle centres together with α if present. This set has size at most three and supports at most two cross pairs. On the other hand each position sees at most two positions of the opposite five-cycle since the link at x is triangle-free. If both sets are nonempty and their total is at least six, restricting to sizes 1+5, 2+4 or 3+3 up to interchange gives at least three missing cross pairs. This is impossible. If a set is empty, five is automatic. Hence **r ≤ 5s**.

## A third charge

For each switchable double choose one switching end x with other endpoint y. In the star at x its new cycle uses the old off-cycle path

    k → p → … → r' → t → y

where p and r' can be consecutive. In Rank, the two positions p and r' give extra charges when their opposite ends are cyclic. We also use t when its opposite end is cyclic and unchanged by the reversal at y. Indeed xt is now a double, while at x the switch leaves a mark at y (the old cycle minus y feeds into it), so t cannot be marked too in degree at most eleven. The switch or drop for xt must be possible at t, giving a mark or a two-cycle position in the unchanged star there. These extra charges are distinct from each other and the original double charges as in Rank. Each switching star has at most one marked position, and the additional edges were originally off-cycle at their charging source. At most 2Z directed incidences in the three-position count lack a cyclic opposite end.

The star at t changes only when t is on the cycle reversed at y. In the link at y the edge xt cannot be a cycle edge there, since the triangle xyt was assigned to xt. Thus this exception would give a chord, impossible on a five-cycle in a triangle-free link. On a cycle of length h ≥ 7 at y at most h exceptions can occur, since each uses a different position x on this cycle. Summing h ≤ 7(h−5)/2 gives at most 7L/2 exceptions in total. Hence

    4b−3r−2Z ≤ m+10s+7L/2.

Substituting b ≥ 9+5s+L+Z and r ≤ 5s yields 9+l+L/2+2Z ≤ 4s. This requires s ≥ 3, and together with 8s ≤ 18+l implies 4s ≤ 9, a contradiction.

This argument is mathematical and outside Lean. The hypotheses on the populations and the strict triangle bound at 125 are the separate computer-assisted inputs.

## Deleting triangle constraints

The same argument applies to any noncolourable subfamily of the triangles of Q, keeping the original M edge variables. Any such family uses every edge by edge minimality. Moreover a nonempty partial signing splitting every touched row of this family could be completed by colouring the unsigned proper subgraph of Q, which is impossible. Hence full column rank still holds and all assignment, reversal and charging arguments apply unchanged if this family has M rows. In particular in the 126-edge case **every family of at most 126 triangle constraints is colourable**.

At positive surplus g = T−126, deleting any g triangle constraints allows a good colouring for the remaining constraints. In particular if T = 127, then for each specified triangle there is a colouring with exactly that triangle monochromatic. If T = 128, any two specified triangles can be made to contain all monochromatic triangles between them, with at least one monochromatic. None of these assertions permits replacing T by M for the witness itself.

## General size consequence

With order n and maximum degree eleven, for a minimum-s assignment with s ≤ 3, the bounds above at triangle equality read

    32n−7M+8s ≤ l ≤ 4M−19n+4s.

Indeed b = 5n−M+5s+L+Z, m = n−l−s and G ≤ 2M−8n−m−2s. Apply the old and new charge bounds respectively. Eliminating s and using l ≥ 0 gives 15M ≥ 70n+l, so M ≥ 14n/3. Equality forces l = 0 and s = n/12. This applies to a K₄-free edge-minimal noncolourable graph with the stated maximum degree and the minimum-s condition, independently of any ambient degree or safety data.
