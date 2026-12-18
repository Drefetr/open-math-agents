# A marked cut bound from minimal unsatisfiable triangle families

**Theorem.** In a reduced host let S be any set of vertices of marked degrees 5,6,7. If nᵢ counts those of marked degree i, the marked cut c(S) satisfies

    c(S) ≥ 5n₅ + 4n₆ + 3n₇.

In particular S spans at most n₆ + 2n₇ marked edges. Only K₄-freeness and the absence of nonempty signings meeting each touched triangle in both signs are used.

Fix nonempty S. Assign signs to **all** marked edges incident with S, leaving other edges unsigned. Each triangle meeting S requires both signs. This system is unsatisfiable by reduction. Take an inclusion-minimal unsatisfiable family of its triangle constraints. An edge variable occurring in the family occurs at least twice, since otherwise one can satisfy its sole triangle by choosing it opposite another signed edge.

Let T ⊆ S consist of the centres x occurring in these triangles. At each x in T let L be the link given by **only** the family triangles through x, on their other endpoints. Thus L is triangle-free, has minimum degree at least two and order h at most the actual marked degree Hₓ ≤ 7. Write j for the number of its positions outside S. We claim j ≥ 10−h.

Delete the constraints through x, satisfy the remainder by minimality, and try to restore all spokes at x. A bipartite L is impossible since opposite signs across its edges suffice. Moreover, whenever a bipartition of its positions leaves exactly one edge uv uncut, both u and v are outside S. Otherwise uv already has a sign (arbitrary if unused in the remaining constraints). Choose the polarity of the bipartition so that xu and xv both have the opposite sign to uv. This restores all constraints.

The elementary enumeration in `peel.py` shows that the union of endpoints of all such uncut edges has size at least 10−h with just one type of exception. There h=7, the union consists of two adjacent positions p,p′, and some position y is adjacent to the other four positions. To verify exhaustiveness, start with an induced shortest odd cycle, of length 5 or 7, and add remaining vertices by arbitrary independent neighbourhoods. Among the labelled links produced, the minimum degree filter retains respectively 1, 5 and 86 cases of orders 5, 6 and 7, with 10 exceptions at order 7.

Suppose the claim fails in the exception. The four common positions a of x,y and y itself are in S, and p,p′ are outside S. In particular y is in T, and the four triangles xya occur in the family. In the link at y we already have five positions in S, so the same enumeration forces its other two positions q,q′ outside S, adjacent in the link. Both centres have exhausted their marked degrees. There are exactly four common positions, since the link at x already contains p p′ and every position adjacent to y is independent of the other such positions in the link. More explicitly, any common positions are independent and if there were at least five, their complement in the full link would consist of y and at most one other position, nonadjacent to y, making the link bipartite. Thus p,p′ and q,q′ are disjoint. By triangle-freeness and minimum degree two, each a sees exactly one of p,p′ in the family link at x and exactly one of q,q′ in the family link at y. Denote them by p(a), q(a).

Delete the constraints through either x or y and satisfy the rest. Choose opposite signs on xp,xp′, and likewise on yq,yq′. For every a one may set xa opposite xp(a), and ya opposite yq(a). This satisfies all deleted triangles except possibly those on xy. To assign xy it suffices to prevent every pair (xa,ya) from being (++), or to prevent every such pair from being (−−).

If any of the four pairs (p(a),q(a)) is missing, choose the signs so the missing pair alone would give (++), and take xy positive. Otherwise each pair occurs once. Fix one a₀. The edge a₀p(a₀) is a signed edge since a₀ belongs to S. Fix its sign ε using the assignment on the remaining variables, with an arbitrary choice if unused. Choose xp(a₀) and yq(a₀) both of sign −ε. Now only a₀ receives (ε,ε). Change xa₀ to −ε. The triangle xa₀p(a₀) stays satisfied since a₀p(a₀) has sign ε. Set xy to ε. Every constraint is restored, a contradiction proving the claim.

Finally remove the whole block T from S **as a cut calculation on the same host**. At x in T the j exterior positions contribute to the old cut. The only new cut edges at x go into S minus T, and all their spokes are absent from the family, so at most Hₓ−h such edges occur. Therefore

    c(S) − c(S minus T) ≥ Σ_T (j − Hₓ + h) ≥ Σ_T (10 − Hₓ).

Iteration to the empty set proves the theorem. At 43 highs take S to be all mixed highs. At 42 highs the same substitution applies if a=25. If a=24 and v is the inactive low, the cut of mixed highs equals m + h(v) − 2m_AI where m is the active marked cut. When h(v) lies in 5,6,7 also include v in S to obtain m ≥ 5n₅ + 4n₆ + 3n₇ + 10−h(v), with nᵢ here counting only mixed highs.
