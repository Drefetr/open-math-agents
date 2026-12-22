# Simultaneous extension at a triangle of degree-eight vertices

## Result

Let Q be a K₄-free edge-minimal graph with no red/blue edge colouring avoiding monochromatic triangles. Drop isolates, assume maximum degree at most 13, and write n for order and M for size. All degrees in this note are in Q. Call a vertex light if its degree is eight.

**The light vertices induce a triangle-free graph if n=30 and M≤133, or n=29 and M≤129.** At n=28 and M≤126 or n=29 and M=130, deleting any light triangle must leave minimum degree at least eight and every remaining link strong. In particular a light triangle is isolated among light vertices, and every outside vertex seeing two corners has degree at least ten.

This is computer-assisted and outside Lean. It imports the previously established local and prescribed-path results specified below. No assumption about the degree of a common hitting vertex is needed. A good colouring of a single deletion alone would not justify criticality. Apply this argument to an individual minimal witness, not its union or the ambient induced graph.

## Three simultaneous tests on the same remainder

Suppose T={u,v,w} is a light triangle. Write F=Q−T. Every good colouring of F must fail to extend across T. In the order uv,vw,uw let A,B,C be the groups of common neighbours outside T. They are disjoint by K₄-freeness. Their sizes a,b,c are one or two by the minimum codegree and light-light bound in [Rank](../round4/Rank.md). The link of each light vertex has minimum degree two and every cut leaves at least two edges uncut, by criticality.

Freeze any good colouring of F. Each corner has six exterior neighbours. Enumerate the 64 spoke assignments at that corner, keeping those respecting every triangle with only this corner in T. At u project onto A,C in that order. Similarly use A,B at v and B,C at w. The three projected families lift independently. For each choice of three strings a triangle edge can receive colour i exactly when the two strings on its common group never both give i at the same position. Extension succeeds if all three lists are nonempty and their union contains both colours.

**Local lemma.** At each corner there exist at least two distinct two-edge paths within its six exterior neighbours whose two edges are opposite in every good colouring of F. The paths can be chosen before the colouring.

Check.py verifies this as follows. Label the two other corners 6 and 7, with the two shared groups placed first in fixed order on the other six positions. Try all 2^15 graphs there, then impose triangle-freeness, minimum degree two and the cut condition on the whole link. This includes every ordering of both shared groups. The counts of labelled links for sizes 11,12,21,22 are 24,36,36,60. Enumerate every binary word on the exterior link edges, recording its full projected family. For a fixed word at u try all inclusion-minimal projected families at the other corners. Replacing a family by a nonempty subfamily preserves impossibility, so this test retains all actual words. Allowing inconsistent exterior colours between corners also only enlarges the result. For every link with retained words, intersect the sets of adjacent edge pairs coloured oppositely over all such words. At most six words remain per link and at least two paths survive the intersection in all eight size triples. Triangle-freeness makes the paths induced. Relabel the triangle to apply this at each corner.

For each resulting path P in F the prescription making both edges blue fails. Each vertex outside T misses at least one corner, so there is a failing path avoiding that vertex. This last quantifier is the reason for doing the three tests together.

## Cost of omitting vertices

For one such P choose a smallest induced failure in F containing P. Keep both path edges and minimise its edges subject to failure, obtaining K. It admits an unrestricted good colouring by criticality of Q. Let O be the vertices omitted from Q, k=|O|≥3, W=V(K) minus the three path vertices, and w=n−k−3. Each W vertex has a strong link in K, since it can be restored if a cut has at most one uncut edge. Here strong means at least eight positions and every cut leaves at least two edges uncut.

We use k≤n−20. For clarity, the [order-19 path proof](../round3/Path19.md) extends to this setting. Through 18 use [Local](../round3/Local.md). At 19, if all 16 vertices off the path have degree eight in the induced failure, use the light diamond argument there. Each must see at least two path vertices. The path vertices each lost their common corner and have degree at most 12, giving at most 32 contacts. Equality forces exactly two at every off-path vertex. These two cannot be adjacent. Indeed in that vertex's link the other six positions induce maximum degree one. If the two positions are adjacent, each of the six must see exactly one of them by minimum degree two and triangle-freeness. Any matching edge then joins opposite classes, making the link bipartite. Thus only the two path ends could be seen, which contradicts equality at the middle. Hence there is a pivot of degree at least nine. The remaining nine-position argument of Path19 applies unchanged to the induced failure.

Import the folded rank, mixed prices and crossing estimate of [Path26](../round5/Path26.md), from its section on counting an edge-minimal failure up to the definition of B. Those estimates use only critical restoration outside P, a good unrestricted colouring, the common deleted corner and the degree cap. They precede the order-specific omission table. With X the degree excess above eight on W in K, they give

    760w + 312 ≤ 1524X + Σ B_i.

For path degrees d in K, path incidence counts m=1,2,1, and incident path codegree sums h=x,x+y,y, put f=d−m. Then

    B_i = 328f + 30h − 118 max(0,4f+h−2t*).

At the ends d≥5 and t*=2d−5+floor((d−5)^2/4). At the middle d≥4 and **t*=floor(d²/4)−1**. Mantel equality would give a complete bipartite link. The nonadjacent ends would lie in one part, permitting restoration of both prescribed spokes with the same colour by orienting the cut. Codegrees x,y are positive, at most d−3 at their end and d−2 at the middle, and equal two at a degree-five end.

Set E=2M−8n, R=e_Q(O)−Σ_O(d_Q−8), s_i=|N_Q(i)∩O|−(d_Q(i)−8) for path vertices. Counting lost edges into W gives

    X ≤ E−8k+2R+Σ s_i.

Every vertex outside T sees at most two corners, and seeing two requires degree at least nine by the all-light diamond exclusion. Thus each contributes at most one after subtracting its excess. Turán on O minus T gives R≤k+floor((k−3)²/3) and s_i≤min(k−2,8−d_K(i)). The checker maximises the right side minus the left side of the price inequality with these bounds. Negative values exclude the case.

| n | M ceiling | Gaps for k=5 through n−20 in order | First k=4 test | Second k=4 test |
|---|---|---|---|---|
| 30 | 133 | −5112, −6204, −8492, −7732, −3924, −116 | −4696 | −4932 |
| 29 | 130 | −1304, −2396, −4684, −3924, −116 | −888 | −1124 |
| 28 | 126 | −544, −1636, −3924, −3164 | −128 | −364 |

## Four omissions and the common remainder

We will use a stronger estimate whenever a path vertex i has a strong link in Q−O. Then s_i=8−d_{Q−O}(i)≤0. In computing the upper bound with this cap, use t*≤12 at d_K=8. Indeed if its degree in Q−O is also eight, the strong eight-link has at most twelve edges by the eight-link catalogue in [Path19](../round3/Path19.md). Otherwise s_i≤−1, and replacing it by zero pays for imposing the same cap numerically since the decrease in B is at most 2·118·(15−12)=708<1524. No claim that K is induced is needed.

Suppose some selected path gives k=4, omitting z in addition to T. The first k=4 test maximises over all permutations of the caps (2,1,1). Its negative gap forces at least two path vertices with s_i=2. Each has degree seven in F and is adjacent to z. Also R must equal four, since losing one unit costs 3048, more than even the unrefined k=4 gaps of 1792, 1032 and −2776 respectively. Therefore z too has degree seven in F.

Let D consist of all vertices of F of degree below eight. Every selected path at every corner contains all but at most one member of D, since off-path vertices in K have degree at least eight and k≤4. Thus 3≤|D|≤4. If there are four, each corner sees at least three, requiring nine incidences though at most eight are possible. With three, each corner sees exactly two and each member of D sees exactly two corners. At the corner of our path, both members seen must lie on every selected path there. Each path omits the same z. There are at least two distinct paths at this corner. Their third vertices are distinct because the exterior link is triangle-free.

Consequently the third vertex of the first path has a strong link in F−z, witnessed by the failure for the second path in which it is off-path. The second k=4 test uses all permutations of (2,2,0) with the strong estimate at the zero position. This is impossible as well.

## Three omissions

Every selected failure must now span F. For every vertex y of F choose a corner missing y and one of its selected paths. Its failure gives a strong link at y in F. This establishes the stated structural conclusion at all three ceilings.

Apply the strong estimate to all three path positions, with caps (0,0,0). At n=30, M=133 the resulting gap is −1096. At n=29, M=129 it is −336. Smaller M only decreases the gap. At (29,130) and (28,126) the gaps remain positive at 2712 and 3472 respectively, so the calculation stops at the structural conclusion there.

## Replay and scope

Run `python3 -B Check.py` here and compare with Results.txt. The linked graph inputs, including the local mixed prices, are imports. A separate development check used the historical seven unlabelled links from TenLinks.cpp and the TenPrice projected families. This standalone replay regenerates labelled links directly. The graph-theoretic conclusion concerns light triangles only. No count of eliminated projection records follows without testing population and link compatibility.
