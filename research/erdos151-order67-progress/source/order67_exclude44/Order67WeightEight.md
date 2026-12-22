# Order 67 · Weight eight at a core ten

Under the [44-high hypotheses](Order67Exclude44.md), any core ten v with neighbouring weight s = 8 has **at most two neighbouring tens and at most 18 link edges**. With [B ≤ 22](Order67Charge22.md) it has at most 33 residual edges.

Use S = N_Q(v), R the remaining twelve vertices, and Cᵤ = N_Q(u) ∩ S for u in R. The [private-group restrictions](Order67FortyTwo.md) give 40 ≤ w ≤ 42 for the incidences of S with the highs, and at least eight quads. A quad anchor has core degree at most nine. Therefore there are at most two tens in S. To bound t, count the deficit

    D = Σ (4−|Cᵤ|) = 48−(78−2t) = 2t−30.

Every Cᵤ contains an edge by enlargement. As in the [centred exchange proof](Order67Centres.md), if x in Cᵤ has a quad, no safe exchange can replace x by u since all four private neighbours of x could then be adjoined.

## Allowing ambient edges outside the core

The available capacity of S after counting core edges and high contacts is 42−w. Each extra ambient edge within S uses two units and each extra edge to R uses one.

When w = 40, all anchors have quads. At most two vertices u in R can have an extra ambient edge to S. At every other u with |Cᵤ| ≤ 3, the ambient graph on Cᵤ is triangle-free and contains an edge. Even with an extra edge inside S it has a centre. Replacing that centre by u is safe since all edges from u to S are core edges. This is impossible, so D ≤ 4.

When w = 41, [at least nine anchors have quads](Order67FortyOne.md). There is no extra edge within S and at most one exceptional u. Among the other vertices a two-contact set is impossible. As in the weight-nine proof, every three-contact set must be a path centred at the sole nonquad anchor, and the leaf pairs of these paths are disjoint. Its degree in S is at most five, so there are at most two paths. Including the possible exceptional u gives D ≤ 4.

## The two remaining anchors

When w = 42 there is no extra ambient edge touching S inside the lows. With at most one nonquad anchor the preceding argument gives D ≤ 2. Otherwise let x,y be the two nonquad anchors. Their groups are private triples.

Any two-contact set has to consist of x and y, since both contacts are centres. For a three-contact set missing one of x,y, its only possible form is a path centred at the other, with both leaves quad anchors. At each centre the leaf pairs are disjoint. Indeed if two paths at x share a leaf z then the corresponding residual vertices are nonadjacent by K₄-freeness on xz. Replacing x and z by those vertices is safe since they each retain only one neighbour, and the quad of z gives a safe fourteen-set. Thus at most four three-contact sets miss one of x,y.

Any remaining small set, of size two or three containing both x and y, requires xy to be an edge. Otherwise every possible centre would be a quad anchor or a path centred at a nonquad anchor with the other as a leaf, which requires xy. The corresponding residual vertices are pairwise nonadjacent by K₄-freeness on xy. If there were three of them, replace x and y by these three in S. Each retains at most one neighbour in S, so the set is safe. The private triple of x sees none of them because they all see x. This gives a safe fourteen-set.

Hence D ≤ 4+2·2 = 8. Equality would require two vertices with contact set exactly {x,y} and four of the paths missing one of the anchors. Choose such a path, say centred at x. Remove x and y from S and insert its residual vertex together with the two vertices having contact set {x,y}. Those two are nonadjacent and retain no neighbours in S. Any edge from them to the path vertex is marked by x. The two remaining leaves of the path are nonadjacent. This set of eleven is safe, and the private triple of x again extends it to fourteen. Equality is impossible.

Thus D < 8 and t ≤ 18. The residual identity e = 12+B/2+t−8 gives the stated bound.
