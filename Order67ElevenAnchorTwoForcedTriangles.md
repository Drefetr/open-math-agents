# Two disjoint forced triangles at eleven anchors

Let $I$ be an ordinary local independent eleven-set in a $K_4$-free graph on 67 vertices with no safe fourteen-set. Let $R$ be the residue, and $P_a$ the bare-private group of anchor $a$. Let $D$ be the number of ordinary contacts from $R$ to $I$, and let $C$ be the number of ordinary contacts from $R$ to the private groups. For a six-vertex residue with $e$ edges, the degree budget gives $2e+D+C\le78$. The link of each anchor in $R$ is triangle-free. A size-three private group meets each residue vertex and its anchor has an empty residue link. A size-two private group costs at least three crossings. [Physical degree budget](Order67ElevenAnchorPhysicalBudget.lean) · [Private-group costs](Order67ElevenAnchorCrossCosts.lean) · [Link bounds](Order67ElevenAnchorLinkCaps.lean)

Call a residue edge forced if it has a common neighbor and a common nonneighbor in $R$. A forced edge $xy$ needs an ordinary anchor adjacent to both endpoints. Indeed, the common neighbor witnesses that $xy$ is nonbare, and the common nonneighbor completes a safe triple. This triple joins all eleven anchors safely unless an anchor sees $xy$. Thus a triangle consisting of forced edges requires three different supports. Each vertex of the triangle has at least two ordinary anchor contacts.

If a size-two group's anchor $a$ covers a forced edge $xy$ in a triangle $xyz$ of forced edges, both $x$ and $y$ are anticomplete to $P_a$. The edge $xy$ is nonbare through $a$, so another anchor $b$ must see $x$ and $y$. Otherwise the pair and $P_a$ join the ten retained anchors to give a safe fourteen-set. Neither $a$ nor $b$ sees $z$, by $K_4$-freeness. The edges $xz$ and $yz$ therefore give a third ordinary anchor contact at both $x$ and $y$. [Retained-anchor pair lemma](Order67TenAnchorTightLinks.lean)

Suppose two disjoint triangles of forced edges partition $R$. They give $D\ge12$. If $D\le14$, at most two vertices have three or more ordinary anchor contacts, so size-two groups can cover at most one of the six required edges. Each anchor with a private group of size zero or one can cover at most one edge of each triangle. Consequently at least three anchors must have private groups of size zero or one.

## Two eight-edge shapes

The complement-atlas indices 23 and 31 have the following residue triangles. In each listed partition all six triangle edges are forced. [Six-vertex atlas rows](Order67TriangleFreeAtlasEightLevel6.lean)

| Complement index | First triangle | Second triangle | Cross edges between triangles |
|---|---|---|---|
| 23 | $0,4,5$ | $1,2,3$ | $01,02$ |
| 31 | $0,2,5$ | $1,3,4$ | $03,12$ |

At effective sum at most 73, five rows in the eight-edge profile catalogue have baseline cross counts of 51 or 54. Each contradicts $D\ge12$ and $D+C\le62$. The other four rows have baseline 48, so $D\le14$. Among these rows only the one with three size-one groups has three anchors of private size zero or one. It has eight saturated groups. [Arithmetic profile catalogue](Order67ElevenAnchorProfileData.lean)

For index 23, vertex 0 has four residue neighbors. Its two ordinary anchor contacts and at least one contact to each of the eight saturated groups give ordinary degree at least fourteen. This contradicts the degree bound of thirteen. [Pointwise degree bound](Order67ElevenAnchorPhysicalBudget.lean) · [Saturated-group contacts](Order67ElevenAnchorReplayDegree.lean)

For index 31, the three size-one anchors supply all ordinary contacts. For either forced triangle each anchor meets at most two vertices, and each vertex meets at least two anchors. Each vertex therefore meets exactly two anchors, each anchor sees two vertices in each triangle, and $D=12$. Color each residue vertex by the size-one anchor it misses. Each of the two triangles has one vertex of each color. Since the eight saturated groups cost 48 crossings, the three size-one groups spend at most two crossings in total. Choose a size-one anchor $a$ with zero crossings, and write $b,c$ for the other two.

If the pair of color $b$ is nonadjacent, choose that pair and one vertex of color $c$. This triple is triangle-free. Any edge between the colors has the common anchor $a$, which witnesses that it is nonbare. Such an edge has no retained common anchor after deleting $a$, since one endpoint misses $b$ and the other misses $c$. The triple and the private holder of $a$ join the ten retained anchors to give a safe fourteen-set. The same argument applies to a nonadjacent pair of color $c$.

It remains to consider both the color-$b$ and the color-$c$ pairs joined by edges. These are the two cross edges of the residue. Delete $a$ and $b$, keeping $c$. Take the two vertices of color $c$, the color-$a$ vertex in the first triangle, and the color-$b$ vertex in the second triangle. The only edges in this four-set are the color-$c$ cross edge and one edge in each triangle. The former has a common original anchor and the latter two have internal witnesses in $R$. Among retained anchors only $c$ sees any selected residue vertex, and the two it sees are nonadjacent. The safe four-set and the private holder of $a$ join the nine retained anchors to give a safe fourteen-set.

## The third eight-edge shape

For index 32 the triangles on $0,2,3$ and $1,2,3$ consist of forced edges. Vertices 0 through 3 each need at least two ordinary anchor contacts. Vertices 4 and 5 need at least one each by locality. This gives $D\ge10$. A baseline of 54 is impossible. A baseline of 51 gives $D\le11$, so at most one of vertices 0 through 3 can have three ordinary contacts. No size-two anchor can cover any forced edge in the two triangles. The profiles with baseline 51 have at most two size-zero or size-one groups, too few to cover even one forced triangle. [Arithmetic profile catalogue](Order67ElevenAnchorProfileData.lean)

In the row with three size-one groups, those three anchors supply all ordinary contacts. Each vertex in the two forced triangles therefore has two contacts and misses exactly one of these anchors. Both triangles are rainbow in the missing-anchor colors, so vertices 0 and 1 have the same color. They are nonadjacent. Vertex 2 has a different color. The common anchor of the two colors is a size-one anchor. Removing it and using its private holder with $\{0,1,2\}$ gives a safe fourteen-set. The selected residue vertices all see the removed anchor and therefore miss its private holder. Any edge of the triple is witnessed by the removed anchor and is unblocked by the retained anchors.

The remaining three profiles have no size-zero group and have respectively $(c_1,c_2)=(0,6),(1,4),(2,2)$ size-one and size-two groups. Each of the five forced edges on vertices 0 through 3 must be covered. A size-two anchor can cover only one edge because its residue link has at most two vertices. If it covers a forced edge, both endpoints miss its private group and the edge is nonbare through the anchor. The retained-anchor pair lemma then gives a second covering anchor. Thus an edge missed by all size-one anchors needs two size-two anchors. A size-one anchor can cover at most two of these five edges. The only possible pairs of edges in its triangle-free link are $\{02,12\}$ and $\{03,13\}$.

With zero size-one anchors, the five edges would need ten size-two anchors. With one size-one anchor, at least three edges would need two size-two anchors each, exceeding the four available. In the last profile, the two size-one links must cover both pairs $\{02,12\}$ and $\{03,13\}$, and both size-two anchors must cover $23$. Remove the size-one anchor covering $\{02,12\}$. Its link contains the triple $\{0,1,2\}$, so its private holder misses the triple. The other size-one link misses vertex 2 by $K_4$-freeness. The size-two links are both $\{2,3\}$. No retained anchor therefore blocks either edge of the triple. The triple and private holder give a safe fourteen-set with the ten retained anchors.

This closes all three eight-edge atlas shapes by written arguments.

## The seven-edge shape

Write $c_j$ for the number of anchors with private group of size $j$. For two disjoint forced triangles, the six required edges give

$$
12\le 4(c_0+c_1)+c_2.
$$

Indeed, the size-zero and size-one anchors cover at most $2(c_0+c_1)$ of these edges. Every other edge needs two different size-two anchors, each of which can cover only one edge. This last fact uses the retained-anchor pair lemma as in the overlapping-triangles case.

The only seven-edge shape is index 24. Its two triangles are on $0,4,5$ and $1,2,3$, joined by the single edge $01$. Every triangle edge is forced. Of the thirteen seven-edge profiles, only three size-one groups and eight size-three groups satisfy the displayed inequality. The three size-one links supply all residue contacts, so their missing-anchor colors make both triangles rainbow.

Choose any size-one anchor $a$. Among the two other colors, at least one of the same-color pairs is nonadjacent because there is only one cross edge between the triangles. Use that pair and a vertex of the other color as the replacement triple. All three vertices see $a$, so they miss its private holder. Every edge in the triple has $a$ as a witness and has no retained common anchor. The triple and the private holder give a safe fourteen-set with the ten retained anchors. This is a written exclusion of the seven-edge case.
