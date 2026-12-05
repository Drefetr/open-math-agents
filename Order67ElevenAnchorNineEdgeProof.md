# The nine-edge six-vertex residues

Use the order-67 hypotheses and notation of the [forced-triangle argument](Order67ElevenAnchorTwoForcedTriangles.md). In this note $|R|=6$, $e(R)=9$, and the effective sum of the eleven anchors is at most 73. The degree budget is $D+C\le60$. Write $c_j$ for the count of anchors with private size $j$. The profile catalogue permits four rows with $c_0=0$ and baseline crossing cost $3c_2+6c_3=48$, and one row with $(c_0,c_1,c_2,c_3)=(1,1,1,8)$ and baseline 51. [Profile catalogue](Order67ElevenAnchorProfileData.lean) · [Six-vertex atlas](Order67TriangleFreeAtlasEightLevel6.lean)

## Two disjoint forced triangles

For index 20 the residue is the triangular prism. Its forced triangles are $0,3,4$ and $1,2,5$, and the edges between them form a perfect matching. For index 28 the forced triangles are $0,2,5$ and $1,3,4$, and every residue edge has a triangle witness in the residue.

The support inequality $12\le4(c_0+c_1)+c_2$ leaves only $(0,3,0,8)$. The three size-one anchors provide all ordinary residue contacts. The forced triangles give $D\ge12$ and the eight saturated groups give $C\ge48$, so both are equalities. Each size-one group has zero crossings. Each vertex sees exactly two of the size-one anchors, and each forced triangle contains all three missing-anchor colors.

A nonadjacent same-color pair gives the familiar safe triple by adding any vertex of a different color and removing their common anchor. The vertices all see that anchor and miss its private holder. This finishes index 28 because every residue edge occurs in a residue triangle, and each residue triangle must be rainbow by four-clique freeness.

In the prism, suppose instead that every same-color pair is joined by its matching edge. Denote the three anchors by $a,b,c$. Remove $a$ and $b$, leaving $c$. Take the color-$c$ pair, a color-$a$ vertex from the first triangle, and a color-$b$ vertex from the second. These four vertices span a path with a nonbare matching edge in the middle and one internally witnessed edge in each triangle. The vertices seeing the retained anchor $c$ miss each other, and the other retained anchors have empty residue links. The private group at $a$ has zero crossings, so its holder misses all four vertices. The four vertices, that holder, and the nine retained anchors give a safe fourteen-set.

## A single forced triangle

Index 18 has the forced triangle on $1,3,4$, and the only edge that can be bare is $12$. Index 33 has the forced triangle on $0,3,4$, and the only edges that can be bare are $15$ and $25$. Write $q_a$ for the number of ordinary unique residue vertices at anchor $a$, $Q=\sum_a q_a$, and $Q_0$ for the part from size-zero anchors. Locality gives every residue vertex at least one ordinary anchor contact. For the ordinary contact counts $d_R(x)$ to $I$,

$$
D+Q=12+\sum_{x\in R}\max(0,d_R(x)-2).
$$

For a size-one group, let $T$ be the residue vertices ordinarily anticomplete to its private holder. Given an ordinary unique vertex $x$, the vertices of $T$ other than $x$ and its ambient bare neighbors form a clique. Two nonadjacent vertices there would form a safe triple with $x$ after removing its unique anchor, and the private holder would extend the triple to a safe fourteen-set. Thus if $x$ has no bare residue neighbor, the crossing cost is at least two. If $x$ has at most one, the cost is at least one.

If a size-one group has two ordinary uniques $x,y$, at least one has no bare residue neighbor. At index 18, if they are the endpoints of the only possible bare edge, their common anchor witnesses that edge. At index 33 two leaves of a bare star are nonadjacent, so they cannot form a unique pair. A center-leaf unique pair makes that leaf's only possible bare edge nonbare. Now suppose, with $y$ having no bare residue neighbor, that the crossing cost is at most two. Then $|T|\ge4$ and $T\setminus\{y\}$ is a clique of size at least three. It follows that $x$ has no bare neighbor in $T$, since any edge incident to $x$ in that clique has a triangle witness there and $xy$ has the original anchor as witness. Thus $T\setminus\{x\}$ is also a clique. The pair $xy$ is adjacent by locality, so $T$ is a clique of size at least four, a contradiction. Two ordinary uniques therefore cost at least three crossings.

A size-two group pays at least three crossings, or four if it has an ordinary unique. A saturated group pays at least six crossings and has no ordinary uniques. A size-zero group has at most two ordinary uniques. Consequently, with $b$ the profile's baseline cost,

$$
C\ge b+Q-Q_0-\varepsilon,
$$

where $\varepsilon\in\{0,1\}$ can equal one only for index 33 when vertex 5 is the sole ordinary unique of a size-one anchor, both $15$ and $25$ are bare, and that group's crossing cost is zero.

The baseline-51 profile forces $\varepsilon=1$ and $Q_0=2$, since $D+C\le60$ and $D+Q\ge12$. All three forced-triangle vertices have ordinary degree at least two. The size-zero anchor must therefore have vertices 1 and 2 as its two ordinary uniques, while 5 is unique at the size-one anchor. Vertices 1 and 2 are nonadjacent, contradicting locality.

For the baseline-48 profiles, $Q_0=0$ and $D+Q\le13$. At most one residue vertex can have ordinary degree at least three. A size-two anchor covering a forced triangle edge would need degree at least three at both endpoints, so each of the three edges needs a size-one support. A triangle-free size-one link covers at most one edge of a triangle. Thus only the profile with three size-one groups remains.

## The last missing-anchor configurations

All ordinary anchor contacts now go to the three size-one anchors. The vertices of the forced triangle see exactly two of them. Whenever three residue vertices with exactly two contacts form a triangle, their missing-anchor colors are rainbow. Also, for two nonadjacent vertices of the same color and a third vertex of a different color, the triple and the private holder of their common anchor give a safe fourteen-set after removing that anchor.

At index 18, there is no crossing credit $\varepsilon$. Therefore $D+Q=12$, every vertex has at most two ordinary contacts, and a vertex with no bare residue neighbor cannot be ordinary unique, since that would pay above its unique credit. In particular vertex 0 has two contacts. The triangles $034$ and $134$ are rainbow and force 0 and 1 to have the same color. The pair $01$ is nonadjacent, so it forms the desired replacement triple with vertex 3.

At index 33, if $\varepsilon=0$ again every vertex has at most two ordinary contacts. If $\varepsilon=1$, vertices 1 and 2 miss the unique anchor of 5 because their edges to 5 are bare. They also have at most two contacts. In either case, if vertex 1 has two contacts, the rainbow triangles $014$ and $034$ make it share a color with vertex 3, which it misses. If vertex 2 has two contacts, triangles $023$ and $034$ instead make it share a color with vertex 4, which it misses. Either pair produces the replacement triple with vertex 0.

It remains that vertices 1 and 2 are both ordinary unique. The edges $15$ and $25$ must be bare. In the no-credit case a unique without a bare residue neighbor would make the crossing inequality strict, and in the credit case both bare edges already follow from $\varepsilon=1$. The two uniques have different anchors $a_1,a_2$ because $12$ is a nonedge. Vertex 5 then misses both $a_1,a_2$ and is unique at the third anchor $a_5$.

In the triangle $034$, each of the three anchors sees two vertices. If $a_1$ sees vertex 3, its two triangle neighbors join vertex 1 in a triangle-free triple, since vertex 1 misses 3. The triangle edge in that triple has only $a_1$ as a common anchor, and any edge incident to 1 has no retained common anchor because 1 is ordinary unique. All three see $a_1$ and therefore miss its private holder. This would give a safe fourteen-set, so $a_1$ misses 3. The same argument shows $a_2$ misses 4. Hence $a_5$ sees both 3 and 4. The triple $\{3,4,5\}$ has just the edge $34$, whose only common anchor is $a_5$. All three vertices see $a_5$, so its private holder can join the triple and the ten retained anchors. This finishes the four nine-edge shapes by written arguments.

## Lean verification

The graph theorem covers all four labels. For the triangular prism, Lean checks a table of safe replacements after fixing the missing-anchor colors on one triangle. For labels 18 and 33, the formal crossing ledger uses a weaker cost for groups with two ordinarily unique vertices. When the ledger is tight, an ordinarily unique vertex with no bare residue neighbor must share its unique anchor with another ordinarily unique vertex. Lean checks the resulting three-anchor support patterns and transports the selected triple to the host graph. [Composed theorem](Order67ElevenAnchorSixNine.lean) · [Prism](Order67ElevenAnchorSixNinePrism.lean) · [Single-triangle checks](Order67ElevenAnchorSixNineSingleFinite.lean)
