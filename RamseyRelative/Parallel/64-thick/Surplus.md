# Strict incidence inequalities

This paper proof uses the positive-weight rank theorem of [38 §2](https://github.com/Drefetr/open-math-agents/blob/0d417841f98731f6e04e6562298afb6010e1f94a/RamseyRelative/Parallel/38-exchange/Rigidity.md). Write $m(e)$ for triangle multiplicity. Assume no marked edge is weak.

**Theorem.** For a nonempty family $U$ of marked edges let $\Gamma(U)$ be the triangles it meets. Equality $|\Gamma(U)|=|U|$ requires at least two double edges in $U$. If $U$ contains all three edges of every triangle it meets, equality requires at least **eight** double edges.

Thus every nonempty family of edges of multiplicity at least three has strict surplus, including in a mixed host. For a closed family (one satisfying the second hypothesis) with fewer than eight doubles,
$$
 \sum_{e\in U,\ m(e)\ge4}(m(e)-3)\ \ge\ \#\{e\in U:m(e)=2\}+3.
$$
This applies to a whole triangle component containing a pentagonal wheel of double spokes and at most two further doubles. The five spokes by themselves remain tight.

## 1. From rank to perfect matchings

For a tight $U$ the bipartite incidence graph on $\Gamma(U),U$ has a perfect matching. Every perfect matching has the **same permutation sign**. Otherwise weight a chosen matching by one and the remaining incidences by a sufficiently small positive number. The determinant has the chosen sign. Interpolating between opposite choices contradicts the rank theorem on these columns, zero elsewhere. The incidence graph has girth at least eight. Two triangles cannot share two edges. Three pairwise intersecting triangles sharing three distinct edges would give a $K_4$ (start with two triangles on one edge and join their other tips).

Contract a fixed matching and direct each remaining incidence from its row to its column. On any strongly connected component the corresponding square block is connected and matching covered, meaning every edge belongs to a perfect matching. Indeed a nonmatching arc there lies on a directed cycle and one can switch along it. The sign property persists by extending with the fixed matching off the block. A source keeps all incidences of its columns. A sink keeps all incidences of its rows.

A cycle is central if deleting it leaves a perfect matching. In the original block every central cycle has length at least **ten**. Switching on a central cycle of length $2a$ changes the permutation sign by $(-1)^{a-1}$, so $a$ is odd and the girth excludes four and six.

## 2. Short central cycles in Pfaffian graphs

We give the matching details since the incidence graph need not be regular. A bipartite graph is Pfaffian if signs can be assigned to its edges so all nonzero determinant terms have the same sign. This is equivalent to the orientation formulation by [Robertson, Seymour and Thomas, *Permanents, Pfaffian orientations, and even directed circuits*, 1.1](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/Annals/150_3/seymour.pdf). We use their structural theorem 6.8 and the decomposition in its proof, pp. 963–964.

**Lemma.** A simple connected matching-covered Pfaffian bipartite graph of minimum degree at least three has two vertex-disjoint central cycles, each a square or a hexagon.

A nontrivial tight cut has more than one vertex on each side and every perfect matching crosses once. If there is such a cut, choose inclusion-minimal nontrivial tight shores inside the two sides separately. In each shore contract the exterior to a marker and suppress parallel edges. The shore has one more vertex of one class than of the other, and all boundary edges leave the majority class by matching coverage. Thus the marker belongs to the minority class. Matchings project, and any projected matching lifts by taking the exterior from an original matching using its chosen marker contact. Hence the projection is connected and matching covered. It remains Pfaffian. Keep interior signs. For each marker edge, terms using that edge agree up to its sign, since they lift with identical exterior and their ratios are unchanged. Choose the marker sign accordingly. Central cycles avoiding the marker lift as central cycles by the same argument.

The resulting graph has no nontrivial tight cut, since a smaller shore avoiding the marker would lift. If there was no cut to begin with, take the entire graph with no marker. Each graph so obtained is a brace, i.e. every matching of at most two edges extends to a perfect matching. Indeed a nonempty proper subset $X$ of a class has at least $|X|+1$ neighbours by connectedness and matching coverage (equality at $|X|$ would prohibit incoming edges from the rest). For $|X|$ at most the class size minus two it has at least $|X|+2$, since otherwise $X\cup N(X)$ is a nontrivial tight shore. Apply Hall after prescribing two edges. A four-vertex brace would be a square with a degree-two vertex opposite the marker, unchanged in the original graph, impossible. Larger braces here have minimum degree at least three by the same inequalities.

A connected Pfaffian brace on at least six vertices is Heawood, planar, or a trisum of three smaller connected Pfaffian braces along a square, each with points outside the square, by the cited result. In the non-Heawood cases **every square has a disjoint square**, and a square exists.

* In a planar embedding faces are bounded by cycles. Indeed there is no cut vertex, since after its deletion every component could be perfectly matched by matching the vertex into a different component, contradicting parity. Euler's formula and the face lengths give at least $6+\sum_v(d(v)-3)$ quadrilateral faces. For any square $S$ at most $\sum_{v\in S}d(v)-8+1$ faces touch it. Count corners at its vertices and subtract the eight edge-sides of $S$. Each touching face still counts at least once except possibly the face bounded by $S$ itself, which occurs at most once. This leaves a disjoint square.
* In a trisum each summand has a square disjoint from the joining square by induction. Those three squares survive. Any given square uses outside vertices of at most two summands, since transitions must pass through the joining square. A square from the third summand works.

Every square in a brace is central by prescribing opposite edges. In the Heawood graph, viewed as the Fano incidences on nonzero binary triples, any three noncollinear points give a central hexagon. For a basis $a,b,c$, after removing them and their pair-lines, match $a+b+c,b+c,a+c$ respectively to the lines joining $c$ to $a+b$, $a$ to $b+c$, and $b$ to $a+c$. Match $a+b$ to the line of the three pair sums. The triples $(a,b,c)$ and $(a+b,b+c,a+b+c)$ give disjoint hexagons. Thus one cycle can avoid the marker, and in the uncut case two can be taken. This proves the lemma.

## 3. Arbitrary tight families

At a degree-two vertex merge it with its two neighbours, retaining the class of the neighbours. Each perfect matching uses one of the two internal edges, so it projects. Conversely the incidence matched at the merged vertex specifies which internal edge to use. Matching coverage and connectedness persist. The operation also preserves the Pfaffian property. For example with a degree-two column and neighbour rows $r,s$, order these rows first and the column first, then expand down that column. The new row is the signed combination $a_{r1}s-a_{s1}r$ with the first column removed. Keeping parallel incidences separate, each term is exactly the old term up to a fixed sign. Transpose for a degree-two row. One can keep just one representative of parallel edges.

A central cycle lifts to a central cycle, traversing either zero or two extra edges at the merged point according as its two incidences used the same or different neighbours. In the first case match the unused neighbour internally. Complementary matching edges lift as above. In particular, two parallel incidences before simplification constitute a central cycle of length two by matching coverage. Vertex-disjoint cycles lift disjointly.

Take a source block in §1. It cannot be a single matched pair since its columns retain at least two incidences. All degrees are at least two by matching coverage. Let $k$ count its double columns and $l$ its degree-two rows. Counting incidences gives $l\le k$ since rows have degree at most three. In fact $k+l\ge4$. Otherwise merge at degree-two vertices until none remain. No parallel pair can arise within three mergers, since its lift would have length at most eight. Each merger decreases the number of degree-two vertices by at least one (the new degree is the sum of the neighbour degrees minus two). Minimum degree stays at least two. Apply §2 at the end. The two central cycles each need at least two mergers to lift to length ten, and the mergers used are disjoint. This proves $k\ge2$.

## 4. Complete rows

For a closed tight family take a sink block instead. All rows have degree three. The block is nontrivial and all column degrees are at least two. Let $q$ count its double columns. They form a forest on triangle rows. A cycle would saturate all its incident rows in every perfect matching, contrary to matching coverage of their third incidences. Include isolated rows as one-vertex trees.

Merge all double columns along each tree. There is now one row of weight $w$ per tree, where $w$ is its number of doubles. Before simplifying parallel incidences the row degree is $3(w+1)-2w=w+3$. Every surviving column has degree at least three. As in §3, preserve parallel edges until the entire forest is merged. A central cycle of length $2a$ lifts to length
$$
 2a+2\sum_{\text{rows on the cycle}} d_{\rm tree},
$$
where each distance is in the corresponding tree between the two triangles supplying the incidences. Indeed one traverses the unique tree path and matches each remaining branch toward its attachment. Off the cycle, root each tree at its matched incidence. Hence a row with a repeated column has weight at least four, and any central square uses two rows whose distances sum to at least three.

We prove $q\ge8$. Assume $q\le7$. If there are repetitions, they all occur in a single row $z$ of weight at least four. Simplify. There is another row, since with just one tree on $r$ triangles the one remaining column would need $r+2$ incidences. Every other row has its full degree, at least three. Every degree-two column touches $z$. Repeatedly merge at any degree-two column, calling the resulting row $z$ again and simplifying. These properties persist since all new identifications involve $z$. The graph cannot shrink to a single pair. Just before losing the last other row there would be two columns, impossible for that row's degree. Connected matching coverage excludes degree one.

Thus we have two possibilities.

* With no repetitions, minimum degree is at least three, all rows have degree $3+w$, and their weights sum to at most seven.
* With repetitions, the only possible degree-two vertex is $z$. All other rows have degree $3+w$, their weights sum to at most three, and central squares avoiding $z$ still have the distance bound. They lift unchanged through the subsequent mergers.

### A brace with at most three units off the marker

Consider a minimal shore from §2 with at most three total row weight and avoiding $z$ if present. Alternatively take a whole brace with $z$ as the designated marker and at most three weight off it. Write $b$ for the marker. Every row off $b$ has full degree $3+w$ **before** projecting the shore. Only rows adjacent to $b$ can lose degree in projection. Every square off $b$ is central in the graph before projection and has row distances summing to at least three.

The brace cannot be a square, by the degree of the vertex opposite $b$. Nor can it be Heawood. If the marker is a column, the four Fano rows missing it have unchanged degree three, hence are original single triangles. Three form a hexagon on unchanged incidences, impossible by girth (no three points off a Fano line are collinear). If the marker is a row, take any noncollinear triple of the other rows, all unchanged. A trisum would give two disjoint squares off $b$, requiring weight at least six.

In the planar case at least $3+\sum_{v\ne b}(d(v)-3)$ quadrilateral faces avoid $b$ by §2, using degrees in the brace. Each such face must contain **every** positive-weight row, since it needs three units. Two distinct rows cannot occur on three distinct squares in a Pfaffian brace. Three common neighbours would give three central squares whose required edge-sign products are each $-1$, but their product is $+1$. A single square cannot bound two faces here. Thus a single row $r$ has weight three. All quadrilateral faces meet $b$ or $r$, so
$$
 d(b)+d(r)\ \ge\ f_4\ \ge\ 6+\sum_v(d(v)-3)\ \ge\ d(b)+d(r).
$$
All faces at $r$ are squares avoiding $b$. In particular $r$ is not adjacent to $b$ and has all six incidences. A three-edge tree is a star or a path. In the star every distance is at most two. In the path each internal vertex supplies one of the six incidences and has eccentricity two. A face at such an incidence cannot achieve distance three, a contradiction.

### Finishing the count

With repetitions, a nontrivial tight cut gives a minimal shore away from $z$, and without one the graph itself is a brace with $z$ designated. Both were just excluded. Without repetitions, if a nontrivial tight cut exists one of the two disjoint minimal shores has weight at most three. Again impossible.

It remains to consider a whole brace without repetitions. Heawood is excluded by the unchanged triangle rows as above. A trisum gives three disjoint squares requiring weight at least nine. In a planar brace, count corners on quadrilateral faces where the row distance is at least two. Every such face needs at least one such corner. A row of weight zero or one supplies none. A weight-two row has five incidences, one from the middle triangle of its path. The two corners at that incidence cannot count, leaving at most three. A row of weight $w\ge3$ supplies at most $3+w\le2w$. This gives $f_4\le2q$ against $f_4\ge6+2q$ by Euler, since the total excess over degree three is $q$ in each class.

Finally, in the sink block the sum of positive column excesses above three equals $q\ge8$. Those excesses can only increase in the entire closed family. There the row count equals the column count, so the total positive excess again equals the original double count. This transfers the numerical bound without assuming that individual doubles survive.

The argument applies to any residual triangle system with the same rank and multiplicity hypotheses. No safe cap was used on a peeled host.
