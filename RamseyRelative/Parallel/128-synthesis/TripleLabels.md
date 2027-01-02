# Tripling a label by testing maxima through an edge

Here $M(b)$ is maximum triangle-free order at independence bound $b$. Call a maximum independent set a top. The following alternative concerns the **larger** graph in [SquareComposition](SquareComposition.md). It needs no second matching edge in the smaller graph.

For an absolute $\rho>0$, sufficiently large $b$ and $2\le a\le \rho b$, either
$$
                     M(a+b)\ge M(a)+M(b)+a+2,                       \tag{1}
$$
or **every** triangle-free order extremizer $H$ at $b$ satisfies all of the following.

* For every independent $I$, the union of tops avoiding $I$ is a vertex cover. In particular for every maximal independent $I$ the complement of $I$ is covered by tops contained in that complement.
* Every nonadjacent pair has a common neighbour and occurs together in a top.
* Fix any top $I$. For each vertex outside it there is a disjoint top containing that vertex, with a perfect matching into $I$.

The proofs give a finite multiple-label criterion too. The numerical benchmark $a+1$ is from [Yang's composition theorem](https://doi.org/10.5281/zenodo.25314089). We do not establish (1) unconditionally.

## 1. Three copies

For an edge $xy$ of $H$ and independent $I$ take three independent rows
$$
                             N(x),\quad N(y),\quad I.
$$
We want any independent selection $T$ of $H$ missing $j$ rows to satisfy $|T|+j\le b+1$. This is **equivalent** to $I$ hitting every top through either endpoint.

Necessity follows because a top through $x$ already misses $N(x)$, and similarly for $y$. For sufficiency, if both neighbourhoods are missed, either endpoint can be added individually. If all three are missed, add an endpoint outside $I$. The enlarged selection still misses $I$, so is short of a top by at least one. If just one neighbourhood and $I$ are missed, say $N(x)$ and $I$, add $x$ when absent. Otherwise the selection itself is short of a top.

There is a second local rule. If $x,z$ are nonadjacent with no common neighbour, use
$$
              N(x)\cup\{z\},\qquad N(z)\cup\{x\},\qquad\{x,z\}.
$$
These rows are independent. Missing any two permits adding at least one of $x,z$, and missing all three permits adding both. This rule pays entirely by local additions.

## 2. One common selection for all triples

Take pairwise anticomplete disjoint blocks in $H$ consisting of squares, singletons, pairs under the second rule and edges $x_i y_i$ under the first rule. Each $I_i$ must avoid the vertices of all blocks other than its own. Outside the blocks the $I_i$ may overlap arbitrarily.

For $U$ independent in $H$ put
$$
 c(U)=\#\{i: U\cap\{x_i,y_i\}\ne\varnothing,\ U\cap I_i=\varnothing\}.
$$
The exact condition to pay all first-rule triples from the host alone is
$$
                             |U|+c(U)\le b\quad\text{for every }U.     \tag{2}
$$
More precisely, this is equivalent to bounding the sum of $(j_i(T)-1)_+$ by $b-|T|$ for every independent $T$, where $j_i$ counts missed rows of the first-rule triple. Necessity holds pointwise since each counted edge gives at least two misses. For sufficiency start at $T$. When both neighbourhoods are missed add an endpoint, choosing one outside $I_i$ if the third row is missed. When only one neighbourhood and the third row are missed add the corresponding endpoint if absent. The unpaid units are now counted in $c(U)$ of the resulting selection. Other insertions cannot spoil an avoidance. Thus (2) pays the balance. The local additions for the second rule, for squares and for singletons can precede these insertions, with the original missed rows of the first rule preserved.

Individual tests cannot replace (2). For example take two disjoint edges and a single extra point adjacent to one endpoint of each. This is a five-vertex path with unique top consisting of the two outer points and the middle. Use the middle singleton as both $I_i$. Both individual tests pass, but selecting the outer points gives $2+2>3$.

## 3. Composition and the obstruction

Take an induced matching of $t$ edges and $s$ isolated labels in a triangle-free graph $K$ of independence $a$. Double the endpoints using one square per edge as in SquareComposition §1. Triple $h\le s$ isolated labels with the above triples and double the remaining $s-h$ with singleton blocks. As before, lift all edges of $K$ to complete joins and connect each copy to its row in $H$. Each tripled label is nonadjacent to all other expanded labels, so its rows need only be individually independent. Triangle-freeness follows. Projection to $K$ costs at most $a$, and every copy beyond the first on a used label is paid by §2 and the square and singleton additions. Thus at cap $a+b$ the order is
$$
                       |K|+|H|+2t+s+h.                              \tag{3}
$$

For (1), take edge-minimal $K$ of order $M(a)$ and any extremizer $H$ of order $M(b)$. Deleting an edge of $K$ exposes an independent $(a+1)$-set, giving $t=1,s=a-1$ in the original graph. Use $h=1$ if either triple rule is available. Exclude the closed neighbourhoods of its two points and the set $I$ if applicable, at cost at most $2(b+1)+b$ since degrees are at most $b$. Pick a square in the remainder, then exclude its closed neighbourhood at cost at most $4(b+1)$. Both remainders retain at least half of $H$ for large $b$. By [SquareComposition §2](SquareComposition.md) the square exists and there are $a-2$ independent points left for sufficiently small $\rho$. All rows use full neighbourhoods in $H$.

If (1) fails, the first rule is unavailable on every edge. That is exactly the vertex-cover conclusion. Every vertex off a maximal independent set has a neighbour in it, so the cover includes the entire complement. For a nonedge $xz$, the second rule forces a common neighbour $y$. Apply the cover conclusion to $I=N(z)$ and edge $xy$. Since $y\in I$, a top avoiding $I$ contains $x$ and by maximality also $z$. Finally any two disjoint tops have a perfect matching between them, since a Hall shortage would improve one by replacing the neighbourhood of the deficient subset.

One can restrict the first test to maximal independent sets by extension. For example, on the graph with edges $01,04,12,23,25,36,45,56$, every independent set admits a disjoint top and every vertex occurs in a top. But the only top disjoint from $\{1,3,4\}$ is $\{0,2,6\}$, missing both ends of $25$. Thus the three-copy test succeeds even under those two simpler screens. This example is below extremal order.

## 4. Consequence at a least failing cap

Suppose $G$ is four-clique-free with safe cap $C=a+b$ and order $M(C)+e$, $e>0$, with smaller-cap comparison available. Safety forbids triangles and edges in no triangle. If deleting $Z$ leaves intrinsic safe rank at most $b$, then $|Z|\ge e+M(C)-M(b)$. Consequently a deletion at the benchmark $|Z|=e+M(a)+a+1$ forces all three conclusions above on **every** extremizer at $b$. More generally (3) raises the price to $e+M(a)+2t+s+h$ whenever its hypotheses hold on extremizers. No extremizer has been identified with the remainder.

The unresolved case includes large graphs in which every maximal independent set has its entire complement covered by disjoint-from-it tops. The simultaneous condition permits a direct check when multiple edge tests succeed. It gives no existence proof for the first one.

[Checks](triple_labels.py) compare the two simultaneous criteria directly and test the local additions, the five-vertex obstruction and the seven-vertex control.
