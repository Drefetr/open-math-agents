# Verification of 106

## Reproduction

Use Python 3.11 or newer and GCC with C++17 and unsigned 128-bit integers. For Lean use release 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with its bundled `leanchecker`. No mathlib or staged history is required.

~~~bash
cd RamseyRelative/Parallel/106-unequal
bash replay.sh --lean
~~~

Omit `--lean` for the finite proofs alone. The script builds in a fresh temporary directory and requires completed searches. No solver or precomputed optimum is assumed.

## Graph inputs and independence proofs

Each graph is used as an order lower bound at the specified cap. No extremality is assumed. In the order recurrence and the proof by contradiction take fresh extremizers as specified in the [paper](README.md).

**Order 60.** [Nagda, Raghavan and Thakurta](https://arxiv.org/abs/2603.09172), [original data](https://github.com/google-research/google-research/tree/b58316bfe718ba898b4a6f332624186b17140061/ramsey_number_bounds/improved_bounds), file `R(3, 13) >= 61.txt`, blob `679cfa6be993281e74844c2e0fd82d9b2e1cfd0d`. All 3,600 bits of [graph60.txt](graph60.txt) agree with that file after removing separators. The [repository display](https://www.ramseygraphs.org/graph/3-13-60-1) gives the same matrix.

* [check.py](check.py) tests looplessness, symmetry and triangle freedom. It excludes an independent 13-set and tests all 56 induced bounds (2) for $1\le h\le7$. Group the remaining candidates into cliques and try each possible last chosen vertex in reverse order. An independent $k$-set cannot end in the first $k-1$ cliques. Each branch deletes all later candidates and all neighbours of the chosen point.
* [outputs.py](outputs.py) separately generates sets by successive least elements and excludes size 13. For (2) it enumerates independent subsets of the allowed exterior, counting **all** offered endpoints that can be added to each. These endpoints are mutually nonadjacent. At $h=7$ there are 265,034 exterior selections over fourteen tests, of which 5,300 attain ten with all available offers. The seven first ends with the five anchors attain twelve on the input.
* The same control checks 209 independent site masks on two copies, with size counts $1,12,48,80,56,12$ and four cases needing a right return for each triple type and direction. It builds 63 outputs using two copies of the graph, at all seven widths and every matching length. It checks triangle freedom, the ten sets of 86, exact exposed and special rows, anchors and new trace extensions. The caps of these outputs use the general proof in §2.

**Larger orders.** The six lines of [graphs.txt](graphs.txt) give $n,r,b,\lambda,t$ followed by a set of generators $S$. Here $b$ is a layer size local to the encoding. Label $(i,j)$ by $i+bj$ with $0\le i<b,\ 0\le j<h=n/b$. The product is

$$
 (i,j)(a,k)=\big((i+\lambda^j a+t\lfloor(j+k)/h\rfloor)\bmod b,\ (j+k)\bmod h\big).
$$

Join $x$ to each $xs$ for $s\in S$. All group and symmetry properties needed for pruning are checked directly. These are the sources of the generators. Only the compact local encoding enters verification.

| $n$ | $r$ | Construction source |
|---:|---:|---|
| 159 | 24 | [Coniglio et al., circulant, complement of the listed graph](https://github.com/fabiofurini/ramsey-number-lower-bounds/blob/d58558eb22b34cb6d02f7ae2bdae9433693df29a/lower-bounds/certificates/R_3_25_graphSize_159.clq) |
| 176 | 26 | [jamesal1, relabelled](https://github.com/jamesal1/ramsey_records/blob/0e5eb44fea6a54158631ba7ba2dcdd4d70550064/graphs/K3_K27_n176.g6) |
| 193 | 28 | [Coniglio et al., circulant, complement of the listed graph](https://github.com/fabiofurini/ramsey-number-lower-bounds/blob/d58558eb22b34cb6d02f7ae2bdae9433693df29a/lower-bounds/certificates/R_3_29_graphSize_193.clq) |
| 200 | 29 | [jamesal1, relabelled](https://github.com/jamesal1/ramsey_records/blob/0e5eb44fea6a54158631ba7ba2dcdd4d70550064/graphs/K3_K30_n200.g6) |
| 210 | 30 | [jamesal1, relabelled](https://github.com/jamesal1/ramsey_records/blob/0e5eb44fea6a54158631ba7ba2dcdd4d70550064/graphs/K3_K31_n210.g6) |
| 220 | 31 | [jamesal1, relabelled](https://github.com/jamesal1/ramsey_records/blob/0e5eb44fea6a54158631ba7ba2dcdd4d70550064/graphs/K3_K32_n220.g6) |

Both checkers first establish simplicity, triangle freedom and the symmetries. They then maintain a graph of forbidden pairs, initially just the edges. Suppose no independent $(r+1)$-set contains $0,d$ in the current graph. By translation none can contain any translate of that pair. Forbid the entire orbit, preserving every possible target set and all translations. Repeat until every pair is forbidden. Only the initial graph needs to be triangle-free. The independence number is also at least $r$ by a neighbourhood of size $r$.

1. [differences.cpp](differences.cpp) computes $D(x,y)=x^{-1}y$ by solving the product equation. It checks that each row permutes the vertices, $D(x,x)=0$, and $D(D(x,y),D(x,z))=D(y,z)$. Thus these permutations preserve both adjacency and all subsequently forbidden differences. Choose a nonedge $0,d$ with the fewest common allowed candidates. In these candidates exclude an independent $(r-1)$-set by the last-member method, using greedy cliques of size at most two.
2. [products.cpp](products.cpp) multiplies forward and checks the table, associativity, row permutations and action on edges. The permutation $x\mapsto ix$ takes $0,d$ to $i,id$. These orbits remain invariant under every left translation. Take $d$ in increasing order. Try including and excluding a maximum-degree candidate. Isolates and leaves can always be included in some maximum set, exchanging a leaf's neighbour if needed. A greedy pairing of adjacent candidates gives an upper bound of one per pair plus the singles.

Both programs split larger lists by ordinary include/exclude until they fit in 128 bits. Both finished with $67,110,82,85,91,94$ pair orbits in table order.

## Elementary upper bounds

We include the degree calculation used in §§4–5 to avoid assuming tabulated Ramsey upper bounds. Let $e_r(n)$ be a computed lower bound on the edges of a triangle-free graph of order $n$ and independence at most $r$. Start with just $e_0(0)=0$. Always include order zero. For each new rank, process increasing orders until the first impossibility, after which heredity rules out all larger orders.

At vertex $v$ of degree $d$, the complement of its closed neighbourhood has cap $r-1$. The degree must belong to $[0,\min(n-1,r)]$ with $n-1-d$ present in the preceding row. Exactly $\sum_{u\sim v}d(u)$ edges are lost, since $N(v)$ is independent. For $m$ edges, summing over $v$ gives
$$
 \sum_v H(d(v))\le nm,\qquad H(d)=d^2+e_{r-1}(n-1-d).
$$

* [degree_dp.py](degree_dp.py) minimizes the total cost $H$ of $n$ allowed degrees at each sum $2m$, retaining the least $m$ passing the inequality. No graphicality assumption enters. For efficiency the convolution uses binary powering. When the two increment lists are sorted, the cheapest $k$ increments form prefixes of the two lists of total length $k$, by ordering ties within each list. Otherwise the code enumerates every split.
* [envelope.py](envelope.py) uses instead $g(d)=2H(d)-nd$. Every admissible distribution has $\sum g\le0$. If no allowed degree exists or all $g>0$, the order is impossible. For every nonnegative rational $t$, $2m/n\ge\min_d(d+t g(d))$. Take the best bound tested at zero and all nonnegative line intersections, rounding the resulting edge bound up. Every tested value is individually valid.

Both give the following order ceilings at ranks 1 through 18.

~~~text
2 5 8 13 18 23 29 36 44 52 60 69 79 89 100 111 122 134
~~~

## Rank arithmetic

[check.py](check.py) splits each target rank in increasing order and checks the necessary inequalities directly. [envelope.py](envelope.py) propagates all lower bounds forward from each larger child. It solves the two inequalities (7) and $2D-6b\le3(a+c)$ for $D$ at each ordered pair $a,c$, then takes the largest resulting bound $D_*$. An empty sum gives no restriction and one may use $6b$ instead. It uses $44+D_*$ in the first case of (5). In the second, for each $s=15,\ldots,b-3$ solve (8) for $D$ to give $D_s$. Use $2s+\min(D_*,D_s)$. The largest of these bounds and $5b$ is the ceiling $U_b$ in the absence of an exposure. This independent projection gives positive margins at all 93 middle ranks. Both programs also verify the 31 starting comparisons for the infinite tail.

## Lean scope and provenance

[Rank106.lean](Rank106.lean) imports only Init. It proves the private-representative and nesting facts, the 31-step propagation, the large-rank residual inequality, the rank bridge conditional on its graph and finite inputs, the strict-cut arithmetic and both four-piece deductions. The graph constructions, private-row counting proof and finite graph and integer tests are outside Lean. The eight dependency reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The replay treats warnings as errors and runs individual and fresh kernel checks.

The refreshed source `research/rr-94-synthesis` matched the [requested base](https://github.com/Drefetr/open-math-agents/commit/87c8681278f2e15bf684953322c1deff75651eba), tree `05d868069cad3235d1ec9783d77e9770db1e0292`. Direct GitHub Git transport failed. The isolated checkout used that exact object from a local Git cache, and the GitHub connector supplied remote checks and the separate pinned studies. The assignment branch was absent on inspection. The references in the paper pin 59, 65, 83, 86 and 89. The source was unchanged on a separate pre-publication refresh. All changes belong to `RamseyRelative/Parallel/106-unequal/`. No other Round 8 work enters the proof.

## Extension to the sixteen-cut

The continuation starts at [8c24393](https://github.com/Drefetr/open-math-agents/commit/8c24393ff6d3b99857a696c40ca770e286e35464), the direct child of the requested synthesis base. A separate refresh still gave `87c8681278f2e15bf684953322c1deff75651eba` on the source branch. [Sixteen §§1–4](Sixteen.md) give the new tables, proof, and two verification routes. The same replay command includes both path checks, the strengthened rank tests, and [Sixteen.lean](Sixteen.lean). Its four dependency reports again use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The graph-level assumptions of the Lean bridge remain explicit.

### A small-rank edge bound for the rank-thirteen alternative

For the last restriction on the partner in [Sixteen §5](Sixteen.md#5-comparison-and-hand-off-to-111), one can sharpen the order ceilings at ranks 16, 17, 18 to $110,121,133$. This is independent of the path-merge proof of (9). We give the details to avoid using any tabulated Ramsey upper bound.

Use the inequality of Radziszowski and Kreher, [Minimum Triangle-Free Graphs](https://combinatorialpress.com/ars-articles/volume-031-ars-articles/minimum-triangle-free-graphs/), in the following restricted form. We include a small-rank proof.

**Lemma.** A triangle-free graph of order $n$ and independence at most $r\le8$ has $m\ge6n-13r$ edges. At equality every vertex has degree at least three.

Induct on $r$, starting with the empty graph at zero. It suffices to consider nonempty connected graphs with independence exactly $r$, by lowering the budget if possible and by additivity over components. Suppose $m=6n-13r-c$ with $c\ge0$. Deleting the closed neighbourhood of a vertex $v$ of degree $d$ drops the budget by one. It deletes exactly $Z(v)=\sum_{u\sim v}d(u)$ edges, so
$$
 Z(v)\le6d-7-c.
$$
Equality here means the remaining graph attains the inductive edge bound. The minimum degree is at least two.

A degree-two vertex $v$ cannot have two degree-two neighbours $a,b$. They are independent. Delete $N[a]\cup N[b]$, of size at most five, with a budget drop of two. By induction the edge loss is at most $6\cdot5-26=4$. If their other neighbours coincide the deletion size is only four, already impossible. Otherwise the two other neighbours have at least one more incident edge between them or to the rest, besides the four edges at $a,b$. This is also impossible. Hence $Z(v)\le5-c$ forces neighbour degrees two and three, $c=0$ and tightness after deleting $N[v]$. The degree-two neighbour has a further neighbour of degree three, by the same degree argument. It survives the deletion and loses at least one edge, contradicting the equality clause at lower rank. This proves the minimum-degree claim for all $c\ge0$.

Assume now $c\ge1$. A degree-three vertex sees degrees $3,3,3$ or $3,3,4$. The latter gives tightness on deletion. But a degree-three neighbour has another degree-three neighbour beyond $N[v]$, by the same bound on $Z$. This again contradicts tightness. Thus if there is a degree-three vertex, connectedness makes the graph cubic. A deletion then has $Z(v)=9$ and cannot be tight since some surviving degree drops to two. Hence $c=1$, so $9n=26r+2$. This gives $r\equiv2\pmod9$, forcing $r=2,n=6$, contrary to $M(2)\le5$.

Otherwise the minimum degree $\delta$ satisfies $\delta^2\le6\delta-8$, so $\delta=4$. Every vertex of degree four has only degree-four neighbours. The graph is 4-regular, $c=1$, and $4n=13r+1$. All closed-neighbourhood deletions are tight. Hence no four-cycle exists, as its opposite vertex would retain degree at most two. The congruence gives $(r,n)=(3,10)$ or $(7,23)$, and $M(3)\le8$ excludes the former.

In the latter graph take any two-edge path $x,v,y$. The union of the open neighbourhoods of $x,y$ has seven vertices and the closed union has nine. If there are $t$ edges in the open union, deleting the closed union leaves $46-28+t=18+t$ edges on fourteen vertices of cap five. By induction this is at least 19. Equality would require minimum degree three, hence at least 21 edges. Thus $t\ge2$, and $t$ counts exactly the pentagons through the path.

For any $v$ let $T$ be its twelve distance-two points and $U$ the other six beyond $N[v]\cup T$. The edge count $e(T)$ is the number of pentagons through $v$, at least $2\binom42=12$. Counting degrees gives $e(T,U)=36-2e(T)$ and $e(U)=e(T)-6$. A graph on six vertices without triangles or four-cycles has at most six edges. Indeed a shortest cycle has length five or six and is chordless, and a sixth point outside a pentagon has at most one neighbour on it. So $e(T)=12$ for every $v$, contradicting $5\nmid23\cdot12$. This completes the induction.

For the strengthened run [degree_dp.py](degree_dp.py) takes the maximum with $6n-13r$ at each entry through rank eight. In a separate run [envelope.py](envelope.py) inserts just the two bounds at rank eight and orders 25 and 26, respectively 46 and 52. Both give the three claimed ceilings. The old runs without these extra inequalities are retained.
