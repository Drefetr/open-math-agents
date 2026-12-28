# Pooling terminal restrictions and recovering unbounded live debts

This gives a sufficient condition on the two terminal independence
profiles and a family for which it pays the entire debt of **every**
paid route. The family includes genuine noncolourable hosts. The proof
uses no smaller-cap induction or numerical Ramsey values.

## 1. A recurrence from both traces

Write $F$ for the terminal remainder, $d=k+1=n-|F|$ for the debt and
$H_0,H_1$ for the two triangle-free sides, each containing the ambient
bare edges in $F$. The independent subsets of either are ambient-safe.
For $U\subseteq F$ retain the trace rank

$$
 b_\sigma(U)=\max\{|J\cap U|:J\text{ independent in }H_\sigma\}
             =\alpha(H_\sigma[U]).
$$

Taking just maximal independent sets in this definition gives the same
rank, since every independent set extends to a maximal one.

We use Construction 1 and Theorem 2 of [Xu, Xie and Radziszowski,
*A Constructive Approach for the Lower Bounds on the Ramsey Numbers
R(s,t)*](https://doi.org/10.1002/jgt.20038). Here is the precise version
needed. Two disjoint triangle-free blocks of independence numbers
$a\le b$ give a triangle-free graph of order the sum of their orders
plus $a$, with independence number exactly $a+b$.

Choose maximum independent sets in the two blocks, labelling the first
$x_1,\ldots,x_a$ and the first $a$ vertices of the second
$y_1,\ldots,y_a$. Add the matching $x_i y_i$ and independent new vertices
$z_i$ adjacent to $N(x_i)\cup N(y_i)$ using the **original** open
neighbourhoods. A matching creates no triangle between old blocks. The
neighbourhood of each new vertex is independent because the original
neighbourhoods are independent and contain no anchors. In any independent
set containing $z_i$, at least one of $x_i,y_i$ is unused, and neither
has an original neighbour in that set. Refill each selected $z_i$ with
an unused endpoint of its pair. These choices are distinct and independent
in the original disjoint union, proving the upper bound. All $z_i$
together with the chosen maximum set of the second block attain equality.
If only a budget $c\ge a$ is specified for a block, taking its disjoint
union with $c-a$ copies of $K_2$ makes its independence number exactly
$c$ and adds $2(c-a)$ vertices.

Let $D(0)=0$ and for $c\ge1$ put

$$
\begin{aligned}
 B(c)&=\max_{\sigma,U:\, b_\sigma(U)\le c}
       \bigl(|U|+2(c-b_\sigma(U))\bigr),\\
 D(c)&=\max\left( B(c),\ D(c-1)+2,\
    \max_{1\le i\le\lfloor c/2\rfloor}\bigl(D(i)+D(c-i)+i\bigr)\right).
\end{aligned}
$$

Omit an empty inner maximum. Empty $U$ gives $2c$. Induction using the
two operations produces an actual triangle-free graph of order $D(c)$
with independence number $c$. In particular

$$
                    d\le D(C)-|F| \quad\Longrightarrow\quad n\le M_3(C).
$$

The copies of restrictions in different leaves may overlap in the
original $F$, even coincide. We use fresh labels, trim any surplus by
induced restriction, and relabel. This freedom to rewire is essential.
There is no assertion that a comparison graph is a subgraph of the host
or that all its independent sets are safe in the host.

### A two-trace test with overlap

For restrictions $U,V$ of the two sides of ranks $a,b$ with
$a+b\le C$, the merge and padding already pay the entire debt if

$$
 |U\cap V|-|F\setminus(U\cup V)|+\min(a,b)+2(C-a-b)\ge d .
$$

Indeed $|U|+|V|=|F|+|U\cap V|-|F\setminus(U\cup V)|$. For example
if two restrictions covering the remainder meet their rank budgets,
every repeated vertex and every matching anchor counts for one
deletion. The repeated vertex is copied under a new label. The two
ranks use the actual signs and may come from the same sign as well.
A counterexample must violate this test for **every** eligible pair.
Padding the individual blocks before merging can improve the test.

### Balanced merging

Let $P(r)=\sum_{0\le j<r}\operatorname{popcount}(j)$, where popcount
counts ones in binary. Grouping even and odd indices gives

$$
 P(r)=P(\lfloor r/2\rfloor)+P(\lceil r/2\rceil)+\lfloor r/2\rfloor.
$$

Consequently $r$ leaves of budget $s$ each, merged by recursively
splitting their number as equally as possible, gain $sP(r)$ vertices.
For arbitrary signed restrictions $U_j,\sigma_j$ with
$b_j=b_{\sigma_j}(U_j)\le s$ and $rs\le C$, padding first each leaf
and then the root gives the transferable bound

$$
 D(C)\ \ge\ \sum_{j=1}^r |U_j|+2\left(C-\sum_{j=1}^r b_j\right)+sP(r).
 \tag{1}
$$

For $r=2$ the gain from the merge alone is $s$, including $s=2$.
For $r\ge2$, $P(r)\ge r-1$, and $P(2^m)=m2^{m-1}$ for $m\ge1$.
Monotonicity between consecutive powers shows $P(r)/r\to\infty$.

## 2. Genuine live routes in independent blowups

Let $R$ be any K₄-free edge-Ramsey graph for $(3,3)$, with order $h$
and safe number $s=S(R)\ge2$ (the endpoints of a marked edge are safe).
Such seeds exist by Folkman's theorem, see the [historical overview by
Lange, Radziszowski and Xu](https://arxiv.org/abs/1207.3750). Replace each $v$ by an
independent fibre of $m_v\ge1$ twins, making the bipartite graph between
fibres complete exactly on base edges. Denote this blowup by $G$.
Projection preserves cliques and maps the marked and bare edges exactly
to the corresponding edges of $R$, because a third vertex of a triangle
must be in a distinct fibre. Thus $G$ is K₄-free, and a set is safe
precisely when its projected support is safe in $R$. In particular

$$
  n=\sum_v m_v,\qquad S(G)=\max_{J\text{ safe in }R}\sum_{v\in J}m_v .
$$

At **any** stage with nonempty fibre support $A$, the remaining marked
graph is colourable exactly when $R[A]$ admits an edge two-colouring
without a monochromatic triangle. One direction restricts to a transversal
and arbitrarily colours any missing bare edges. The other lifts the
colouring by projection. Ambient marked edges losing their last triangle
do not affect the equivalence.

Take a paid route from the whole host ending in a good colouring, as in
[Trace19.lean](../../Cap19Research/AdaptiveClosure/lean/Trace19.lean).
The last deletion must empty a fibre since it changes colourability.
Write $A$ for the final support and $a=|A|$. The preceding support
has order $a+1$ and is itself K₄-free edge-Ramsey. Thus $a\ge19$
by the [intrinsic witness bound](../../Cap19Research/AdaptiveClosure/lean/Intrinsic20.lean).
Each transversal $U$ of the surviving fibres has order $a$. For **either**
side, $b_\sigma(U)\le s$ since every independent set there is ambient-safe
and projects injectively. The terminal colouring need not respect twins.

**Uniform multiplicities.** Suppose $m_v=t$ for all $v$, so $C=ts$
is the exact cap. Choose $t$ transversals covering $F$ by listing each
fibre's survivors once and repeating representatives to fill out the
list to length $t$. Choose the sign of each transversal independently.
Then

$$
 d=(ta-|F|)+t(h-a).
$$

Copying the layers already pays the first term. By (1) the entire debt
is recovered whenever

$$
              t(h-a)\le sP(t)+2\sum_{j=1}^t(s-b_j). \tag{2}
$$

In particular **all routes and all terminal colourings succeed** under
either of the following hypotheses.

* $R$ is vertex-minimal edge-Ramsey and $t\ge2$. The first empty fibre
  gives a proper induced subgraph, hence colourability, so $a=h-1$.
  Now $sP(t)\ge2(t-1)\ge t$.
* $R$ is arbitrary and $sP(t)\ge t(h-19)$. This holds for every
  sufficiently large $t$ with $R$ fixed.

**Checking actual selections.** Choose a vertex-minimal seed and then
minimise its edges while preserving the Ramsey property. This preserves
vertex minimality and removes all bare edges. While every fibre is
nonempty, every survivor is live. Choose a transversal through it.
The transversal is a copy of the edge-minimal Ramsey seed, hence a
witness using every base vertex. All of its edges are ambient marked.
Take a maximum-degree base vertex $v$ with degree $\Delta$ and erase its
$t$ copies in succession. Each remaining copy of $v$ keeps live marked
degree $q=t\Delta$, and all other degrees are at most $t\Delta$.
With zero bare degrees the preliminary peak
$3(q-8)-2(C-8)$ and payment $2q$ are both maximised there. For the
first $t-1$ choices the first trial cannot terminate since no single
deletion empties a fibre. Taking a copy of $v$ at the preliminary
choice is therefore allowed. At the last choice the payment maximiser
in that fibre succeeds on the first trial. This realises the first
branch of `StopRule`, with $k=t-1$, $d=t$ and total payment $2t^2\Delta$.
The proof of (2) also covers other tie choices, including longer routes.

**Nonuniform multiplicities.** For any $r\ge1$ with $rs\le C$,
repeating a single transversal in (1) suffices whenever

$$
                  n\le ra+sP(r)+2(C-rs). \tag{3}
$$

For a vertex-minimal seed let $t=\min_v m_v$. Since $ts\le C$ and
$a=h-1$, (3) with $r=t$ reads

$$
      \sum_v(m_v-t)\le sP(t)-t+2(C-ts).
$$

This even covers doubling just one vertex belonging to a maximum safe
set, since $C=s+1$ then. These are sufficient conditions. For the
unblown vertex-minimal seed at its exact cap, (3) with $r=1$ misses one
vertex. A better trace or a different construction is needed in general.
In a smaller-cap induction a uniform blowup with $t\ge2$ would already
admit $t$ disjoint copies of the base comparison. The point here is a
direct comparison from the actual terminal pair for unbounded live
debts, with no induction hypothesis.

## 3. Several interacting minimal witnesses

There is another live family without a multiplicity hypothesis. Suppose
the induced subgraphs $R_i$ on $V_i$ for $1\le i\le r$, $r\ge2$,
cover the vertices of a K₄-free host. Each is vertex-minimal edge-Ramsey.
Require every triangle of the host to lie in a cell $V_i$ and require
the cells to be edge-disjoint. They may share vertices. Edges outside
the cells are bare. The marked edges split into disjoint sets by cell,
and the triangle constraints of the colouring problem split with them.
Consequently every minimal noncolourable witness is in one cell. Until
the first deletion there it needs the entire cell by vertex minimality,
and after that deletion the cell is colourable. Thus **each live choice
hits at least one previously untouched cell**, and $d\le r$.

Let $U_i=F\cap V_i$. If there are budgets $s_i\ge2$ with
$\sum_i s_i\le C$ and $\min_\sigma b_\sigma(U_i)\le s_i$ for each
cell, the whole debt is recovered. The sum of the restriction orders is
at least $|F|$, even if survivors occur in several cells. Pad the chosen
restrictions and merge them successively. The $i$th merge adds
$\min(s_1+\cdots+s_{i-1},s_i)\ge2$ vertices. Hence the total gain
is at least $2(r-1)\ge r\ge d$.

In particular one may take $s_i=S(R_i)$ when $\sum_i S(R_i)\le C$.
Indeed inside a cell the ambient bare edges agree with its own, since
the triangle condition and edge-disjointness forbid any extra triangle
on its edges. The projection of a side-independent set to the cell by
intersection is therefore safe there.

For connected examples with **exactly** $d=r$ on every route, take
disjoint vertex-minimal seeds, choose a port outside one maximum safe
set in each seed, and join the ports along any tree. These new edges
are bare. The chosen safe sets combine to attain $C=\sum_i S(R_i)$,
and no choice hits two cells. Thus the conclusion applies at the
actual cap with arbitrarily many deletions, without any common base
or uniformity requirement on the seeds.

## 4. A strict gain from pooling

Run `python3 -B RamseyRelative/Traces/live.py` from the repository root.
The script checks the matching construction on pairs of small triangle-free
graphs, the balanced merge identity through 4096 layers and the following
two-side example. It uses only integer operations and the Python standard
library.

The explicitly generated order-24 K₄-free graph has safe number 14.
Delete vertex 23 and use the displayed red and blue edge sets in the script,
putting ambient bare edges on both sides. Vertices 21 and 22 are isolated.
Omitting these isolates in computing $B(c)$ has no effect, since taking
one uses a unit of budget for a single vertex, while padding gives two.
The remaining 21 vertices give the following maximum restriction orders
for exact trace rank, by enumeration of all $2^{21}$ subsets on each side.

| Rank | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Red | 0 | 2 | 5 | 8 | 13 | 15 | 17 | 19 | 21 |
| Blue | 0 | 2 | 5 | 8 | 12 | 16 | 21 | — | — |

The recurrence at $c=14$ gives 56 with red alone, 55 with blue alone
and **57** when pooled. Merge two red 13-vertex restrictions of rank 4,
giving 30 vertices at rank 8. Merging with the blue 21-vertex restriction
of rank 6 yields $30+21+6=57$. The script builds this graph and checks
triangle-freeness and independence number 14 directly.

This control measures strict gain *within this recurrence*. Both single
pools already cover the original order. The host is colourable, as the
two spokes at 23 may be coloured red and the edge between their endpoints
is blue. The genuine live family in Section 2 has a separate analytic
proof. There is no conclusion here that a mixture of the two sides is
necessary on any live instance.
