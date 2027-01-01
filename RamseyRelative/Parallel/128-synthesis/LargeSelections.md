# Adding bare contacts against the large selections only

[IncompleteContacts](IncompleteContacts.md) bounds a matching on
**every** safe selection. This can lose the whole desired drop.
Here we dispense with the cell partition and the template. The
new edges may even be sampled from a clique. We account for the
triangles with one, two and three new edges in one distribution.

At first-failure order there is a common probability distribution
on actual large safe selections controlling every weighting in
a convex region. In the other direction we get an existence test
for a smaller-cap graph. Section 4 separates this test from
uniform matching control and all affordable further vertex deletions
through the full label depth at one fixed opening.

## 1. A simultaneous hitting theorem

Let $R$ be a four-clique-free graph. Safe sets avoid triangles
and edges in no triangle. Take any list $E$ of nonedges having
no common neighbour in $R$. Put

* $P_e=\{f\in E:\ e,f$ together with an old edge form a triangle$\}$,
* $T_e=\{\{f,g\}\subset E:\ e,f,g$ form a triangle$\}$.

An admissible installation takes no conflicting pair and no such
triple. Thus all added edges are bare, all old edge statuses are
unchanged and there is no new four-clique. A selection in the
output is safe exactly when it was safe in $R$ and contains no
installed pair.

For each $e$ choose $0\le p_e<1$. Define
$$
 c_e=\prod_{f\in P_e}(1-p_f)
       \prod_{\{f,g\}\in T_e}(1-p_fp_g),\qquad
 b_e=\log\left(1+\frac{p_e c_e}{1-p_e}\right).
$$
Write $E(X)$ for the candidates internal to $X$. Take any family
$\mathcal X$ of vertex sets. There is one admissible installation
hitting every member if
$$
             \boxed{\quad \sum_{X\in\mathcal X}
               \exp\left(-\sum_{e\in E(X)}b_e\right)<1 .\quad}       \tag{1}
$$
Only the family to be hit must be specified in advance. It may
consist of small subsets, provided every dangerous selection
contains at least one of them.

**Proof.** Start with independent edge indicators of means $p_e$
and condition on admissibility. This event has positive probability.
Expose a list of candidates and suppose all those tested so far
are absent. For the next edge $e$ consider the product measure on
the other still untested edges, with earlier absences fixed.
Let $A$ be satisfaction of all constraints not using $e$ and
$B$ the absence of every obstruction to switching $e$ on.
Both are decreasing. In a product measure two decreasing events
are positively correlated. Indeed condition on the last bit and
apply induction within both slices. The remaining covariance of
the conditional means is nonnegative since both decrease with the
bit. Iteration also bounds a simultaneous intersection below by
the product of its probabilities.

Consequently $\Pr(B\mid A)\ge\Pr(B)\ge c_e$, even if many
triangles share the same other sides. The conditional probability
that $e$ is absent under admissibility is
$$
             \frac{1-p_e}{1-p_e+p_e\Pr(B\mid A)}\le e^{-b_e}.
$$
Multiply along the list $E(X)$ and sum the miss probabilities.
This proves (1) without independence of the conditional choices
or of the selections.

For an easy uniform test take $L=\max|P_e|$, $T=\max|T_e|$,
using zero on the empty list, and put
$p=1/(4(1+L+\sqrt T))$. A union bound gives
$c_e\ge 1-Lp-Tp^2\ge1/2$ (or use the product inequality).
Hence $b_e\ge p/2$ by $-\log(1-x)\ge x$. For a nonempty family
it is sufficient that
$$
              \min_X |E(X)|>8(1+L+\sqrt T)\log|\mathcal X|.        \tag{2}
$$
The loads involve the chosen list, not the degrees of all
potential additions in the graph.

## 2. Ramsey comparison and the size filter

Let $G$ have order $n$ at safe cap $C$. Suppose a cleared graph
$H$ of order $n-k$ has independent labels $I$ with positive
integer weights $w_i$ satisfying
$$
            |S-I|+\sum_{i\in S\cap I}w_i\le C-a
             \qquad(S\text{ safe in }H).
$$
This includes $H=G$, $a=k=0$ and unit weights. Write $m=|I|$,
$B=\sum_i w_i$ and $R=H-(I\cup Z)$ with any additional exterior
deletion $Z$. Fix $1\le D\le C$ and $l=C-D+1$.
It suffices to hit every safe $l$-set of $R$. Each such set
$S$ satisfies
$$
                    \nu(S)\ge a+B-D+1,                            \tag{3}
$$
where $\nu$ is the capacitated matching to the label rows of
[IncompleteContacts §1](IncompleteContacts.md). Indeed that note
gives $|S|\le C-a-B+\nu(S)$ before additions. So one can also
take a matched subset of each such $S$, identifying repeated
subsets. Small selections with even larger matchings impose
no condition unless used as witnesses inside a large one.

With this coverage (1) gives a graph of rank at most $C-D$ at
loss $k+m+|Z|$. Put $M(j)$ equal to maximum triangle-free order
at independence at most $j$, $M(0)=0$, and
$\Delta_D(C)=M(C)-M(C-D)$. At a least failing cap with $n>M(C)$
a loss strictly below $n-M(C-D)$ contradicts smaller-cap comparison.
In particular a loss at most $\Delta_D(C)$ suffices there.
A loss strictly below $\Delta_D(C)$ improves the order relative
to the Ramsey benchmark even on a below-order input.

### Paying for common neighbours after sampling

The following version works even at diameter two. Take **arbitrary
nonedges** for $E$ with $W_e$ the full set of common neighbours
of the endpoints in $R$. Use exactly the pair and triple constraints
above, deferring triangles with just one new edge. For each
$X\in\mathcal X$ put
$$
              A_X=E(X)\cup\{e:W_e\cap X\ne\varnothing\}.
$$
Sample conditionally as before. Delete the union of $W_e$ for
all sampled edges, even when an endpoint is also deleted. Install
the surviving sampled edges. Finally delete one point of each
$X$ for which no edge of $A_X$ was sampled. The additional
physical bill can be at most
$$
 \left\lfloor
     \sum_{v\in R}\left(1-\prod_{e:v\in W_e}(1-p_e)\right)
      +\sum_{X\in\mathcal X}\exp\left(-\sum_{e\in A_X} b_e\right)
 \right\rfloor .                                                   \tag{6}
$$
Indeed the event that $v$ is paid in the first step is increasing,
so conditioning on admissibility can only decrease its probability
by the same product-measure correlation argument. The second
charge uses the miss estimate on the whole list $A_X$.
Average and round down. All new edges are now bare. No old bare
edge gains a tip, no surviving old triangle is lost, and each $X$
is hit by a vertex deletion or an internal bare edge. If $X$
survives intact, any sampled edge internal to it survived too.
The size filter therefore still works with the bill added to
$k+m+|Z|$. In particular a tip shared across many candidate
edges may both pay once and eliminate many demands.

## 3. A single distribution at first failure

Consider **any** four-clique-free remainder $R$ of order greater
than $M(C-D)$ at that first cap, including those above. Let
$\mathcal S$ be its safe $l$-sets. For every candidate list $E$
there is a single distribution $\mu$ on $\mathcal S$ such that
$$
          \sum_{e\in E}p_e\,\Pr_{S\sim\mu}(e\subseteq S)
                       \le 2\,\mathcal H(\mu)                     \tag{4}
$$
simultaneously for all $0\le p_e\le1/2$ satisfying
$$
      \sum_{f\in P_e}p_f+
        \tfrac12\sum_{\{f,g\}\in T_e}(p_f^2+p_g^2)\le\tfrac12
                    \qquad(e\in E).                              \tag{5}
$$
Here $\mathcal H$ is entropy with natural logarithms. In
particular, using unit label weights and $D=1$, any deletion of
at most $\Delta_1(C)$ vertices in a first failure leaves such
a distribution on actual maxima. There is no assertion of a common
distribution across different remainders.

**Proof.** The feasible region is compact and convex. By (5)
and $2p_fp_g\le p_f^2+p_g^2$, $c_e\ge1/2$ and $b_e\ge p_e/2$.
Minimize
$$
   F(p)=\log\sum_{S\in\mathcal S}
                    \exp\left(-\tfrac12\sum_{e\in E(S)}p_e\right)
$$
over the region. Its minimum at $p^*$ is nonnegative by (1)
and smaller-cap comparison. Normalize the summands there to
obtain $\mu$. Differentiating along each feasible segment
from $p^*$ gives
$\sum_e(p_e-p_e^*)\Pr_\mu(e\subseteq S)\le0$.
Finally $\mathcal H(\mu)=F(p^*)+\tfrac12\sum_e p_e^*
\Pr_\mu(e\subseteq S)$ proves (4).

For example if every such selection contains $u$ candidates,
(2) forces at least $\exp(u/(8(1+L+\sqrt T)))$ selections.
The extra feature of (4) is that concentrations on different
parts of the candidate list can be tested against the **same**
law. Constraints (5) apply even at zero coordinates. They are
a sufficient convex restriction, not the whole of (1).

There is also a common law when tips must be paid. Write
$r=|R|-M(C-D)>0$. Use arbitrary nonedges and impose in addition
$\sum_e |W_e|p_e\le u$ for a fixed $0\le u<r$.
Then one law on $\mathcal S$ satisfies simultaneously
$$
          \sum_e p_e\,\Pr_\mu(e\in A_S)
            \le 2\big(\mathcal H(\mu)-\log(r-u)\big).              \tag{7}
$$
Indeed the first sum in (6) is at most $u$. Since the additional
bill must be at least $r$, the exponential sum using $p_e/2$
instead of $b_e$ is at least $r-u$. Repeat the minimization
with $A_S$ replacing $E(S)$ and minimum at least $\log(r-u)$.
This convex version gives up some of the sharing in (6).

## 4. A full drop with no possible uniform matching certificate

Fix $m\ge2$. Take $m$ disjoint odd cycles of length $6b+3$,
for sufficiently large $b$ with $3bm>M(m)$. In each mark out
three runs of $b$ contact vertices. The cyclic gaps in edges
between successive contacts are two within a run and three at
each of the three transitions. Add $m$ independent labels, each
joined to **all** contacts. These edges are bare and compulsory
in every row. The graph is triangle-free.

Each cycle has rank $3b+1$. Avoiding its contacts gives rank
$3b$ since each gap contributes one. Hence the combined rank
is $m(3b+1)$, attained both without labels and with all labels.
There is no positive extra label credit on this tight input.

**After removing the labels**, every admissible installation
anywhere on the remaining graph leaves an independent set of
$m$ contacts. Indeed the graph on $3bm$ contacts remains
triangle-free and has order greater than $M(m)$. That set has
matching size $m$ under every allowed row choice. Uniform
matching control cannot certify even one unit of the label drop.

Nevertheless we can recover **all $m$ units**. The maximum independent sets
of the cycle have exactly one gap of three between consecutive
selected vertices, all other gaps being two. Equivalently the
selection alternates except at one edge with both ends missed.
It therefore takes at least one complete run. Indeed if the
exceptional edge is inside a run, the other two runs alternate
with a clean odd transition between them. If in a transition,
choose a different transition and its two runs. So for $b\ge3$
we can simply join the first and last contact of each run.
These three edges are disjoint, and each has endpoints at
distance greater than two. They hit all maxima on that cycle.

For the probability test take all pairs of contacts at distance
greater than two. Now $T\le3b-2$,
$L=0$, and every maximum contains at least
$\binom b2-(b-1)$ candidates from its complete run. There are
$6b+3$ maxima by the position of the exceptional edge. Equation
(2) holds for large $b$, even after restricting the list in
any way that leaves $\Omega(b^2)$ candidates per maximum.
No triangle crosses cycles. Each output
cycle has rank exactly $3b$ since the selection avoiding its
contacts remains independent. No fixed contact is obligatory in
a maximum of an input cycle.

### A physical opening and the deletion comparison

Take $C$ sufficiently large along a sequence with
$\Delta_{1+m}(C)=o(C)$. Such a sequence follows by summing the
fixed-length jumps on $[N,2N]$ and using $M(2N)=O(N^2/\log N)$,
as proved in [PairElimination §3](PairElimination.md). Set
$$
                 k=\Delta_{1+m}(C)-m-1.
$$
This is positive by disjoint union with $m+1$ edges.
Adjoin to the label graph a seed $y$ and $k-1$ otherwise
disjoint pentagons, joining $y$ to one vertex in each pentagon.
This part has rank $1+2(k-1)$, attained with $y$. Pad to $C$
with disjoint edges. Opening $y$ by deleting its closed
neighbourhood costs $k$ and leaves paths of order four in place
of the pentagons. Thus $H$ has rank $C-1$ and $a=1$.

The installation just proved costs $k+m=\Delta_{1+m}(C)-1$
at drop $1+m$. Yet for **every** $0\le j\le m$ no further
vertex deletion in $H$ can give strict funding at drop $1+j$.
There are two disjoint maxima of $H$ by taking two disjoint
alternating selections in every odd cycle, ignoring the labels,
and taking opposite shores in the paths and padding. Any such
deletion must therefore cost at least $2j$. Its extra budget is
at most
$$
   \Delta_{1+j}(C)-1-k
            \le m-2(m-j)=2j-m<2j
$$
by disjoint union. The matching obstruction also survives
additional deletions within budget after removing all labels,
since already at the largest depth the extra budget then is zero.

These controls are triangle-free and below first-failure order.
The separation concerns this fixed opening, these depths and
strict funding. Other openings and deeper reductions remain
possible. The unresolved step is to find a funded remainder
and a family satisfying (1) in an actual first failure, or to
contradict the simultaneous entropy constraint there.

[Checks](large_selections.py) compare conditional probabilities
with exact enumeration and verify the cycle and opening identities.
