# Splitting overlapping rows at a rank cost

[AdaptiveLayer](AdaptiveLayer.md) required disjoint exterior rows
across every installed edge. Here every pair of proposed rows can
overlap. A single assignment of their contacts works simultaneously
on all exterior selections. The loss in a matching of sites is
controlled by the **matrix rank** of the combined incidence, even
when the contact lists are much longer than the Ramsey budget.

We first give an exact formula for arbitrary triangle-free site
graphs. It prices the erosion of each maximal exterior selection,
including all its subsets. We then use the formula to split rows.

## 1. A formula using only maximal exterior selections

Let $H$ be a four-clique-free graph on $V$. Intrinsic safety
excludes its triangles and bare edges (edges in no triangle).
Add a triangle-free graph $Q$ of sites with rows $D_i\subseteq V$
independent in $H$ and disjoint across edges of $Q$.
All new edges are bare and all old edge statuses unchanged.
Write $s$ for safe rank and $\nu_D(I,U)$ for the maximum matching
from sites $I$ into $U$ through the rows. For the output $L$,
$$
 \boxed{\quad s(L)=\max_{U,I}
          \bigl(|U|+|I|-\nu_D(I,U)\bigr).\quad}                 \tag{1}
$$
Here $U$ ranges over inclusion-maximal safe sets of $H$ and
$I$ over inclusion-maximal independent sets of $Q$.

Indeed inside $U\cup I$ the only prohibitions are crossing row
contacts. By bipartite matching and cover duality the largest
selection there has the displayed size. Every output selection
is contained in some such union. In particular it would be
incorrect simply to count the sites available with the entire
$U$ kept. The maximizing selection can omit points of $U$.
This uses the rectangle calculation of [CutRewiring](CutRewiring.md)
on the actual site graph.

For a comparison at a least failing cap $C$, start with order
$n>M(C)$, where $M(j)$ is maximum triangle-free order at
independence at most $j$. If $n-|L|<n-M(C-d)$ for $1\le d\le C$,
some **one** rectangle in (1) must have value above $C-d$.
The same applies after any further deletions within that budget
by recomputing the exterior graph and remaining sites. Conversely
a uniform upper bound $C-d$ gives the actual smaller-cap graph.

## 2. A common split for every endpoint choice

Use $p$ disjoint site edges $i^0i^1$. Start with two proposed
independent rows per pair, possibly intersecting. Keep every
private contact on its specified side. Assign each shared contact
to exactly one side, independently of what the other pairs do.
Write $B$ for the binary matrix whose row $i$ indicates the
**union** of the two proposed rows, and $A$ for the indicator
matrix of the contacts given to side zero. Use ranks over the
two-element field. For a column subset $U$ use subscripts $U$.

There is one site per pair in each maximal independent selection.
If the choices are $\sigma\in\{0,1\}^p$, the actual contact
matrix into $U$ is
$$
              A_U+\operatorname{diag}(\sigma)B_U.
$$
Its rank is at least $\operatorname{rank} A_U-
\operatorname{rank} B_U$. A nonzero minor supplies a matching
by a nonzero permutation term. Thus (1) gives
$$
 s(L)\le p+\max_U
    \bigl(|U|-\operatorname{rank} A_U+\operatorname{rank} B_U\bigr).
                                                                  \tag{2}
$$
One may truncate the rank difference below at zero. Arbitrary
reversal of the reference sides is allowed before applying the
bound, even separately inside the analysis of each $U$.
The installed contacts stay fixed.

More locally, if a site choice escapes the test at cap $c$,
there is a subset $K$ of pair indices with
$$
 |U|+|K|-|N_\sigma(K)\cap U|>c,\qquad
 |N_\sigma(K)\cap U|\ge
    \operatorname{rank} A[K,U]-\operatorname{rank} B[K,U].        \tag{3}
$$
Take a maximum-deficiency subset in the matching formula, or
just take the selected sites in an actual excess. The second
bound counts nonzero columns via rank. Thus a large rank of the
whole mask need not be charged to a small offending set.

### A second bound without any field calculation

If the only common contacts of a pair are on a set of columns
$X_i$, fix arbitrary orientations elsewhere and vary only those
on $X_i$. Changing the assignment only on a rectangle cover by
$a$ pair indices and $b$ exterior points can change the value
of (1) by at most $a+b$. Indeed discard those rows and columns
from a maximum matching before the change. This also allows
arbitrary exceptions in (2): on each $U$ remove any rows and
columns, apply the rank lower bound to the remaining submatrix
and use that lower bound for the full matching. No physical
vertex deletion is needed in either comparison.

## 3. A direct recovery test for disjoint groups of points

Take disjoint independent groups $X_1,\ldots,X_p$ in $H$.
Allow arbitrary edges **between** them. Let $B_0$ be any
binary square matrix with diagonal one such that for each $i$
the union of $X_j$ with $j\ne i$ and $(B_0)_{ij}=1$ is
independent. Take $i^0$ seeing $X_i$ and $i^1$ seeing precisely
that off-diagonal union. No other contacts are required.
In particular independence of the union including $X_i$ is
unnecessary. The two installed rows are disjoint.

For $U$ put $J(U)=\{j:X_j\cap U\ne\varnothing\}$ and
$$
       a=\max_U (|U|-|J(U)|).
$$
The maximum can be taken over maximal safe sets since adding
one point can hit at most one more group. Matrix $A_U$ has rank
$|J(U)|$, and the nonzero columns of $B_U$ repeat columns
of $B_0$. Consequently
$$
                   s(L)\le a+p+\operatorname{rank} B_0.          \tag{4}
$$
Equivalently, $a+p$ is the exact rank with just the primary sites
$i^0$. We can add $p$ secondary sites for a rank increase at most
$\operatorname{rank} B_0$. For a prescribed integer $c$ with
$1\le c<C$ and $a+p+\operatorname{rank}B_0\le c$, the order
test is simply $|V|+2p>M(c)$.

This statement has a stronger purely combinatorial variant.
Fix $J=J(U)$. Restrict to the rows and columns indexed by $J$
and put
$$
 b(J)=\max_{W\subseteq J}
   |\{i\in W:(B_0)_{ij}=0\ \text{for all }j\in W-\{i\}\}|.
$$
This is the independence number of the undirected graph joining
distinct indices if **either** off-diagonal entry is one.
Then
$$
                    s(L)\le p+\max_U(|U|-|J(U)|+b(J(U))).         \tag{5}
$$
Indeed for any choice and any subset $K\subseteq J$ of its
rows, let $W$ consist of the indices in $K$ whose columns
are missed by all chosen rows in $K$. Each index in $W$ must
use its secondary, and has no outgoing entry to another
index in $W$. Thus at least $|K|-b(J)$ distinct groups are
seen, giving the matching bound by Hall with $b(J)$ dummies.
Also $b(J)$ is at most the matrix rank by the identity submatrix.
For a complete mask on a nonempty $J$ the loss of one is sharp:
choose all primaries except one secondary in the square restriction,
so its own column is missed.

### Exact correction when groups are thick

Draw an arc $i\to j$ for each off-diagonal one of $B_0$. For
each maximal $U$ give $j\in J=J(U)$ weight $w_j=|U\cap X_j|-1$.
For a set $W$ independent in the underlying undirected graph,
let $N^+_J(W)$ be the union of its out-neighbours in $J$. Then
$$
 s(L)=p+\max_U\left(|U|-|J|+
     \max_{W\subseteq J\ \mathrm{independent}}
       \left[|W|-\sum_{j\in N^+_J(W)}w_j\right]\right).          \tag{6}
$$
Indeed, on shrinking $U$ to a selection touching just $K\subseteq J$,
retain everything except the groups lost in full. Each pair
contributes one site unless its index is in $K$ and has an
out-neighbour in $K$. The resulting correction to $p+|U|-|J|$
is the number of sinks of $K$ minus the weights of $J-K$.
Those sinks form an independent $W$ and all their out-neighbours
have been lost. Conversely dropping just the out-neighbours
makes every member of $W$ a sink. This proves both directions.
In particular an added secondary per pair costs **no rank**
over the primaries if on every maximal selection each independent
$W$ has out-neighbour weight at least $|W|$. Slack from $a$
can also be spent in (6). The weight of a shared neighbour is
paid once.

## 4. An order test without compatibility between groups

Put $p\ge2$, and fix an output cap $c\ge a+p$. Even if no
two groups can be used together in a row, one can take the arcs
of a directed Hamilton cycle. For **every** intrinsically safe
$T$ of $H$ write $K=J(T)$. Keep just one number per trace,
$$
          u_K=\max_{T:J(T)=K}|T|,\qquad
          h_K=c-p-u_K+|K|+1.
$$
Use only realized traces. Here the sets need not be maximal.
For $0<k=|K|<p$ define
$$
 b_K=\sum_{j=h_K}^{\min(k,p-k)}
    \frac{p\binom{k-1}{j-1}\binom{p-k-1}{j-1}}{j\binom p k}.
$$
Use zero at the two endpoints.
If $\sum_K b_K<1$, one installation of all $2p$ sites has rank
at most $c$. Indeed for a cycle with successor permutation $f$
the sink count on $K$ is $|f(K)-K|$. An excess on that trace
requires at least $h_K$ sinks by the calculation of (6).
In a uniform cyclic order with a distinguished position the
positions of $K$ form a uniform $k$-set. Exactly $j$ sinks means
$j$ runs of each colour. Choose the beginning of a run of $K$
in $p$ ways and compose the two colour sizes into $j$ positive
parts each. Each arrangement is counted $j$ times. This proves
the sum bound. No choice of $f$ is made after seeing $T$.

In particular at a least failure, if $c<C$ and $|V|+2p>M(c)$,
this sum must reach one. If also $c-(a+p)\ge(1/4+\epsilon)p$
for a fixed $\epsilon>0$, there must be exponentially many
**distinct** traces with $h_K\le\min(k,p-k)$. To see the
exponential estimate, compare each summand with the probability
for a uniform permutation, $\binom{k}{j}\binom{p-k}{j}/\binom p k$.
The ratio is $pj/(k(p-k))\le2$. For the permutation sample the
$k$ images without replacement.
The mean number outside $K$ is $k(p-k)/p\le p/4$.
The conditional expectation of the final count after each draw
has two possible values differing by at most one, since a success
lowers the remaining success fraction. A centred increment has
conditional exponential moment at most $\exp(t^2/8)$ at $t>0$:
the second derivative of the log moment is a tilted variance
bounded by $1/4$ on an interval of length one. Iterate and use
Markov with $t=4\epsilon p/k$ for $k>0$. Thus each nonzero
$b_K$ is at most $2\exp(-2\epsilon^2p)$, giving at least
$\exp(2\epsilon^2p)/2$ traces. This tests one exterior graph
and the full order of the proposed recovery.

## 5. A family with no disjoint original pair

Take $s\ge3$, $p=2^s-1$, and index pairs and groups by nonzero
binary vectors of length $s$. Form the incidence matrix of
dot product one modulo two. Each row and column has $2^{s-1}$
ones. It has a perfect matching by counting edges from every
subset of rows, so permute its columns to give diagonal one.
The result $B_0$ has rank at most $s$ by factorization through
the $s$ coordinates. Any distinct rows have $2^{s-2}$ common
ones by independence of the two equations before permutation.

For each group $X_j$ of size $r+1$ give it a private opposite
set $Y_j$ of size $r$, with complete bipartite edges between
the two. These disjoint blocks form $H$. Use $2p$ initially
independent layer points, two per row, both seeing the entire
union of indicated $X_j$ in that row. The graph is triangle-free.
Every maximal exterior selection takes one full shore per block,
hence has size $pr+|J|$. The original safe rank is
$$
                             C_0=pr+2p.
$$
Indeed the all-$Y$ choice permits the whole layer. Each touched
$X_j$ blocks both sites of at least its own index, so no other
choice improves this. Now apply §3. The order is unchanged,
and the new rank is at most $pr+p+s$. The drop is at least
$p-s$, simultaneously over $2^p$ maximal exterior selections.

Every pair of original rows, even on different indices, shares
at least $2^{s-2}(r+1)$ points. Keeping full rows while installing
even one bare site edge requires deleting that many common
neighbours. In the split construction no exterior point is lost.
Both kinds of site remain useful. Routing the entire union of
each pair to its primary instead would leave all secondaries
free with the all-$X$ selection, giving $pr+2p$.

To compare at the actual jump, for large $N$ choose the largest
$s$ with $2^s\le(\log N)^{1/4}$, let
$r=\lfloor N/(p\sqrt{\log N})\rfloor$, and put $d=p-s$.
On $N\le C\le2N$ the average of $\Delta_j(C)=M(C)-M(C-j)$
is at most $jM(2N)/N$ by telescoping for $j=d,C_0$.
Choose one $C$ within four times both averages. By
[Ramsey growth](RankLoss.md),
$$
 \Delta_d(C)=O(pN/\log N)=o(2^{s-2}(r+1)),\qquad
                   \Delta_{C_0}(C)=o(M(C)).
$$
Pad with a disjoint triangle-free extremizer at cap $C-C_0$.
Thus the example approaches Ramsey order in ratio from below
(the module order is $O(C_0)$ and $M(C_0)$ is superlinear).
Even at the entire depth-$d$ budget the original rows admit
no bare site edge by exterior deletion alone. This is a separation
for these rows, not an exclusion of other openings, and the
triangle-free controls are not first failures.

[Checks](row_rank.py) compare the exact matching formula with
direct optimization, check (2), (5), (6) and the cycle test, and exercise the incidence
family. The remaining existence question is whether an actual
first failure offers enough compatible groups with small $a$ and
small simultaneous loss in (5), or another split satisfying (2).
