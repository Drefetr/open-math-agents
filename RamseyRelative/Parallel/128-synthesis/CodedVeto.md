# Reusing retained labels across a matching

The single row in [RetainedVeto](RetainedVeto.md) can pay for
more sites than its avoidance deficit. Each extra site costs one
binary column. The relevant constraint is how many columns are
constant **on the same trace**. A column can reuse every label
from all the previous columns.

## 1. Exact surplus and its price

Keep the finished graph $H$, independent retained labels $R$,
cap $c$, avoidance rank $h$ and order notation of RetainedVeto.
Write $u=c-h>0$. Throughout, safety uses all witnesses in $H$.
For every realized nonempty trace $S$ on $R$ put
$$
 t_S=c-\max\{|T|:T\text{ safe in }H,\ T\cap R=S\}.
$$
In particular $t_S+|S|\ge u$. Assign each label a binary word
of length $j\le u$. Install $j$ disjoint edges, placing each
label in contact with exactly the endpoint indexed by its bit
on each edge. Also install $u-j$ isolated sites seeing all of
$R$. Isolation here refers to the site graph. There are no
other new contacts. All additions are bare by independence and
the opposite endpoints have disjoint rows.

**Exact test.** The $u+j$ sites preserve cap $c$ iff
$$
  \#\{\text{columns constant on }S\}\le t_S
       \quad\text{for every nonempty trace } S.                 \tag{1}
$$
An empty trace permits exactly $u$ sites. A nonempty one
blocks every isolate and permits exactly one endpoint on each
constant column, simultaneously. This proves both directions.
Even if a label was originally allowed to skip an edge, filling
its missing bit only restricts site selections.

In a maximum-order least failure minimizing marks this gives
$$
             u+j\le k-\gamma(a),                               \tag{2}
$$
where $k$ vertices were deleted, $c=C-a>0$, and $\gamma(a)$ is
$n-M(c)$ for $a>0$, or the indicator of lost marks for $a=0$.
Indeed the output has order $n-k+u+j$ and adds no marks.
Violation gives the smaller-cap contradiction, order gain or
strict mark descent directly. The construction also works
without extremality as a sufficient recovery on any such $H$.

**Charging failed columns.** Start with $j$ columns. For each
trace remove enough of its constant columns to clear its excess,
taking the union of all removals. Convert each removed edge to
one universal isolate. This retains at least
$$
 u+j-\sum_{S\ne\varnothing}(b_S-t_S)_+
$$
sites for initial counts $b_S$. Thus (2) still holds with this
lower bound on the left. For independent fair bits one may
replace each summand by
$\mathbb E[(\mathrm{Bin}(j,2^{1-|S|})-t_S)_+]$.
Only distinct traces with $t_S<j$ enter. Correlated bits within
a column are equally legal with the corresponding constant
probability if columns are sampled independently from one law.
This prices compatible surplus after all repairs. A large sum
can overcharge columns shared across traces.

### Pricing groups of columns by actual recovery

One can instead optimize a list of proposed groups of columns
whose total length may exceed $u$. Give group $v$ length $l_v$
and let $b_{Sv}$ count its constant columns. Use any graph $D$
of exclusions between groups. Include the empty trace in this
paragraph with $b_{\varnothing v}=l_v$ and $t_\varnothing=u$.
For each trace choose integers $0\le q_{Sv}\le b_{Sv}$ such
that every independent set of $D$ has total $q_S$ at most
$t_S$. A sufficient certificate is a list of at most $t_S$
cliques in $D$ covering each vertex $v$ at least $q_{Sv}$
times. Singletons and repeated cliques are allowed.

Within each group erase a common set of columns meeting the
constant columns of each trace at least $b_{Sv}-q_{Sv}$ times.
Let $w_v$ be the number left. In particular one may use the
lower bound $(l_v-\sum_S(b_{Sv}-q_{Sv}))_+$. The erasures
are fixed before selection. **Every independent family now
works simultaneously** by (1), with the empty trace ensuring
that the total length fits. In particular
$$
 k-\gamma(a)-u\ \ge\ \max_{J\text{ independent in }D}
 \sum_{v\in J} w_v\ \ge\ \sum_v \rho_v w_v .
$$
Here $\rho_v=1/(1+\deg_D v)$ by random local minima, or for
triangle-free $D$ take $\rho_v=\kappa\log(\deg_D v+2)/(1+\deg_D v)$
as in [PooledJoins, Section 5](PooledJoins.md) using the
[local Shearer bound](https://arxiv.org/pdf/2501.00567).
Only this optional estimate uses the external theorem.
For example one unit of a trace budget can be shared by the
ends of an exclusion edge. Pairwise feasibility alone would
miss three mutually compatible groups each spending one unit
of a two-unit trace. The quota check accounts for this cost
before the weighted selection.

## 2. A deterministic test with unlimited reuse

Let $u\ge2$, $p=u-1$. Use the $2p$ words encountered on
starting at zero and flipping coordinates $1,\ldots,p$ twice
in order, omitting the final repeated word. If a nonempty
collection uses $z$ distinct words and fixes $b>0$ coordinates,
then
$$
                         z\le p-b+1=u-b.                       \tag{3}
$$
Fix one such coordinate. Its specified half of the cycle is
a chain of $p$ consecutive words, flipping each other coordinate
once. Between the first and last selected words only unfixed
coordinates can flip. This proves (3).

Consequently it suffices to map $R$ to these $2u-2$ positions
so that every trace of deficit $t_S<p$ occupies at least
$u-t_S$ distinct positions. Then (1) gives **$2u-1$ sites**.
For instance it suffices that each such trace lies within a
single block of a partition into blocks of size at most $2u-2$.
Number each block injectively, reusing the same positions
between blocks. No bound on the number of blocks is needed.

For just one small block, deleting $R$ and taking $M(u)$
disjoint Ramsey vertices can already be better. The point is
reuse across many blocks. In particular if $k-\gamma(a)<2u-1$,
every such numbering must have a deficient trace. More
precisely (1) forces some trace of deficit $t<p$ contained in
a face fixing $t+1$ bits, hence using at most $u-t-1$ positions
despite containing at least $u-t$ physical labels.

## 3. Sharpness against arbitrary bare site graphs

Suppose some $2u-2$ labels realize **every** $u$-subset as
the exact trace of a maximum in $H$. Consider any triangle-free
site graph $Q$ contacting only $R$ with all contacts bare and
cap preserved. Each site must see at least $u-1$ of these
labels, else it misses a maximum. Adjacent sites therefore
partition this block into equal halves. Two neighbours of
one site have identical rows on the block. They are nonadjacent
by triangle-freeness. Take a maximum whose trace consists of
the missed half and one point of the common row. Dropping that
point permits both neighbours, impossible. Hence $Q$ consists
of edges and isolates.

Its independence number is at most $u$ by the avoiding
selection of size $h$. It has at most $u-1$ edges, since on
$u$ edges one could choose endpoints avoiding a specified
block label, then append them to a maximum with just that
label retained from its $u$-trace. Thus $|Q|\le2u-1$.
With all $u$-traces on a block of size **at least** $2u-1$,
each site must see strictly more than half the block, so
$Q$ is edgeless and the exact optimum is $u$.

## 4. Realizing the gap on one graph

For every $u\ge2$ take $g\ge M(u)$ disjoint blocks of $2u-2$
labels, all independent. Put $m=|R|$ and let the $f$ options
be all $u$-subsets within individual blocks. Use $m$ independent
levels of the [binary switch construction](PooledJoins.md).
In each level use a full binary tree on the options. At each
internal node put a fresh edge, its ends seeing respectively
the option vertices in its two child subtrees. Each option
vertex sees exactly the labels outside its subset. There
are no further edges. The graph is triangle-free.

Write $D=m(f-1)$. With no options a level contributes at most
$f-1$. Choosing $l>0$ options blocks both ends at exactly
$l-1$ switches, the branching nodes of their pruned tree.
Every other switch supplies one vertex. The level therefore
contributes at most $f$, attained with any one fitting option.
A selection with any option uses labels from a single block
and at most $u$ labels. With no options its size is at most
$D+m$. Hence $c=D+m+u$, $h=D+m$, and every prescribed option
is a maximum trace by repeating it on all levels. Sections
2 and 3 give exact optimum $2u-1$ on this same graph.

Even deleting **any** $Y\subseteq R$ and combining disjoint
Ramsey recovery with independent new sites seeing surviving
labels cannot beat $u$ net sites. Indeed the rank loss $d$
is at most $u$ and at most $|Y|/g$ by using an option from
a least-hit block. A disjoint triangle-free part of rank $e$
requires $e\le d$, so has order at most $M(e)\le |Y|$
(with $M(0)=0$). The avoiding selection still permits all
independent sites, at most $u-e$. Here the independent sites
have no contacts with the disjoint part. Also at most two
pairwise disjoint rows can each hit every maximum, since each
must use at least $u-1$ points per block.

These are controls for a specified opening, far below
extremal order. They leave deletions outside the labels and
other changes to old contacts unrestricted by this comparison.
The missing existence step is to force a profitable assignment
in (1) on some actual opening, or exploit the simultaneous
trace failures in Section 2.

[Checks](coded_veto.py) test the word bound, the exact site
counts, the switch realization and small arbitrary site graphs.
