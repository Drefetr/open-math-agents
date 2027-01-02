# Paying a common opening by adaptive returns and adjacent splits

The labels that pay a cap drop can change with the selected
contacts. The graph receiving the Ramsey credit is fixed.
We give a simultaneous test and an unbounded separation from
prescribing the returns in advance, even allowing the fixed
method to split every unused label.

## 1. The joint price

Use one four-clique-free graph $G$ of intrinsic safe rank $C$.
Safety excludes triangles and bare edges (edges without a tip).
Partition its vertices into $Y,A,P,W$. Delete $Y$, reserve $A$
for returns, and require $A\cup P$ originally safe. Split the
pivots $P$ over $W$ by [AdjacentSplits §3](AdjacentSplits.md)
with initial deletion $Y\cup A$. In particular no originally
bare contact may join $P$ to $W$. Require that split test to
pass. Keep its fixed output $H$, including the two adjacent
sites for each $p\in P$. Put
$$
             k=|Y|+|A|-|P|,\qquad |H|=|G|-k.
$$
Only the lossless projection and the absence of new tips on
$W$ are needed below.

For a safe selection of $H$ write $T$ for its part in $W$
and $J$ for the labels of its selected sites. Start with $A$
and exclude each $a$ for which at least one condition holds:

* an original bare neighbour belongs to $T$,
* an edge of $G[T]$ has tip $a$,
* some $x\in T$ and $p\in J$ form a triangle with $a$ in $G$.

Call the remaining labels $B$. On $B$ use the graph $F_T$
of original edges having at least one tip in $T$.

**Exact return formula.** The maximum number of labels in $A$
that can be appended to the unchanged projection is
$\alpha(F_T)$. In fact $T\cup J$ is originally safe. The
three tests list all forbidden cliques with one new label,
since $A\cup P$ is safe. With two new labels only an edge
tipped in $T$ matters. Thus every independent choice works
simultaneously. In particular $F_T$ is triangle-free.

Write $n=L(C)>M(C)$ at a least failing cap, with $L$ the
maximum order at the indicated safe cap and $M$ the triangle-free
Ramsey order. For $1\le d\le |A|$, if
$$
                   k<n-M(C-d),                                  \tag{1}
$$
then **one** safe selection in $H$ must satisfy
$$
 |T|+|J|>C-d,\qquad
 \alpha(F_T)\le \delta=C-|T|-|J|<d,\qquad
 |A-B|\ge |A|-M(\delta).                                         \tag{2}
$$
Indeed the order forces the selection by smaller-cap comparison,
the original cap bounds its returns, and ordinary triangle-free
Ramsey order gives the last inequality. Here $M(0)=0$.
All charges in (2) coexist. In particular a list of candidate
contacts with distinct incompatible exterior tips cannot be
charged in full.

Conversely if every selection above that size has at least $d$
returns, the actual $H$ has cap at most $C-d$. At any order one
may append a disjoint triangle-free extremizer of cap $d$ for
a gain $M(d)-k$. Under (1) the smaller-cap contradiction works
even when that gain is nonpositive.

## 2. A test without choosing the returns

Suppose $A$ is independent. For each $x\in W$ put
$$
 D_x=\{a\in A:ax\text{ originally bare or }axp
                     \text{ a triangle for some }p\in P\}.
$$
For each edge $xy$ supported inside $W$ put
$D_{xy}=A\cap N_G(x)\cap N_G(y)$. No other exterior pair can
exclude a label because $H$ has no copy tip. If for all
intrinsically safe $T$ of $G[W]$
$$
          \left|\bigcup_{x\in T}D_x\ \cup\
             \bigcup_{xy\in E(G[T])}D_{xy}\right|
                        \le |A|-d,                               \tag{3}
$$
we obtain the drop $d$. This overcharges even unused pivots.
For nonindependent $A$ it suffices that the union leave more
than $M(d-1)$ labels, or leave an independent $d$-set in
$G[A]$. All these tests may be restricted to
$|T|>C-d-|P|$.

A weighted variant uses any nonnegative weights $\rho_a$ such
that every induced subgraph on $B$ of $G[A]$ has independence
number at least $\sum_{a\in B}\rho_a$. It suffices to leave
weight strictly above $d-1$. One can use $1/(1+\deg_{G[A]}a)$
by random local minima, or the logarithmic improvement from
[the weighted test in TwinRows](TwinRows.md). Equivalently,
charge physical union weight to the selected triggers. In the
special case without pair triggers, partition $W$ into groups
and sum separate upper bounds on the union weight per group.
A complete join of bare edges between two parts of a group
permits charging only the more expensive part. The next
example needs just this last elementary estimate.

## 3. A gain beyond every fixed subset on the same opening

Take even $r$ and set
$$
 m=\max_{1\le s\le r}\lceil M(s)/s\rceil .
$$
Use $r$ indices in matched pairs. At index $i$ put one reserve
$a_i$, $m$ pivots $p_{ij}$ and $m$ exterior points $x_{ij}$.
Create the triangles $a_i p_{ij} x_{ij}$. Completely join the
$x$ groups of matched indices. At each pivot put a private
triangle on the pivot and two new exterior points, and give the
opposite pair a second private exterior tip. Finally put $m+2$
deletion points at each index $i$, each seeing all pivots of
that index and all reserves **except** $a_i$. These are $Y$.
Take the reserves as $A$, the pivots as $P$ and all remaining
points as $W$. Use no further edges.

The deletion points have independent neighbourhoods. The matched
joins are bare, the private diamonds are four-clique-free, and
there are no other triangles beyond those specified. The
labels $A\cup P$ are safe. Even the full links at the pivots
after deleting $Y\cup A$ are bipartite. Give each pivot's two
sites opposite ends of its private pair and give one site
$x_{ij}$. Every installed contact is bare.

Only $x_{ij}$ can trigger an exclusion in (3), costing just
$a_i$. At most one index per matched pair can be charged.
Thus $d=r/2$, while $k=3r$. Appending the Ramsey graph gives
$$
                       M(r/2)-3r
$$
extra vertices at unchanged cap bound. The gain divided by $r$
tends to infinity by [ReturnSlots §2](ReturnSlots.md) and
disjoint repetition. The construction never uses numerical
values of $M$.

**Fixed comparison.** Keep the same deletion $Y$ and prescribe
any $s$ reserves for unconditional return, including $s=0$.
Allow up to two sites per remaining label in $A\cup P$, joined
by a bare edge if doubled, and arbitrary further vertex losses
in $W$. As in the split model retain the induced exterior, use
only bare contacts at sites projecting to original edges, and
require every safe selection to project unchanged and take back
the prescribed reserves. Give this method the full disjoint
credit $M(s)$.

For every prescribed $a_i$ and every $j$, either $x_{ij}$ is
deleted or at most one site for $p_{ij}$ survives. Otherwise
$x_{ij}$ misses one of the two sites by bareness of their pair,
and the resulting safe two-set cannot take back $a_i$. These
$ms$ losses are distinct. Hence the order gain is at most
$$
     r(m+1)-|Y|-2s-ms+M(s)\le -r-2s .
$$
This upper bound even allows splitting all unused reserves.
The adaptive method can have no single guaranteed reserve:
for each $i$ select $x_{ij}$ with the pivot site missing it.
The comparison concerns the specified projection and credit,
not other deletions, arbitrary changes of the decoder or
additional rank gains available below extremal order.

[Checks](adaptive_splits.py) exercise actual tip status,
simultaneous projection, varying returns and the disjoint
loss count. No general supply of an opening satisfying (1)
and (3) at first failure is established.
