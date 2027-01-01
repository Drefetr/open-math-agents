# Clearing the crossing graph before paying for rows

A dense crossing graph, even a complete one, can be gratuitous.
Clear **all** contacts between the two neighbourhoods and reprice
the surviving excesses. There are two thresholds. The lower one
protects the conditional payment through the pivots. With both
thresholds protected, one common wiring suffices for all the new
sites. In §4 this gains $h+1$ vertices where no affordable vertex
deletion gives the previous ordered installation.

## 1. Two trace families in the cleared graph

Let $G$ be four-clique-free at safe cap $C$. Safe selections avoid
bare edges and triangles. For nonadjacent $o,x$ choose a deletion
$K$ outside them containing their common neighbours. Put
$U=N(o)-K$, $V=N(x)-K$. In $G-K$ erase all edges between $U,V$
to get $H$. Recompute bare edges in $H$. Choose an integer
$0\le h\le C-2$.

Form the following rectangles $(W\cap U,W\cap V)$ from actual
safe selections $W$ of **this same $H$**:

* $|W|=C+1$ and $W$ misses at least one pivot.
* $|W|=C-h+1$ and $W$ contains both pivots.

Repeated rectangles can be identified. Allow empty shores.
Let $F\subseteq U\times V$ be any proposed contacts, requiring
that every one is bare in $H+F$. Equivalently each pair has no
common neighbour in $H$ and every row and column of $F$ is
independent on its opposite shore. A new triangle would use one
or two added edges. Thus old edge statuses are unchanged.

**Exact test.** The graph $H+F$ has cap at most $C$ and every
safe selection through both has size at most $C-h$ if and only
if $F$ hits every rectangle. Indeed the safe sets are precisely
the old ones containing no installed pair. Any violation has
a subset of one of the listed kinds, retaining both pivots when
required. This also proves four-clique exclusion by the absence
of new triangles.

When both pivots are unmarked in $G$ and $h$ was a valid deficit
through them avoiding $K$, the second family is empty. A selection
through both in $H$ misses $U\cup V$, and hence was originally
safe. With marked pivots it is important to test the lower threshold
too. Even an edge originally present need not qualify as a new
bare contact. All legal missing pairs are available.

## 2. A common order price

Write $m=h+1$, $k=L(C)-|G|$. For **every** legal hitting graph
$F$ as above and every $Q\subseteq F$ of either form below,
$$
                  \nu(F-E(Q))\ge m-k-|K|.                        \tag{1}
$$

* For every $0\le j\le h$, $Q$ has a cover using at most $j$
  left and $h-j$ right points.
* $Q$ fits the ordered lists of [IntersectionRows](IntersectionRows.md),
  with $m$ slots, no index comparable with all the others, and
  no link edge between incomparable listed points on either shore.

Here $\nu$ denotes matching number. Take a minimum vertex cover
of $F-E(Q)$, of size $\nu(F-E(Q))$, and delete it **after**
the exact test. Intrinsic safety descends to safety in the parent,
so both rank bounds persist. The surviving crossing edges are in
$Q$. Join the pivots and install $m$ sites by
[SplitCompletion](SplitCompletion.md) or by the principal ideals
of the ordered lists. Deleted slots can be left empty. The order
bound proves (1). Thus we may optimize the wiring, the ordered
part and the cover together. Different rectangles cannot choose
different wirings.

For instance if $k+|K|\le h$, the contacts of a successful
wiring cannot all be incident within two lists of total size at
most $m$. Indeed if the list sizes are $a,b$ with $a+b\le m$,
then for $j<a$ take all $b\le h-j$ right points and otherwise
take all $a$ left points. This works at arbitrary link density
provided the wiring is legal. Here both endpoints must be listed.

### Paying for uncovered traces at the same time

There is a stronger version that does not require a hitting
graph. For any legal $F$ let $\mathcal W_F$ consist of the
listed selections whose rectangles it misses, retaining their
full vertex sets outside the pivots. Write $\tau$ for the least
number of points hitting every member, with empty family cost
zero. Every member has at least one nonpivot. Then
$$
  \boxed{\quad
  \tau(\mathcal W_F)+\nu(F-E(Q))\ \ge\ m-k-|K| .
  \quad}                                                         \tag{1a}
$$
Indeed delete a transversal and a vertex cover of the complementary
edges together, charging their union only once. Any forbidden
selection still surviving either threshold in the induced
remainder of $H+F$ would also be safe in $H+F$, hence contain
a listed missed selection avoiding the transversal. This is
impossible. Now use the same installation on the remaining $Q$.
In particular one can minimize the size of a **single** set
hitting the missed selections and all complementary edges.
This also justifies the test when deleting a vertex turns
another edge bare.

**Eliminating auxiliary contacts.** In fact for fixed $Q$ the
family of missed selections for $Q$ is contained in the union
of $\mathcal W_F$ and selections containing an edge of $F-E(Q)$.
Thus the optimized joint deletion price over legal $F\supseteq Q$
is exactly $\tau(\mathcal W_Q)$, attained by $F=Q$. Equivalently
the single sufficient recovery criterion is
$$
           \min_{Q}\tau(\mathcal W_Q)<m-k-|K|,
$$
where $Q$ ranges over legal graphs of either displayed form.
A profitable choice gives order strictly above $L(C)$, so a
maximum-order failure must resist every choice. This equality
optimizes the frozen trace certificate. Intrinsic recomputation
after deletion can yield still more gains.

## 3. Sampling in the actual neighbourhoods

Take any independent pools $A\subseteq U,B\subseteq V$ of sizes
$p,q>0$. Let $J$ consist of all pairs between them with no common
neighbour in $H$. Every subgraph is legal. For each distinct
rectangle $R$ let $J_R$ be the restriction to that rectangle,
and $r_R=\nu(J_R)$. One may coalesce identical restrictions
and discard any strict supersets of another restriction for the
basic test only.

Choose $1\le a\le p$, $1\le b\le q$, $a+b\le m$. At maximum
order with $|K|\le h$ one must have
$$
  1\ \le\ \sum_R
  \mathbb E_{X\in\binom A a}
    \frac{\binom{q-|N_{J_R}(X)|}{b}}{\binom qb}
  \ \le\ \sum_R (1-ab/(pq))^{r_R}.                              \tag{2}
$$
Use $0^0=1$. Indeed take independent uniform samples $X,Y$ of
sizes $a,b$ without replacement within each pool. Install every
legal pair between the samples. The previous paragraph forces
some rectangle to be missed for every outcome. The middle term
counts the expected number missed, with the neighbourhood taken
in each restricted graph separately.

For the upper bound fix a matching of size $r_R$. Given $X$
meeting $s$ of its left ends, avoiding their partners has
probability at most $(1-b/q)^s$ by sampling without replacement.
To average, expand
$$
  (1-b/q)^s=\prod_{i=1}^{r_R}
          (1-b/q+(b/q)\mathbf1_{\{u_i\notin X\}}).
$$
Any $j$ specified left ends are missed with probability at most
$(1-a/p)^j$. All coefficients are nonnegative, giving (2).
Thus if all restrictions have matching size at least $r$,
there must be at least $\exp(abr/(pq))$ distinct minimal
restrictions. A single empty restriction instead records an
actual selection impossible to hit in these pools.

**Shared deletion bound.** Suppose every original rectangle has
a nonempty union of shores. Keep all of them before restriction,
and assign each to any one of its shore points $z$. Write
$P_R$ for the miss probability in the middle term of (2).
For every such assignment $f$,
$$
 m-k-|K|\ \le\
 \sum_z \Pr(\text{some missed } R\text{ has } f(R)=z)
 \ \le\ \sum_z\min\left(1,\sum_{R:f(R)=z}P_R\right).             \tag{2a}
$$
In each outcome the charged points hit all missed selections.
Apply (1a) with $Q=F$, then average. Each physical point incurs
at most one charge even if it covers both thresholds. In
particular with $k=|K|=0$ the unpruned expected miss count must
be at least $m$. If empty rectangles occur use the full selection
list instead and assign each to a nonpivot it contains. This
last version also allows sharing at points outside both shores.
One cannot silently discard supersets when charging deletion,
since hitting a smaller contact restriction by vertex deletion
need not hit a larger one.

There is a version with **no independence requirement** on
the pools. Use the same $J$, but choose a uniform matching of
size $s\le\min(p,q,h)$ in the complete pool product and keep
only its eligible edges. Every such wiring is legal and has all
splits. The expected miss count must again be at least one.
For a fixed rectangle the exact miss probability is
$$
 \sum_{j=0}^s (-1)^j M_j(J_R)
                  \frac{(s)_j}{(p)_j(q)_j},                     \tag{3}
$$
where $M_j$ counts $j$-edge matchings, $M_0=1$, and parentheses
denote falling factorials. This is inclusion-exclusion, since
only disjoint sets of specified pairs can occur. Bound (2a)
applies with these probabilities as well. These tests
use upper bounds on the probability of **failure** to give
existence of a single profitable installation when the inequalities
are violated.

## 4. A dense separation with arbitrary support size

For $h\ge1$, take two hubs with one private leaf each and
$r\ge 2h+1$ paths $o,a_i,b_i,x$ with disjoint interiors.
On each of the last $r-h$ paths give $a_i,b_i$ one private
leaf apiece. Complete **every** crossing contact $a_i b_j$.
There are no other edges. The graph is triangle-free. Its rank is
$$
                     C=2+h+2(r-h).
$$
The pendant pairs and first $h$ ordinary edges give the upper
bound. Take all leaves and the first $h$ left points. Through
both hubs the ordinary edges supply nothing, and the conditional
deficit is exactly $h$.

With this uniform price, after any deletion of at most $h$
nonpivots there is still a complete product of at least $h+1$
points per shore. No split is possible. Nor can this full product
fit the ordered lists, since even at equality it forces both
directions between distinct indices. Every crossing edge is
originally bare, so projection cannot help.

Clear the product and restore **only the first $h$ diagonal
edges**. These are bare. The same pendant and ordinary counts
still prove both rank bounds. More explicitly in the cleared
graph every excess with a missing pivot contains both ends
of at least one ordinary pair, by the same count. All $h$
diagonals are simultaneously sufficient. In fact any successful
wiring before further deletion must include a perfect matching
on the ordinary points. Otherwise a minimum vertex cover on
those points leaves at least $h+1$ independent ordinary points
which, together with all leaves, exceed the cap. They have all splits,
so with $K=\varnothing$ we gain $h+1$ vertices at unchanged
cap. The old maximum using leaves and first left points survives.
This is a below-order separation. It allows arbitrarily many
isolated points in the rewired crossing graph on both shores.

## 5. Scope

The two trace families depend only on the cleared graph. This
avoids any claim that maxima from different outputs coincide.
The exact test is for the intermediate cap and conditional bound.
The final graph might pass even when that test fails. At Ramsey
order we still need to force some affordable common wiring or
handle an obstruction such as a small trace with no eligible
contact. This argument alone does not turn a comparative payment
into a conditional deficit.

[Checks](cleared_contacts.py) compare the exact test with
intrinsic ranks, the two sampling formulas with direct averages,
and the dense surgery with actual independence numbers.
