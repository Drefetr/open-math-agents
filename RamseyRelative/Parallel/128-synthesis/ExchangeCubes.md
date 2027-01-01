# Forcing simultaneous swaps at distance three

The separated-terminal gain in [StarOrder](StarOrder.md) already
follows from [FewPairs §§1–3](FewPairs.md). The direct ordering
argument additionally allows local distance tests and counts
marks. Here we allow incompatible neighbourhoods at distance
three and ask what **one** maximum must do when a new site is
unaffordable. Each omitted contact can be forced into that
maximum as a private blocker. An arbitrary number of the resulting
exchanges can be made simultaneously.

## 1. A choice of rows at each leaf

Let $H$ be four-clique-free of safe rank at most $c$, meaning
that sets avoiding all bare edges and triangles have size at
most $c$. Bare means having no triangle tip. Freeze these tests
in $H$. Write $k=L(c)-|H|$, with $L$ the maximum such order.
In a least failure at $C$, $L(c)=M(c)$ for $c<C$ by smaller-cap
comparison, with $M(c)$ the maximum triangle-free order of
independence at most $c$. At $c=C$ taking $H=G-X$ from a
maximum-order graph gives $k=|X|$. No edge minimality is used.

Take an independent terminal set $P=B\sqcup A$ of leaves and
centres. Each leaf has disjoint neighbourhood from every other
terminal. Centres may share neighbours. For a leaf $i$ use a row
$R_i$ outside $P$ satisfying the following conditions.

* It contains $N_H(i)$, is safe in $H$, and isolates every
  bare neighbour of $i$ in the induced row.
* It is anticomplete to $B-\{i\}$.

These tests include the row $N_H(i)$. Write $\mathcal W_i(R_i)$
for the safe $c$-sets $T$ of $H$ such that
$$
 T\cap P=\{i\},\qquad T\cap R_i\text{ is independent and
 misses all isolates of }H[R_i].                                \tag{1}
$$

**Uniform veto theorem.** Fix any set of vertices $Y$.
For all but at most $k+|Y|$ leaves, **every** permitted row
at that leaf has a witness in (1) avoiding $Y$. Witnesses may
vary with the row. In particular for prescribed rows and any
$I\subseteq B$,
$$
 |I|-k\ \le\ \tau\left(\bigcup_{i\in I}\mathcal W_i(R_i)\right)
 \ \le\ |I| .                                                    \tag{2}
$$
The upper bound uses the leaves themselves.

**Proof and output.** If more leaves fail, choose one failing
row at each, and let $D$ be these leaves minus $Y$. Delete
$Y_0=Y-B$. Join all leaves to all surviving centres. Add
independent vertices $z_i$ for $i\in D$ with rows
$$
              (R_i-Y_0)\ \cup\ (B-\{i\}).
$$
The new order is $|H|-|Y_0|+|D|>L(c)$. All leaf-centre edges
are bare by the disjoint neighbourhoods and bipartition.
The contacts to the other leaves from $z_i$ are bare by
anticompleteness. The remaining row is triangle-free, and
every internal edge was already marked in $H$. Thus there is
no four-clique and the old part of any safe output selection
is safe in $H$. In particular a selected $z_i$ enforces the
row condition of (1), even if deletion creates more isolates.

If the selected new points have indices $J$, restore every
missing member of $J$ in the old part. This works because each
bare neighbour is excluded, each link edge is tested, and
leaves are independent. When $|J|\ge2$ every member was missing
by the contacts to other leaves. Thus the only way to exceed
$c$ is one $z_i$ with $i$ already present and old part of size
$c$. All other leaves and all surviving centres are excluded.
The old part therefore witnesses (1) avoiding $Y$, impossible.
This proves the assertion. In particular an explicit failure
of the witness requirement builds a graph at cap $c$ with
net gain $|D|-|Y_0|$, without evaluating $L(c)$ in advance.

## 2. A cube of actual maxima

For a row at $i$ choose any $S\subseteq A$. For each $x\in S$
designate a point $a_x\notin P$. Require that **every** blocker
of $x$ not tested by the row contain $a_x$. A blocker is a
bare neighbour singleton or the opposite pair of a triangle at
$x$. A singleton is tested if isolated in the row, a pair if
both points belong to the row. For example keep $N(x)-\{a_x\}$
and isolate its retained bare neighbours.

In any witness $T$ of (1), each $x$ is absent and has an actual
blocker in $T$ by maximality. All such blockers contain $a_x$.
Consequently all $a_x$ are present. For every $U\subseteq S$
the set
$$
              (T-\{a_x:x\in U\})\cup U                           \tag{3}
$$
is safe in $H$, since all blockers are cleared and the centres
are independent. No two $a_x$ can coincide, as returning that
pair would exceed $c$. Hence (3) gives $2^{|S|}$ distinct
maxima, all through $i$, agreeing off the displayed swaps.
Only the base $T$ is required to avoid $Y$. The whole cube
avoids $Y$ if $S$ misses $Y$.

In particular the designated points must themselves be safe
together with $i$. For a marked $xa_x$ there is a further
point $u_x\in T$ completing an actual triangle $xa_xu_x$.
All choices of active blockers coexist in this one $T$.
The uniform veto theorem applies to arbitrary choices of these
tests at each leaf. Its exceptional leaves are common to the
whole menu for fixed $Y$.

### A path criterion

Take one leaf $i$ and independent centres at distance three
from it. Suppose every three-edge path to $x$ uses the same
last neighbour $a_x$. Take
$$
          R_i=N(i)\cup\bigcup_{x\in S}(N(x)-\{a_x\}).
$$
The first part is anticomplete to the remaining union by the
path hypothesis. If that union is safe and isolates all retained
bare neighbours of the requesting centres, the theorem at
$k=0$ forces (3). This includes the case of disjoint, mutually
anticomplete trimmed links. An edge between omitted points
that is bare, or any triangle among them, now gives a direct
one-vertex order gain. No budget is spent to delete those points.

With many leaves at pairwise distance at least three from all
other terminals, the same row works under the same conditions.
For example take a family of designated single swaps, one per
leaf. Any set hitting their designated points meets all their
witnesses, so there must be at least $|I|-k$ distinct such
points on every subfamily $I$. The same bound applies to any
common cover of the possible additional triangle tips when all
designated contacts are marked. This charges actual witnesses
even when the designated points are already distinct.

## 3. Separate exchanges need not coexist

For even $h\ge2$ take $h$ disjoint pentagons
$x_j,a_j,u_j,v_j,d_j,x_j$. Pair up the indices and join the two
$a$ vertices of each pair. Give each $a_j$ a neighbour $b_j$,
and take $h+1$ independent twins each seeing precisely all $b_j$.
These are all edges. The graph is triangle-free. Use one twin
$i$ as the leaf and all $x_j$ as centres. Each three-edge path
$i,b_j,a_j,x_j$ is unique for its target.

The rank is $3h+1$. At most two points per pentagon can occur.
Without twins at most $h$ additional points occur. With twins
all $b_j$ are excluded, and taking every twin and every
$\{u_j,d_j\}$ attains the bound.

For each $j$ separately use the row $N(i)\cup\{d_j\}$. A
maximum avoiding **all** centres takes all twins, the pair
$\{a_j,v_j\}$ in pentagon $j$ and $\{u_l,d_l\}$ elsewhere.
It witnesses (1) and permits the indicated swap. But the
joint row $N(i)\cup\{d_1,\ldots,d_h\}$ forces every $a_j$,
contradicting the matching edges. The output in §1 gains one
point at unchanged rank. In fact any proper selection of
centres with no matched pair admits its joint swaps by the
same choice of pentagon pairs. This is a below-order control.

## 4. Limit

The construction forces the private blockers only when a
common row tests the remaining blockers. Dense contacts between
trimmed links can prevent this, and safe private blockers can
coexist. For instance removing the matching in §3 permits all
swaps at once. This does not establish an affordable choice in
every maximum-order first failure.

[Checks](exchange_cubes.py) test the exact excess equivalence
without deletions, vetoes with surviving leaves, and the two
families above. These are finite checks of the paper proof.
