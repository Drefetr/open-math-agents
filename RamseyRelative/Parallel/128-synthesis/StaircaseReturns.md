# Conditional copies with different vetoes

At equality in [ConditionalPlateau §5](ConditionalPlateau.md) the
ordinary copies only replace the deleted vertices. Here the same
deletion can **gain a vertex**. A partial selection pays for omitted
contacts. A full selection faces simultaneous vetoes on its actual
conditional optima. These are mutually exclusive uses of the budget.

Section 3 gives an infinite separation. Even optimizing the deletion
and the multiplicities of ordinary copies of the prescribed labels
cannot gain. Nor can adding one vertex on any independent row.
At the chosen deletion the number of contacts that must be changed
on some row grows linearly in the cap. Two changed rows suffice.
The controls are below Ramsey order.

## 1. A joint installation

Let $G$ be four-clique-free of order $n$ and safe cap $C$. Safety
excludes bare edges and triangles. Keep independent labels $J$,
delete $Z$ outside them once, and use intrinsic safety in $H=G-Z$.
Let $E=V(H)-J$. For each $x\in J$ choose an integer $h_x\ge0$ and
a bit $b_x$. Require every safe $T$ in $H$, with $A=T\cap J$, to satisfy

$$
 C-|T|\ge
 \begin{cases}
 h_x & A=\{x\},\\
 \sum_{x\in A}(h_x+b_x)& |A|\ge2 .
 \end{cases}                                                     \tag{1}
$$

The empty trace needs only the cap. For instance, at the singleton
price of [PacketOwners §6](PacketOwners.md), original deficit through
$A$ is at least $q(|A|-1)$ for nonempty $A$. Thus $h_x+b_x\le q/2$
suffices for the second line. One can also check the sums directly.

Replace $x$ by $h_x+1+b_x$ independent sites. There are no edges
between any sites. For $b_x=0$ use full rows $N_H(x)$. For $b_x=1$
use rows
$$
                (N_H(x)-D_i)\cup V_i
$$
where $D_i\subseteq N_H(x)$ and $V_i$ is an independent subset of
$E-N_H(x)$ anticomplete to the retained neighbours in that row.
Lists on different rows may overlap. Require the following two tests.

* For each nonempty sublist $I$ of this fibre, $j=|I|$, consider any
  subset of $E$ compatible with all these sites. Its blockers for
  $x$ are the selected bare neighbours in $H$ and selected edges
  of the link of $x$ in $H$. They must be coverable in the selection
  by at most $(h_x+1-j)_+$ points.
* The union of the $V_i$ in this fibre meets every safe $T$ of $H$
  with $T\cap J=\{x\}$ and $|T|=C-h_x$.

In the first test it suffices to check subsets avoiding all listed
vetoes, all retained bare neighbours and both ends together of
any retained link edge. Each blocker must meet every selected
$D_i$. Thus two full neighbourhoods and $h_x$ further rows with
omission sizes at most $1,2,\ldots,h_x$ in that order always pass.
Indeed if no full neighbourhood occurs the smallest selected budget
is at most $h_x+1-j$. With only bare neighbours one can instead
use $|\bigcap_{i\in I}D_i|$ as the cover bound.

**Theorem.** The resulting graph has safe cap at most $C$ and order

$$
                     n-|Z|+\sum_x(h_x+b_x).                       \tag{2}
$$

Every row induces a triangle-free graph. Each internal row edge
already had a tip in $H$, so no exterior bare edge of $H$ gains a
tip. Veto contacts are bare. Thus the output is four-clique-free
and the exterior part $U$ of any safe selection is safe in $H$.
Let $A$ be its represented labels and $j_x$ their selected counts.
Clear the union of the indicated blocker covers in $U$, then insert
$A$. This gives a safe $T$ of $H$ since the labels are independent.
Writing $c_x$ for the individual cover sizes, we have

$$
  |U|+\sum j_x \le |T|+\sum_{x\in A}(j_x-1+c_x).
$$

Each summand is at most $h_x$ except on a fully used enlarged
fibre, where it is $h_x+1$. Hence (1) suffices unless this last
case occurs alone. Then the cover is empty and $T$ misses the whole
veto union, so the second test gives $|T|\le C-h_x-1$. This proves
the theorem. In particular at maximum order the sum in (2) cannot
exceed $|Z|$. One may enlarge several fibres to overcome a shortfall
even when no one enlargement pays.

## 2. Exactly what the remaining veto problem asks

Fix a label eligible for enlargement under (1). For an independent
list $V\subseteq E-N_H(x)$ its least required omission set is
$N_H(x)\cap N_H(V)$. Larger omissions are unnecessary for the
two tests since restoring these contacts preserves bare vetoes and
the test using retained original blockers only becomes easier.
For the staircase budgets $0,0,1,\ldots,h_x$, the precise test is
therefore a transversal of the singleton tight sets outside $J$
partitioned into independent lists with these respective bounds on
their common neighbours with $x$. Repeated veto points can be
assigned to just one list for this budget test.

At equality $\sum h_x=|Z|$ in a maximum-order graph, **every** such
list family must leave one actual tight set through $x$ avoiding all
lists together, provided (1) admits this one enlargement. This uses
no extremal tie-break on the output. With $h_x=0$ even two free
lists are available. With positive $h_x$ the two full neighbourhoods
can protect the partial selections while the other rows reach points
at distance two. The next example uses that freedom.

## 3. An unbounded separation at the singleton price

Take any integer $h\ge3$, $t=2h+4$. Start with five independent
classes $A_0,\ldots,A_4$ of size $t$, complete between consecutive
classes cyclically and with no other edges. Choose $x\in A_0$,
$y\in A_1$, $w\in A_2$, $v\in A_3$. Remove $xy$. Keep exactly
$h$ neighbours of $w$ in $A_1$, including $y$, and exactly $h$
neighbours of $v$ in $A_4$. Leave all other pairs unchanged.
Use $J=\{x,y\}$. The graph is triangle-free.

An independent set occupying three or more classes must occupy
a consecutive pair. On $01$ this forces just $x,y$ there and
allows only class 3 additionally, giving at most $t+2$. On $12$
it forces just $w$ in class 2, excludes $y$ and hence class 0,
and excludes class 3. It has at most $2t-h+1$ points. On $34$
it forces just $v$ in class 3 and excludes classes 2 and 0,
again giving at most $2t-h+1$. The other consecutive pairs are
complete. Thus $C=2t$ and the only maxima are the five unions of
nonconsecutive classes. Through both labels the deficit is exactly
$q=t-2$, so $\max_{A\subseteq J}(q|A|-\delta(A))=q$.

**Two failed alternatives.** For any exterior deletion, the surviving
parts of $A_0\cup A_2$ and $A_1\cup A_4$ are disjoint independent
sets. They accommodate all full copies of $x$ and $y$ respectively.
Adding their two cap inequalities shows that total extra copies
cannot exceed the deletion size. Also no independent row meets all
five maxima. Its occupied classes would have to contain three
consecutive classes, since the complement contains no nonconsecutive
pair. The only possible consecutive triple avoiding a complete
consecutive pair is $012$, ruled out by $yw$. Thus a single new
site on any independent row fails with the old graph unchanged.

**Paid operation.** Delete $h$ ordinary points of $A_0$ other than
$x$. Set $h_x=h$, $b_x=1$, $h_y=b_y=0$. Through $x$ without $y$
the only tight sets of size $2t-h$ are the surviving $02$ and $03$
unions, by completeness from $x$ to classes 1 except $y$ and 4.
The joint deficit $t-2$ suffices. Use $h$ full rows at $x$ and two
more with vetoes $\{w\},\{v\}$ respectively. Their required omissions
have sizes $h-1,h$ and lie in disjoint classes. These fit even the
staircase budgets. Both vetoes together hit the two tight sets.
Equation (2) gives order $5t+1$ at cap $2t$, with the surviving
$14$ maximum certifying equality of the cap.

**Row cost at that deletion.** Keep $y$ unchanged. Even allowing
arbitrary independent rows for the $x$ sites, if every row drops
fewer than $h-1$ surviving neighbours of $x$, every row misses the
surviving $02$ union outside $x$. Indeed each such point has at least
$h-1$ common neighbours with $x$ in the exterior. All sites can then
accompany those $2t-h-1$ points, so at most $h+1$ sites fit.
This rules out a fixed omission allowance per row even when the
number of rows grows.

The separation concerns a particular pair of labels and the stated
moves. It does not supply the large packet of a hypothetical failure.
At Ramsey order we still need a common deletion and enough affordable
transversals in Section 2, or a different conversion. This is a paper
proof with [finite checks](staircase_returns.py).
