# Combining returns that remove all tips together

There is a common small transversal for cheap groups of pivots in
a least failure. Groups can use different deletion lists. They can
overlap, have edges between them and even form triangles across
three groups. The finite bound uses no asymptotic independence
estimate.

## 1. Result

Work in one four-clique-free $G$ of order $n>M(C)$ at the least
failing cap $C$. Safety excludes triangles and bare edges (edges
on no triangle). Write $M(j)=R(3,j+1)-1$, $M(0)=0$ and
$$
    1\le r\le C,\qquad B=n-M(C-r),\qquad d=\Delta(G)\le C .
$$
The degree bound holds since every neighbourhood is safe. Returning
$r$ points to every intrinsic safe selection of a remainder obtained
by deleting fewer than $B$ points contradicts smaller-cap comparison.

A group is a nonempty safe set $P$ with a bill $Y\supseteq P$.
Require the following conditions in the original graph.

* Put in $Y$ every bare neighbour of $P$ and every tip of each
  edge inside $P$.
* If $xy$ outside $Y$ has a tip in $P$, **all** its tips must
  belong to $P$.

For an independent group take its bare neighbours and a vertex
cover of the edges whose tip sets meet both $P$ and its complement.
The same rule with the compulsory points above works for safe groups.
This extends the individual lists of [IndependentPrices](IndependentPrices.md).
It is more restrictive than the [universal return](ReturnBudget.md)
that can put other tips in $Y-P$ instead. This distinction matters
in the counting argument.

**Common transversal.** Fix $0<\epsilon\le1/2$. There is one
set of at most
$$
 \boxed{\quad K_\epsilon\left(B+r\sqrt d+\frac{dr^2}{B}\right)\quad}       \tag{1}
$$
vertices meeting every $P$ admitting such a bill with
$$
          |P|\le\epsilon r/8,\qquad
          |Y|\le(1-\epsilon)(B/r)|P| .                              \tag{2}
$$
One can take $K_\epsilon=256/\epsilon^2$. In fact (1) bounds the
total fractional packing mass measured in vertices. Thus outside
one exception set every small safe group must pay nearly the
average price at the **same larger drop** $r$, even if returning
that group alone does not pay at its own drop.

At Ramsey order, if $B=o(n)$ then (1) is $o(n)$. Indeed
$B\ge M(r)$ by disjoint union, so the last term is
$O(C\log(r+2))$ by [Ramsey growth](RankLoss.md), and
$r\sqrt d\le C^{3/2}$. In particular this holds for
$r=o(C/\log C)$ since $B\le r(C+1)$ by successively deleting
closed neighbourhoods to return one vertex at a time (or stopping
when the graph is empty). There is no regularity hypothesis on
successive Ramsey jumps. For bounded $r$ the group size restriction
may make the statement vacuous.

## 2. Combining arbitrary active groups

Use an indexed family $(P_i,Y_i)$, allowing overlaps and repetitions.
When a subfamily is activated delete the union of its bills.
For each active $i$ retain as candidates only
$$
              P_i-\bigcup_{j\ne i\ {\rm active}}Y_j .
$$
This loses at most $\sum_{i\ne j}|P_i\cap Y_j|$ over active ordered
pairs. Candidates now have unique indices. A bare edge between
different indices is impossible. A triangle on candidates of
exactly two indices is impossible, since the third point belongs
to the bill of the repeated index.

The following prices are fixed **before** activation.

* For $i<j$ let $x_{ij}$ count distinct points $x$ outside
  $Y_i\cup Y_j$ completing a triangle with $u\in P_i-Y_j$,
  $v\in P_j-Y_i$. Pay these points for each active pair.
* For $i<j<k$ consider the triangles with one point of each
  group outside the other two bills. Project each triangle onto
  the edge between a fixed pair of the three indices. Discard one
  endpoint of every distinct projected edge from the candidates
  for each active triple. Let $l_{ijk}$ be the least number of
  distinct edges over the three choices. A smaller transversal
  of those triangles can also be used.

The additional payments lie outside the candidates or are already
deleted. Discarded candidates stay deleted. All remaining candidates
can return simultaneously to any intrinsically safe selection of
the final remainder. Indeed they are safe by the triple step.
Two candidates with a common exterior tip are covered by a bill
or the pair step. For one candidate and two exterior vertices an
opposite edge would have lost **all** its tips in that candidate's
group and is therefore bare. This proves the return claim even
if only a subset of the candidates is used.

## 3. An exact-input sufficient test

Take rates $0\le p_i\le1$ and set
$$
\begin{aligned}
 A&=\sum_i p_i|P_i|,& D&=\sum_i p_i |Y_i|,\\
 X&=\sum_{i<j}p_i p_j x_{ij},&
 L&=\sum_{i\ne j}p_i p_j |P_i\cap Y_j|
             +\sum_{i<j<k}p_i p_j p_k l_{ijk}.
\end{aligned}
$$
Let $t$ be the largest size of a fractional group, zero if none.
For $A-t\ge r$, a first failure requires
$$
           \boxed{\frac{L}{A-t-r+1}+\frac{D+X}{B}\ge1.}             \tag{3}
$$
To see this, move two fractional coordinates in opposite directions,
preserving $A$, to a random endpoint of their allowed segment so
that both means are unchanged. Any square-free monomial has
nonincreasing expectation since on this line it is concave.
Repeat until at most one fractional coordinate remains and round
it down. The active mass is at least $A-t$ and the expected two
losses are at most $L,D+X$. If (3) fails, some outcome loses
fewer than $A-t-r+1$ candidates and spends less than $B$.
In fact one may always choose the endpoint minimizing the displayed
objective with its **initial denominators**. This derandomizes the
test. No rounding theorem or compatibility of independent draws
is assumed.

## 4. Charging by loads instead of counting triangles

Let $b_v=\sum_{i:v\in P_i}p_i$, $b=\max b_v$. The key estimates are
$$
                  X\le bdA/2,\qquad L\le bD+b^2dA/6 .              \tag{4}
$$
For an edge $ux$ the total rate of groups $j$ with both ends
outside $Y_j$ and a tip in $P_j$ is at most $b$. Indeed every
such group contains the **same** arbitrary tip of $ux$. If there is
no tip the sum is zero. This is where paying for the other tips
by deleting them outside the group could break the proof.

For each pair charge at $x$, choose one witnessing triangle.
Count it twice, once from each group. Given $i,u\in P_i$ and
$x\in N(u)$ the possible opposite groups have total rate at most
$b$ by the edge observation. This proves the first bound.
The ordered intersection loss is at most $\sum_j p_j\sum_{v\in Y_j}
b_v\le bD$. For the triples use the mean of the three projection
sizes. For each unordered physical edge $uv$, fix its endpoint
order. The rates of choices of the first two groups multiply to
at most $b_u b_v$ after summing. The rate of possible third
groups is at most $b$. Thus the triple term is at most
$b\sum_{uv\in E} b_u b_v/3\le b^2 dA/6$. Multiple tips from
one group cost only once per projected edge.

## 5. Packing proof of (1)

Consider any fractional packing of (2) with weights $w_i\ge0$
and $\sum_{i:v\in P_i}w_i\le1$. Put $N=\sum_i w_i|P_i|$.
Suppose $N>K_\epsilon(B+r\sqrt d+dr^2/B)$. We can assume $d\ge1$
since the edgeless graph cannot fail. Put
$$
             A=(1+\epsilon/4)r,\qquad p_i=A w_i/N .
$$
These are valid rates with $b\le A/N\le2r/N$. We have
$A-t-r+1\ge\epsilon r/8$ and $D\le(1-3\epsilon/4)B$.
By (4) the excess over $D/B$ in (3) is at most
$$
    \frac{16B}{\epsilon N}
     +\frac{32dr^2}{3\epsilon N^2}
     +\frac{2dr^2}{NB}<3\epsilon/4 .
$$
This contradicts (3). Finally take a maximal disjoint family.
Its union hits every eligible group and its order is at most the
fractional bound, giving (1).

The same argument after a common deletion of size $z<B$ uses
$B-z$ and the induced graph with all statuses recomputed. Even
with no preliminary deletion the result only forces a transversal.
It does not show that enough cheap groups must exist.

## 6. Allowing payments by alternative tips

For the full [ReturnBudget](ReturnBudget.md) rule, specify
$P_i\subseteq T_i\subseteq Y_i$. Keep the compulsory points as
before. For each edge outside $Y_i$ tipped by $P_i$ require all its
tips to lie in $T_i$. The choice $T_i=Y_i$ permits any universal
return of a safe group, since otherwise the supported pair alone
would block it. The final remainder always excludes the entire
bill, so §2 and (3) still hold.

Put $a=\max_v\sum_{i:v\in T_i}p_i$. The same edge observation
with a fixed tip in $T_j$ gives
$$
              X\le adA/2,\qquad L\le bD+ab dA/6 .
$$
In particular (1) still bounds $\sum_i w_i |P_i|$ when the
fractional packing capacities are on the $T_i$. A bound
$|T_i|\le h|P_i|$ gives a transversal of the $T_i$ of order at
most $h$ times (1) by taking a maximal disjoint family of $T_i$.
It need not hit the returned points themselves. This allows
different extra tip deletions per group and charges only the
ones used to justify loss of support.

There is a second extension keeping the transversal on $P_i$.
If every edge $uv$ has at most $h$ tips, the possible opposite
groups all meet its tip set in a returned point. Their total rate
is at most $hb$, regardless of $T_i$. Thus (1) on $P_i$ holds
for unrestricted bills with $d$ replaced by $hd$ on the right,
even if the bills themselves have unbounded overlap. It is enough
to bound the number of tips on edges used in the pair and triple
counts.

## 7. Why singleton lists can miss

Here is an order-matched control. Take large $C$, let $m$ be the
largest multiple of six at most $C^{2/3}$, $r=3m/2$,
$n=M(C)+1$ and $B=n-M(C-r)$. Use an unbounded subsequence with
$B=O(rC/\log C)$ as in [IndependentPrices §5](IndependentPrices.md)
(the same telescoping works with this step function).
Also $B\ge M(r)+1\gg m$, with $B/m$ tending to infinity.

Take $m$ pairs $P_i=\{a_i,b_i\}$. For each pair build a private
complete bipartite graph with shores of size $h=\lceil 3B/m\rceil$,
joining both pivots to every vertex of this graph. Add disjoint
triangles partitioning the $a_i$. Pair off the $b_i$ and complete
each pair to a triangle by its own fresh vertex. No further edges
touch this construction. It has order $O(B)=o(n)$, so pad to $n$
by a disjoint trimmed triangle-free Ramsey extremizer. The graph
is four-clique-free. It already has a safe excess and is only a
comparison of certificates at this designated pool.

Every $P_i$ works with $Y_i=P_i$. The private bipartite edges lose
both tips, and opposite edges in the added triangles lose their
unique tips. With all groups active, $D=2m$, $X=3m/2$, $L=m/3$,
$t=0$. Equation (3) is violated for large $C$. Here $X$ includes $m$ charges for
third points of the $a$ triangles already deleted in other bills.
Both kinds of
interaction are real. The full returned pool contains triangles,
and even after sacrificing one $a$ per triangle one must address
every exterior tip of a selected $b$ pair to return all the rest.

In contrast choose any $r$ pivots here and allow a common preliminary
deletion avoiding those pivots. At least $r-m=m/2$ whole pairs
remain among the requested points. For either singleton of such
a pair every surviving private bipartite edge retains the other
tip. The preliminary deletion and the singleton lists combined
must therefore cover that private graph, costing at least $h$
distinct vertices per whole pair. This exceeds $B$ even charging
the union only once. The comparison concerns simultaneous
singleton lists with the same requested rank, without ruling out
different openings.

[Checks](tip_batches.py) exercise the deterministic combination,
the edge counts, rounding and both kinds of interaction.
