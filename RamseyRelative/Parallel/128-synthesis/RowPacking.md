# Packing different contact rows against one conditional payment

A single row that covers all the requested neighbourhoods can be
too expensive. Instead install several sites with different rows.
A selection using several sites can use the best of their rows
**separately for each requested vertex**. A further row may supply
the strongest bound on the rank after the exchange.

This gives an exact partition formula for the number of sites
certified by these prices. It applies to safe requests of arbitrary
size and includes actual triangles. For a pair, different splits
of one vertex cover budget give different sites. Section 5 gains
order even when the short paths suffice for all the quotas of
[DeficitRoutes](DeficitRoutes.md) and the uniform deficit cannot
fund a gain with identical rows.

## 1. One graph and one exchange

Use a four-clique-free graph $G$ of order $n$ and safe rank at most
$C$. Original safety excludes bare edges and triangles. Fix a
nonempty safe request $A$ and a deletion $K$ outside it. On $G-K$
we may add edges inside $A$, requiring that the result $H$ be
four-clique-free and that no surviving originally bare edge acquire
a tip. With no additions these conditions hold automatically.
Let $b$ be an integer lower bound on the number of points of $A$ absent
from every subset of $A$ safe with the statuses in $H$. For example,
join two nonadjacent
requested vertices with no surviving common neighbour by a bare edge
and use $b=1$. We can always take $b=0$ with no additions.

Take a finite nonempty menu $\mathcal J$ of rows $J$ outside
$A\cup K$, each safe in **$G$**. A set of surviving exterior
points is compatible with $J$ if it misses the isolated vertices
of $G[J]$ and contains no edge of $G[J]$. Define
$$
 h_J=C-\max\{|S|: A\subseteq S\subseteq V(G)-K,\ S\text{ safe in }G,
                       \ S-A\text{ compatible with }J\}.          \tag{1}
$$
The maximum includes $A$ itself. In particular one may use just
the uniform original deficit through $A$ as a lower bound.

Group the original forbidden cliques touching $A$ and avoiding $K$
into any fixed list of families $i=1,\ldots,r$. Project each clique
to its nonempty part outside $A$. For each row use nonnegative
integer costs $d_i(J)$ such that on **any** originally safe exterior
selection compatible with $J$, deleting at most $d_i(J)$ of its
points breaks all fully present projections in family $i$. For
example take the worst minimum transversal on such selections.
Or simply pay for one fixed cover of the projections that the row
does not already exclude. A family can collect all obstructions
at one pivot, or any other common obligations. Triangles involving
two requested vertices give singleton projections.

For a nonempty list $I$ of rows, repetitions allowed, put
$$
        f(I)=b+\max_{J\in I}h_J-\sum_i\min_{J\in I}d_i(J).          \tag{2}
$$
Integer lower bounds on $h_J$ may be substituted throughout.

**Order construction.** Choose a multiset of rows such that
$|I|\le f(I)$ for every nonempty submultiset. On $H$ add one
site per occurrence seeing just its row, all sites independent.
The resulting graph has rank at most $C$ and order
$n-|K|+\#\{\text{sites}\}$.

Indeed each row is triangle-free and cannot supply a new tip to
an originally bare edge. The sites avoid $A$, so neither a new
edge inside $A$ nor any other edge touching $A$ gains a site tip.
This proves four-clique exclusion, original safety of the old
part of a selection, and preservation of the bound $b$ on missing
requests. In detail the old part may contain a newly bare edge
of $H$ re-marked by a site outside $A$. For this reason **require
$b$ to hold on the restriction to $A$ alone**, with the bare
statuses in $H$ and triangles there. Such a bound always survives.

If the selection uses sites $I$, its old exterior is compatible
with every corresponding row. For each family choose a cheapest
one of those rows and take its deletions on this same exterior.
Unite the deletions and fill all of $A$ in the original graph.
The result is originally safe and remains compatible outside $A$
with every row in $I$, since compatibility survives restriction.
Its order is at most $C-\max_I h_J$. At least $b$ old points were
added and at most $\sum_i\min_I d_i$ removed. Thus (2) pays for
all selected sites. With no selected site original safety suffices.
This proof never glues two different maximizing selections.

## 2. Exact site count for the price test

For the menu of distinct rows define
$$
 \boxed{\displaystyle
       P=\min_{\mathcal P\text{ partition of }\mathcal J}
                    \sum_{B\in\mathcal P}\max(0,f(B)).}           \tag{3}
$$
Then $P$ is the **maximum** number of sites obeying (2) on all
submultisets. In particular
$$
                 n+P-|K|\le L(C),                                \tag{4}
$$
where $L(C)$ is the maximum order at cap $C$. At maximum order
$P>|K|$ would be a contradiction. This also works in a smaller-cap
remainder with the corresponding slack $L(C)-n$.
The optimality claim concerns the displayed decoder inequalities,
not all possible wirings or even all safe choices of these rows.

**Proof.** Each block of any partition bounds the number installed
from it, by monotonicity of $f$ on nonempty sets. Conversely keep
adding any occurrence allowed by all tests until none can be added.
The total test bounds the size, so this terminates. Call a nonempty
sublist tight when equality holds in (2). Two tight sublists sharing
an occurrence have tight union. In fact
$$
        f(I)+f(I')\ge f(I\cup I')+f(I\cap I')
$$
on intersecting lists, since each nonconstant term is a maximum
of a row score (use $-d_i$). Feasibility and addition of counts
force equality throughout. Occurrences have distinct indices here.

Every installed occurrence belongs to a tight sublist. Otherwise
adding a duplicate is possible: a violated test with the new copy,
after removing it, must already be tight by integrality and
monotonicity and have unchanged price on adding the copy. If the
old occurrence was absent from that tight test, adding the old
occurrence would already violate feasibility. A singleton violation
is impossible for an installed type. Thus the maximal tight
sublists partition the installed occurrences, with all copies of
one type in a single part by the same argument.

For each uninstalled type with positive singleton price, failure
to add it likewise gives a tight sublist whose price is unchanged
upon adjoining it. Assign the type to the containing maximal tight
part. No maximum of the individual row scores rose on adjoining
that type, so none rises in the larger part or when all assigned
types are adjoined together. Use singleton parts for all remaining
types, at cost zero. This partitions the menu with total cost equal
to the number installed, including the case of an empty installation.
In particular **every** maximal feasible installation attains (3).

## 3. The replacement bill for a comparative payment

Fix a safe reference $R$ disjoint from $A$, and let $p_R(A)$ be
the minimum omissions from $R$ to admit $A$ in $G$. For each row
let $w_J$ be the largest number of points outside $R\cup A$ in
any selection allowed in (1). Restriction to $R$ gives
$$
                  h_J\ge p_R(A)-|A|-w_J .                         \tag{5}
$$
One may bound $w_J$ above using only the exterior, keeping the
compatibility condition. No maximum achieving the price in $R$
has to coexist with that exterior. For the comparison in
[OrientationGap](OrientationGap.md), choose $A=Y\subseteq T$
attaining $H_T$, so $p_R(A)-|A|=H_T+d$. This choice is nonempty
when the right side is positive. It gives the actual score to
which (5) applies, with no requirement that all of $T$ be returned.

At maximum order take any minimizing partition in (3), using the
actual deficits (1), and write $s_B=\max(0,f(B))$. By (4)
$\sum_B s_B\le |K|$. For **every** row $J$ of a part $B$,
$$
 \boxed{\displaystyle
        w_J\ge p_R(A)-|A|+b-s_B-\sum_i\min_{J'\in B}d_i(J').}      \tag{6}
$$
In fact a maximum in (1) itself supplies that many outside points.
This follows by rearranging (2) and (5). The strongest removal
prices of the entire part apply to every row in it. One cannot
pay the deletion budget afresh for each part. Equivalently if
every partition exceeds the budget using the lower bounds (5),
the installation gives an order gain.

The missing universal step is real. Even when the orientation
theorem supplies $H_T+d=\Omega(C/\log C)$, an exterior may supply
that many compatible replacements. In particular $T$ itself can
already do so on rows compatible with $T-A$ if it survives.
The order theorem does not infer an intrinsic deficit from a
comparative payment alone.

## 4. Two pivots and an interval formula

Take nonadjacent $o,x$ with no common neighbour after deleting $K$.
Add $ox$, so $b=1$. Let $h$ be any nonnegative uniform integer lower bound on the
original deficit through both, and take two families, one per pivot.
A row of costs $u,v$ has the integer interval
$$
                           [u,h-v].
$$
For these uniform prices $P$ is exactly the number of distinct
integers covered by the intervals. Indeed $f(B)$ is the number of
integers in the hull of the nonempty intervals if all are nonempty.
Empty intervals have zero singleton contribution and may be split
off. The partition into connected runs of covered integers attains
the union size in (3), and no partition can cost less. Equivalently
for each covered integer take a separate copy of any row covering
it. Every sublist spans enough integers. In particular at maximum
order at least $h+1-|K|$ of the splits must be unavailable.

Here is a graph test giving those intervals. On the surviving
neighbourhoods $U,V$ of the two pivots, take the bipartite graph
$F$ of all crossing edges. For a vertex cover $D$ use the row
$(U\cup V)-D$. It is safe since each side is in one neighbourhood
and the two remaining sides are anticomplete. Bare neighbours still
in the row are isolated there. A projected triangle pair within a
side is either excluded by the row or meets the omitted points on
that side. Thus $u=|D\cap U|,v=|D\cap V|$ suffice. The rank
construction permits different covers on different sites even if
the two original links have edges.

Suppose $F$ has minimum cover size $h$. Each distinct left count
among minimum covers gives a site. A strictly nested chain of $q$
different left shores therefore gives at least $q$ sites. If $F$
is a matching of $h$ edges, all $h+1$ splits work. More generally
start before the deletion with $m$ disjoint crossing edges and
no others, no common neighbours, and $h\le m$. Delete one end on
each of $m-h$ edges. The net gain is at least
$$
                        2h+1-m .                                  \tag{7}
$$
Thus at maximum order a matching of short paths in this setting
must have $m\ge2h+1$. If $m<h$ the full row after deleting one end
of every edge gives an immediate gain. The bare minimum-cover
count alone would only give $m\ge h+1$ from DeficitRoutes.

## 5. Separation on an unbounded family

Let $h\ge4$, $2\le t<h$, and take two hubs $o,x$ with private
leaves. Use $h+t$ paths $o,a_i,b_i,x$ with separate interiors.
On the last $t$ paths extend the middle edge to a pentagon
$a_i,b_i,c_i,d_i,e_i,a_i$ using fresh vertices. There are no
other edges. The graph is triangle-free. Here
$$
                   C=2+h+2t,\qquad m=h+t .
$$
The two pendant pairs, the first $h$ edges and the $t$ pentagons
give the upper bound. A maximum $R$ consists of the hub leaves,
the first $h$ points $b_i$, and $c_i,e_i$ on every pentagon.
Either hub occurs in a maximum individually. Through both, the
first $h$ edges contribute nothing and all pentagons can keep
$c_i,e_i$. The deficit is exactly $h$.

**Actual payment.** A disjoint $T$ consists of $x$, the first
$h$ points $a_i$, and $a_i,d_i$ on every pentagon. It has deficit
one. On $R$, $p_R(\{x\})=h+1$, so $H_T\ge h-1$. Moreover the
payment here does fund a conditional deficit by the separate
[seed test](SeedPayment.md). With $r(S)$ the largest extension
size outside $S$, put $F(S)=p_R(S)+r(S)-C$. We have
$$
 p_R(\{o\})=1,\quad p_R(\{o,x\})=h+2,\quad
 F(\{o\})=F(\{o,x\})=0 .
$$
The marginal payment minus the inserted point is $h$. These
equalities use actual selections in this graph. The example does
not need the orientation theorem to prove the payment.

**Gain.** Delete just the $t$ points $a_i$ on the pentagons.
The surviving crossing graph is a matching of size $h$.
Join $ox$ and install $h+1$ sites as in section 4. The output
has cap at most $C$ and gains $h+1-t$ vertices. For example
$t=\lfloor h/2\rfloor$ gives a linear gain.

There are $h+t$ disjoint short path interiors before deletion,
enough for the $h+1$ requests of DeficitRoutes on this pair.
Even with the chosen deletion no surviving old vertex is absent
from all maxima of the remainder before adding $ox$. With the
hubs absent use either choice on each first edge and any maximum
on each remaining four-vertex path. These cover every interior
point. Either hub can replace its leaf by choosing the nonadjacent
end of each first edge and avoiding $b_i$ on the four-vertex
paths when needed.

For any deletion of $k$ nonhub points, at least $m-k$ crossing
edges survive. Any legal single row of the cover construction
must omit at least $m-k$ points. Identical copies with the
uniform deficit and the two omission counts therefore give
at most $\max(0,h+1-m+k)$ sites, never more than $k$. Even
crediting two missing hubs instead of one cannot make this
particular count profitable since $t\ge2$. There is also a bound independent of this decoder.

**Actual ceiling for identical rows.** Allow arbitrary deletion of
$k$ nonhub points and optionally add $ox$. Attach $s$ mutually
nonadjacent sites with any one common independent row in the
remainder. Necessarily $s-k\le2$ at cap $C$. In each original
middle edge choose one vertex outside the row. In each original
pentagon choose an independent pair outside the row. Such a pair
exists since the row meets the cycle in at most two vertices and
any three vertices of a pentagon contain a nonedge. These choices
are independent across modules with both hubs absent. They give
$h+2t=C-2$ points before losing at most $k$ deleted points, and
all the sites join what remains. This proves the ceiling by counting.
It uses only the **actual** output rank. Thus the linear gain
cannot be reproduced by identical independent rows, even choosing
a row beyond the hub neighbourhoods. This comparison leaves other
rewirings and site edges open.

The family is below Ramsey order. Formula (4) uses maximum order
only to turn the explicit construction into an obstruction.

[Checks](row_packing.py) test the partition formula, split counts,
marked requests and the separation.
