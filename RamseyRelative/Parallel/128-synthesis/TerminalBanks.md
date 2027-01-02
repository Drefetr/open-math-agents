# A prescribed bipartition of the contact tree

Take **any** graph of maximum order at safe cap $C$. Among
independent labels, let $A,B$ be disjoint nonempty sets with
a legal joint neighbourhood on each side. A single compatible
path between the sides forces
$$
              |N(A)\cap N(B)|\ge |A|+|B|-1.                    \tag{1}
$$
In fact there is a tree spanning $A\cup B$ with **every edge
across the prescribed split**, each realized by a different
common neighbour. The path may go through other labels.
No compatibility across the split is assumed beyond that path.

The construction keeps the common points in the graph.
When a site omits some of them, other sites either restore
the full test or are absent and pay to drop the selected
omissions. A connecting tree transports the resulting gain.
This combines [PathClosure](PathClosure.md) with the reserve
idea of [ReservedSites](ReservedSites.md) on the same graph.

## 1. The installation

Let $G$ be four-clique-free, of safe cap at most $C$ and order
$L(C)-k$, where $L(C)$ is maximum order at that cap.
Safety prohibits triangles and edges without tips. Use an
independent set of labels $I$. For $D\subseteq I$ write
$R_D=N_G(D)$. Call $D$ legal if $R_D$ is safe in $G$ and
every originally bare neighbour of any member of $D$ is
isolated in $G[R_D]$. Legality is hereditary. Join labels
in $K$ when the pair is legal.

Take disjoint legal groups $A_i$ with $a_i=|A_i|\ge r\ge1$.
Use $r$ vertex-disjoint trees in $K$, each meeting each group
in exactly one vertex. Extra vertices of these trees outside
the groups are allowed. Use any triangle-free template $Q$
on $m$ vertices of independence number at most $r$. Give each
template vertex $v$ a group $i(v)$ and a row
$$
           S_v=R_{A_{i(v)}}-Z_v,\qquad
           |Z_v|\le a_{i(v)}-r.                                \tag{2}
$$
Require disjoint rows across template edges. The same group
may be used many times, with different omissions.

**Theorem.** One can gain $m-r$ vertices at unchanged cap.
In particular $m-r\le k$. Multiple installations on disjoint
label sets add their gains when their combined labels are
independent. Their neighbourhoods can overlap arbitrarily.

Remove the tree vertices and the group labels. Keep every
other vertex with all remaining induced edges. Install

* one site per tree edge, with row the neighbourhood union
  of its two ends,
* $a_i-r$ independent sites per group, each with the full
  row $R_{A_i}$,
* the template with its indicated rows.

A site sees exactly its row in the remainder. The only edges
between sites are those of the template. If the trees use $u$
vertices, the first two lines give $u-r+\sum_i(a_i-r)$ sites
for $u+\sum_i(a_i-r)$ deleted labels. This proves the count.

No triangle contains two sites. Every row is originally safe,
so the output is four-clique-free, and the old part $T$ of
any output safe set is safe in $G$, including when support
lost by label removal was restored. The selected template
sites form an independent set. A selected full row allows
return of its entire request to $T$ by the singleton and pair
tests. For a selected trimmed row, dropping $T\cap Z_v$
suffices for the same return. Indeed all original bare
contacts in the residual row remain isolated, and every
retained pair blocking a return would make a triangle with
the site. All permitted label returns coexist by independence.

Let $e$ tree sites, $f_i$ full group sites and $j$ template
sites occur. Activate each group with a full site or a
template site selected. If no group is active, the selected
forest already supplies at least $e$ distinct ends. Otherwise
return all active groups and all selected tree ends. For
each active group with no full site, drop the omissions
present in $T$ of **one** selected template site using it.
The total loss is at most
$$
                  \sum_{i\ {\rm active}}(a_i-r-f_i).
$$
The tree vertices returned number at least $e+r$. In each
tree the selected edges together with a prescribed vertex
from one active group use at least one more vertex than
the number of selected edges. Outside the trees there are
$\sum_{i\ {\rm active}}(a_i-r)$ further labels. The net
return is therefore at least $e+r+\sum_i f_i$, enough
since $j\le r$. This also proves additivity, taking the
union of all losses in the same $T$.

One can remove different common points on different sites.
There is no common deletion charge in (2). In particular
one may try $m=M(r)$, the triangle-free Ramsey order.

## 2. Two sides and the cost of a crossing

Take two groups $A,B$ of sizes $a,b$. Suppose there are $r$
vertex-disjoint paths between them in $K$. Shorten them so
that only the ends are in $A\cup B$. For
$X=R_A\cap R_B$ with $|X|\le a+b-2r$, split $X$ into two
omission sets of sizes at most $a-r,b-r$. Take $Q=K_{r,r}$
with one trimmed row per shore. Section 1 gains $r$.

Thus if $r>k$ then
$$
                    |X|\ge a+b-2r+1.                             \tag{3}
$$
More generally let $\lambda$ be the maximum number of such
paths. For disjoint systems as above the following quantities
sum to at most $k$:
$$
       \min\left\{\lambda,\,
        \max\left(0,\left\lfloor\frac{a+b-|X|}{2}\right\rfloor
        \right)\right\}.
$$
Use only systems with positive gain. The chosen paths must
avoid all other systems' labels. The terms can also be tested
after a common preliminary deletion, increasing $k$ by its
size and computing everything in the intrinsic remainder.

At maximum order $r=1$ proves (1). Every nonempty
$U\subseteq A,V\subseteq B$ also satisfies
$$
              |N(U)\cap N(V)|\ge |U|+|V|-1.                     \tag{4}
$$
Indeed each side forms a clique of $K$, so all these labels
are in one component. A path for the smaller test may pass
through labels left out of it.

**Prescribed tree.** Give every pair across $A,B$ the list
of its common neighbours as colours. In any partition into
$l\ge2$ nonempty parts take one representative per part,
using both sides. This is possible since some cross pair
lies in distinct parts. By (4) at least $l-1$ distinct
colours cross the partition. The rainbow forest formula of
[PrescribedForests §2](PrescribedForests.md) gives a spanning
tree with distinct colours. The corresponding subdivided
tree is in $G$ with interior outside $I$. In contrast to
[TreeContacts §4](TreeContacts.md), no edge inside a shore
is used. If the whole label set is legal this works for
**every prescribed bipartition**, separately.

The degree of concentration is substantial. For a legal
set of size $p\ge2$, deleting any $p-2$ outside points still
leaves its graph of common neighbours connected, since every
nontrivial cut had at least $p-1$ different crossing points.
The witnesses counted here are the original contacts.

## 3. What equality forces

Assume $k=0$ and $|X|=a+b-1$. For **each** $a$-subset
$D$ of $X$ there is an original maximum $S$ containing $A$
such that $(S-A)\cup D$ is also an original maximum, with
$S-A$ disjoint from $D$. The symmetric statement holds for
every $b$-subset and $B$.

Use one path and one template edge, omitting $D$ on the
$A$ side and $X-D$ on the other. This exceeds (2) by just
one on the first side. The graph has one extra vertex, so
a safe selection of size $C+1$ exists. In the proof above
the only possible shortfall requires the first template site,
no full $A$ site and all $a$ points of $D$ present. The other
template site cannot occur. The construction returns an
original safe set of size at least $C$ after dropping $D$,
containing $A$. It therefore has size $C$.

To exchange back, keep the old part including $D$. All
returns outside $A$ were certified by full rows on the
original old part, so they remain possible. This gives the
second maximum. The maxima may depend on $D$. In particular
these are actual simultaneous exchanges in the original
graph even when the path has many intermediate vertices.

## 4. Dropping a rank at the hub

Take [ClosedRequests §1](ClosedRequests.md) with its fixed
assignment of triangle tips on the active labels $P$. Use
its legal requests, meaning rows safe in $G$ whose passing
test implies every assigned requirement on the request.
All rows are on the same exterior $W$. We can now allow
adjacent labels. When a selected trimmed row loses $Z_v$,
$T-Z_v$ passes its full test. This uses only that old isolates
remain isolates and retained edges are still tested.
Assignments guarantee simultaneous returns.

In disjoint systems of §1 use **$r+1$** trees and full sites
in number $a_i-r-1$ on each group. Keep template independence
at most $r$ and omission budgets $a_i-r-1$. For any nonempty
selection the return beats the number of selected sites by
at least one. With active groups this follows from $r+1$
tree credits. With tree edges alone it follows from the
forest. Each system on $p$ labels supplies
$p-1+(m-r)$ sites. A connected system can absorb additional
labels one by one along legal pairs to the included region.
Each selected extra site adds a distinct child label and,
if no original site occurs, the selected forest contributes
at least one additional label.

Use ordinary tree components on the leftover labels or
combine with the constructions of ClosedRequests as there.
With only ordinary trees left, let $l$ count all systems
and leftover tree components including singletons. In the
empty selection return the hub. Thus the order at cap $C-1$
is at least $n-1-|Y|-|Z|-l+\sum(m-r)$. At a maximum-order
first failure,
$$
        |Y|+|Z|+l-\sum(m-r)\ge n-M(C-1)-1.                      \tag{5}
$$
Here $M$ is triangle-free Ramsey order. For two groups
$r+1$ disjoint connecting paths and intersection size at
most $a+b-2r-2$ suffice for gain $r$ over the ordinary
component count. For $r=1$ this recovers a complete
component even if every pair of rows meets.

## 5. A separation with compulsory common points

For $t\ge2$ use $t$ blocks each with two groups of $a\ge3$
labels. Join all labels to $h$, and join one label of the
first block to one of the second to mark the hub. Use no
other link edges. Each block has a bare neighbour of $h$.
Add the following exterior vertices only.

* Give each label a private leaf. Give each block $2a-4$
  independent common neighbours seeing exactly its labels.
* For each pair of groups in different blocks put $t$ separate exterior edges.
  Join the labels of one group to one end of each edge,
  and the other group to the opposite end.

The only triangle uses $h$ and the link edge. The exterior
edges and all label contacts to the exterior are bare.
The cap is one plus exterior safe rank, by returning $h$
in one direction and replacing selected labels by absent
private leaves in the other. Each block has a legal full
row, the union of its label neighbourhoods on the exterior.

Within a block the group rows now meet in exactly $2a-4$ points.
Take two disjoint paths of one edge between its groups,
$r=1$, and split the common points equally for the two
ends of the template edge. The output loses only $h$ and
drops the cap by one. The exterior alone attains that cap.

Compare the untrimmed closure test of ClosedRequests §1 with
its local bare-singleton rule. With fewer than $t$ payments
no row can request labels in different blocks, since a
surviving bare exterior edge would have to lie in the row.
In each untouched block every nonempty request must include
**all** its common points as isolates. Thus no internal
site edge is possible. If every site there is kept, the
closure of a bare neighbour stays in the block and fails
the test. Counting missing sites too, the old bill is at
least $t$. This compares sufficient tests at one hub. The
examples lie below first-failure order.

[Checks](terminal_banks.py) exercise the actual returns,
contact splits and template count. The unresolved issue is
whether sufficiently large groups and connecting trees with
affordable intersections must exist in an extremizer.
