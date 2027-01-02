# Returning a hub through two partial rows

At maximum order let $h$ be a vertex and take $r$ centres at
pairwise distance at least three, also at distance at least three
from $h$. Suppose the marked link at $h$ is three-colourable.
**Each centre may independently forbid one colour.** There are
then $r-1$ internally disjoint three-edge paths from $h$ to distinct
centres, respecting those prohibitions on the first step. Originally
bare first steps are always permitted.

No colouring of the centre links is needed. If two centres each
reach just one first step, both marked, those steps must lie on a
common pentagon in the link, in a component of chromatic number
at least four. This last conclusion makes no colouring assumption.

The mechanism combines the two-copy veto of
[BipartiteVeto](BipartiteVeto.md) with the cross edges of
[CrossSites](CrossSites.md). Each copy keeps a whole centre link.
The two copies together clear enough of the hub link. Unlike a
common bipartite veto, the cleared sets may differ by centre.

## 1. An order construction without a colouring hypothesis

In a four-clique-free graph $G$ at safe cap $c$, let $h$ and
the centres $D$ be as above. Safety forbids triangles and bare
edges. Write $r=|D|$. Make any deletion $Y$ outside $D+h$,
leaving exterior $W=V(G)-(D\cup\{h\}\cup Y)$. Freeze all bare
statuses in $G$. Write
$$
 R_i=N_G(i)\cap W,\quad A=N_G(h)\cap W,\quad
 B=\{x\in A:hx\text{ bare in }G\},\quad L=G[A-B].
$$
The $R_i$ are pairwise disjoint and disjoint from $A$. A point
of $A$ is reached by $i$ if it has a neighbour in $R_i$.

For each $i$ choose two subsets $U_i^0,U_i^1$ of $A$ containing
no point reached by $i$. They need not cover $A$ or be independent.
Require the following.

* Every point of $B$ occurs in at least one of the two sets.
* Each edge of $L$ either lies inside one set or has an endpoint
  isolated in the graph induced by one set containing that endpoint.
* For every distinct $i,j$, at least one of
  $U_i^0\cap U_j^1,\ U_j^0\cap U_i^1$ is empty.

Then one can build a graph at cap $c$ of order
$$
                        |G|+r-1-|Y|.                              \tag{1}
$$

Keep $G[W]$. Give $i$ two nonadjacent copies, with respective
rows $R_i\cup U_i^a$ for $a=0,1$. Join copy zero of $i$ to copy
one of $j$ for $i\ne j$ whenever their veto sets are disjoint.
The copy graph is bipartite and adjacent rows disjoint. Thus
these cross edges stay bare. Within each row the two parts are
anticomplete. Both are triangle-free, and edges inside them
had tips in $G$, respectively $i$ and $h$. Hence there is no
four-clique and no originally bare exterior edge gains support.

The exterior part $T$ of an output safe selection is safe in $G$.
For each represented centre it can take that centre back. A bare
neighbour is isolated in the centre part of its row and contacts
to it stay bare. A selected link edge would give a triangle with
the selected copy. At most one centre can occur twice, by the
third condition. If one does, $T$ also takes $h$ back. It misses
$B$ and cannot select any edge of $L$ by the first two conditions.
All these returns are simultaneous by independence. Counting gives
(1), including when no centre is represented twice.

Consequently at order $L(c)-k$, where $L(c)$ denotes maximum order
at safe cap $c$, every successful choice costs
$$
                         |Y|\ge r-1-k.                            \tag{2}
$$
At the least failing cap $C$ use $k=0$ on a maximum-order graph.
At $c<C$ one can use $k=M(c)-|G|$ by smaller-cap comparison,
with $M$ the triangle-free Ramsey order. No mark tie is claimed.

## 2. A different omitted colour at each centre

Fix a proper three-colouring of the marked link at $h$ before
deletion. Use colours modulo three. For each centre prescribe
any colour $a_i$ and keep only the three-edge paths
$h,x,z,i$ with $hx$ originally bare or $x$ of colour other
than $a_i$. Then **the maximum number with disjoint interiors
is at least $r-1-k$**, even if the centres need not be distinct
in this first count.

Indeed take the bipartite graph of their middle edges, between
the hub link and the disjoint centre links. Delete a minimum
vertex cover $Y$. In the remainder give centre $i$ colour
$a_i+1$ and $B$ on side zero and colour $a_i+2$ on side one.
These are independent and unreached. They meet every blocker.
Two opposite intersections could both be nonempty only if
$a_i-a_j$ were both $1$ and $-1$ modulo three. Thus (2) and
the bipartite matching theorem give the claim.

In fact **distinct centres** can be required. On any nonempty
subfamily $D'$ delete all hub steps of the allowed paths ending
there. By the same proof with just $D'$ this costs at least
$|D'|-1-k$. Hall's theorem with $1+k$ universal dummy steps
gives a matching of at least $r-1-k$ centres to distinct actual
steps. Choose any middle witness $z$ for each. These witnesses
are distinct and outside the hub link by the distance conditions.

More generally, after deleting any $Y$ one may colour the
surviving marked link afresh. At most $|Y|+1+k$ centres reach
no surviving bare step and only a monochromatic set of marked
steps (possibly empty), for **each** such colouring. This follows
by applying (1) just to those centres. Unopened centres are
outside the relevant links and do not change the tests.

### Simultaneous pairs of paths

At least $(r-2-2k)/3$ distinct centres can each be given either
one path starting bare or two paths starting in different marked
colours, with all hub steps distinct across and within records.
The two paths at one centre may share their penultimate vertex.

Take a first matching as above. For every matched marked step
forbid its colour at that centre and run the theorem again.
At least $r-2-2k$ centres have both assignments. Keep just a
bare path if present, otherwise both paths. A hub step occurs
in at most two records, so the conflict graph on these records
has maximum degree at most two. Greedy three-colouring suffices.
The penultimate vertices present no additional conflicts across
centres. All witnesses are from the same graph.


## 3. When the link has arbitrary chromatic number

For a set of centres suppose their reached points together form
$H\subseteq V(L)$ with $H$ and $N_L(H)$ both independent. In
particular none reaches a bare step. Give every centre
$$
          U^0=B\cup N_L(H),\qquad
          U^1=V(L)-(H\cup N_L(H)).
$$
The first veto is independent. An edge missing it lies wholly
in the second veto, which may retain triangles with its copy.
The two vetoes are disjoint and unreached. Thus there are at
most $|Y|+1+k$ such centres.

Now take $k=0$, no deletion, and two centres reaching just
$x$ and $y$ respectively, both marked. They cannot coincide,
by the preceding test on a singleton. They must have a common
neighbour in $L$. Otherwise for each centre use its own version
of the displayed rows with $H$ its singleton, putting $B$
on the **second** row for both (bare neighbours are isolates).
The two first rows are disjoint. Swap the two rows of one
centre so these become opposite, supplying the one needed
cross edge. This contradicts (1).

Thus $x,y$ are nonadjacent by triangle-freeness. Applying the
common test to $\{x,y\}$, some edge joins their two
neighbourhoods. Its endpoints together with $x,y$ and their
common neighbour give five distinct vertices of a pentagon.
Indeed neither endpoint can itself be a common neighbour,
again by triangle-freeness.

Even the **component** of $L$ containing them cannot be
three-colourable. Otherwise use Section 2 on this component,
forbidding the respective reached colours. Put all other
components on side zero for both centres. Such components
are unreached and anticomplete to the coloured component.
They add no opposite intersection and every edge there is
guarded, a contradiction.

More generally at slack zero, if each of $r$ centres reaches
only one marked point and nothing else, these points are
distinct, independent and pairwise on pentagons. They lie in
a single component of chromatic number at least four for $r\ge2$.
This is a restriction on arbitrarily many centres.

## 4. Full neighbourhoods can fail on every pair

Take $r\ge2$ independent centres and a hub. Give each its own
disjoint pentagon as marked link. On every pentagon edge put
a further private triangle tip. Give each centre $i$ a bare
neighbour $z_i$ and join $z_i$ to a single fixed point $x$
of the hub pentagon. For each unordered pair of centres give
each end one further private bare neighbour and join these
two neighbours. There are no other edges.

This graph is four-clique-free. The links of the designated
vertices are disjoint. Every pair of full neighbourhoods has
a bare crossing edge, so their union is unsafe. In particular
the full-union requests of [CrossSites §1](CrossSites.md)
cannot use any such pair. Nor can one meet the live cycle
edges in a single independent row on opening the designated
vertices, since the external tips persist.

Each centre reaches just $x$. The common test of Section 3
installs $2r$ sites at gain $r-1$ without any deletion.
One can replace every pentagon by any triangle-free nonbipartite
graph, keeping private tips on every edge and using a nonisolated
$x$. This separation concerns the designated opening and those
particular tests. The controls are below extremal order.

The [checks](split_hub.py) verify the physical decoder, all
omitted-colour combinations on a small link and the two path
assignments. The open issue is forcing a profiting family in
a maximum-order graph. At short distances the centre links
can intersect, and even separated centres may already have
many allowed paths. The argument does not exclude either case.
