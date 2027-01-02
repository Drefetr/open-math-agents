# Choosing the hub when link types coexist

There is a maximum-order extremizer and a marked hub in it
for which the full rooted tree of [CoreFibres](CoreFibres.md)
works for **every independent extension**, without a centre
type restriction or a further split hypothesis. One may
forbid any specified marked first step on three-step routes.
Two-step routes are still available.

The change from [TriangleKernel](TriangleKernel.md) is to
allow a triangle to count at just one of its corners.
Keep whole components at that corner. This makes vertices
with equal retained data interchangeable where the hub is
being split, even if their other triangles differ.

## 1. Statement and objective

Let $G$ be four-clique-free. Safety excludes triangles and
edges having no tip. At a fixed cap $C$ take maximum order
$n=L(C)>M(C)$, where $M(C)$ is the triangle-free order at
independence at most $C$. We use only the strict gap, so
every graph under consideration has a triangle.

Use the connected graph types from [CoreFibres §1](CoreFibres.md).
Mutual homomorphisms define equivalence. Fix a linear extension
of the homomorphism order on types up to order $n$, sorting by
increasing chromatic number first. A map into a connected graph
implies weakly smaller type. Ignore isolated points in links.

* Minimize the highest type $\lambda$ occurring among components
  of the full vertex links.
* At this fixed threshold write $T(w)$ for the **edge set**
  of the union of link components of type $\lambda$ at $w$.
  Group vertices with equal nonempty $T(w)$ into classes.
  Minimize their number.
* Lexicographically minimize the list of class sizes sorted
  smallest first.

All equalities of edge sets use physical vertex names. This
is a new choice at maximum order. There is at least one class.
Choose $h$ from any smallest class.

**Theorem.** Take any independent set $\{h\}\cup P$.
Write $X=N_G(h)$. Use the forbidden set $H$ from Section 2.
There is a spanning tree on these labels realized by paths
with disjoint interiors outside the labels:

* between two centres in $P$ use one common neighbour outside $X$,
* from $h$ use a common neighbour, or a path $h,x,y,i$ with
  $x\in X-H$, $y\notin X$, $i\in P$.

The hub and graph are fixed before choosing $P$ and $H$.
More generally any hub with nonempty profile works when every
centre with nonempty profile has class size at least the hub's.

## 2. Choosing the split

Let $L=G[X]$. In every nontrivial component $D$ take a smallest
induced graph $F_D$ admitting a homomorphism from $D$. It is
connected and has no nonsurjective endomorphism by minimality.
Choose $\phi_D:D\to F_D$ **constant on equal open neighbourhoods
in $D$**. This is always possible: first fold each class of
such twins onto one of its members, then apply a homomorphism
to $F_D$. The composition is onto by minimality.

In each $F_D$ take a nonempty independent subset $A_D$ whose
open neighbourhood is independent. Singletons work by triangle
exclusion in links. Put
$$
 H=\bigcup_D\phi_D^{-1}(A_D),\qquad
 U=N_L(H)\cup\{\text{isolates of }L\},\qquad
 V=X-(H\cup U).
$$
This allows any specified marked neighbour in $H$ by choosing
its image. The sets $H$ and $U$ are independent by pullback.
Each link edge meets $U$ or lies in $V$. Every component with
edges inside $L[V]$ has type strictly below $\lambda$: it
maps to $F_D-A_D$, and a map back from $D$ into that component
would give a nonsurjective endomorphism of $F_D$ by restriction
and composition. Equal nonisolated open neighbourhoods in $L$
give the same part of the split.

## 3. Transport without splitting a class

Delete $Y$ disjoint from the labels. Suppose the surviving
neighbourhoods of all labels are pairwise disjoint and every
surviving three-edge path from $h$ to a centre starts in $H$.
Write $W$ for the exterior after removing the labels and $Y$,
and $R_i=N_G(i)\cap W$. Replace the labels by two copies per
centre. Both see $R_i$ and respectively they see $U-Y$ and
$V-Y$. Join opposite copies of different centres. Keep $G[W]$.

As in [CoreFibres §3](CoreFibres.md), adjacent copies have
disjoint rows and each row has two anticomplete parts. Cross
edges are bare and no old bare edge gains support. The rows
are triangle-free, so the output is four-clique-free. A safe
selection returns every represented centre to the old exterior
selection. Each originally bare contact stays bare and each
selected pair in the centre link would form a triangle with
its copy. At most one centre occurs twice. When it does, $U$
is avoided and no edge of $V$ can be selected, so $h$ also
returns. Independence permits all returns together.

**Profile lemma.** Give an exterior survivor its old name as
origin, and both copies of $i$ origin $i$. No output component
exceeds $\lambda$. At threshold $\lambda$, empty profiles
stay empty and vertices with equal old profiles give equal
output profiles, including equality between the two copies.

To prove this, write $D_0=Y\cup\{h\}$. For an old vertex $w$
let $B(w)$ consist of the edges of $T(w)$ avoiding $D_0$.
Replace every surviving centre endpoint $i$ by both copies,
taking all lifts of each edge. This is the first part of a
candidate link. For the second part, **only if $w\in V-Y$**,
for every edge $hz\in T(w)$ with $z\in V-Y$ insert the edges
from $z$ to all copies of side one. Take the union of the
two parts and keep just components of type $\lambda$.

This prescription gives exactly the output profile at every
surviving version of $w$:

* For an exterior vertex the full new link maps into its old
  link. An adjacent copy maps to its centre for a centre-row
  contact and to $h$ for a veto contact. The parts are
  anticomplete, so each link edge maps to an old edge.
  Every new component at threshold therefore comes entirely
  from one old component at threshold. The first part lists
  all lifts from the old profile except those through $h$.
  The latter survive exactly as in the second part, since
  side zero has independent extra contacts. No two copies
  occur in a link edge at an exterior vertex. Conversely
  all listed edges are actual link edges. Discarding the
  lower source components cannot split off any part of a
  new top component since connected images stay connected.
* For a copy, the centre row is its old link restricted to
  survivors. No other label was in that link by independence.
  The extra row and the isolated opposite copies have type
  strictly below threshold when nontrivial, by Section 2.
  Hence only the first part contributes.

The first part depends only on $T(w)$. The second appears to
need the extra bit $w\in V$. But if the profile has no edge
at $h$, that bit is irrelevant. Otherwise **every** old link
edge at $h$ in the link of $w$ is in the profile, since they
all meet at $h$. In particular
$$
                 N_L(w)=\{z:hz\in T(w)\}.
$$
Equal profiles in this case put both vertices in $X$ with
equal nonempty neighbourhoods there. Section 2 assigns them
the same bit. This proves the lemma. Keeping only a chosen
core witness instead of a whole component would invalidate
the displayed reconstruction.


## 4. Strict order price and routing

The output order is $n+|P|-1-|Y|$. At an order tie, minimality
of the highest type and the profile lemma force the same
highest type. Then all old nonempty classes must persist
separately, since none splits and none can arise from an
empty profile. A representative with $T(i)=T(h)$ would have
empty output profile: every endpoint of its old profile is
a common neighbour with $h$, hence deleted. Thus no such
representative is possible. The hub class strictly shrinks.
All smaller classes can only shrink by the size condition
on centres. Sorting strictly improves the old list, a
contradiction. Consequently
$$
                              |Y|\ge |P|.                         \tag{1}
$$

For completeness use the exact subpartition formula of
[RootedPaths §2](RootedPaths.md). Every point $y$ outside
$X$ seeing a centre has lists $N(y)\cap P$ and $N(y)\cap(X-H)$.
Include a formal resource for each two-step route from $h$
via $x$ to $i$, with lists $\{i\},\{x\}$. For any subpartition
of $P$ into $b$ nonempty blocks and any $Z\subseteq X$, pay
a resource when its first list touches a block and either
extends outside it or its second list escapes $Z$. Delete $Z$,
each paying physical point and the step of each paying formal
resource. Choosing one centre per block, any remaining overlap
or allowed three-step path would still cause a payment.
Thus (1) on the representatives gives $b\le |Z|+q$ for $q$
paying resources. This gives the asserted tree, with no
one-edge shortage.

If all labels are at mutual distance at least three, the tree
is a fan. For any subset $S$ of centres write $A(S)$ for all
first steps of three-edge paths to $S$. Then
$$
 |A(S)|\ge |S|+
 \sum_D\max_{a\in F_D}|A(S)\cap\phi_D^{-1}(a)|.
$$
Indeed choose the maximizing fibre separately per component
and apply the fan to $S$. No independence of the choices of
path witnesses across different tests is asserted.

## 5. Scope and tests

A mixed example is a cone on a pentagon with a second apex
seeing the same pentagon, with a private triangle added at
just one apex. The apices have the same top profile and
different full marked neighbourhoods. At pentagon threshold
the rim vertices have empty profiles (their links are
bipartite), so a pruning rule requiring all three corners
would lose even the apex data. A disjoint triangle-rich
component may coexist with this example.

The [checks](top_components.py) compare the transport rule
to actual fresh links, including centre copies, surviving
twins at the hub, unequal lower components and additional
deletions. These local controls are below maximum order.
The optimization and routing arguments are paper proofs.

This settles existence of a qualifying hub for this tree
test, not the Ramsey comparison. In particular the independent
extensions need not have separated links. Many two-step routes
may consume no first step at the hub, and the test does not
produce a large separated family exceeding the fan bound.
