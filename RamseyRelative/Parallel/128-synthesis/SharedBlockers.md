# Keeping shared neighbours and pricing distinct blockers

In [ShortPathPrice](ShortPathPrice.md) one point seeing two or
more centres pays a whole deletion. Here **all such points
can stay**, with no bound on the number of centres they see.
The price uses the matching rank of the actual blocker incidences.
One selection must realize the matching and the paths below.

In §4 every point in a large family of shared neighbourhoods sees
every centre. Even two centres cannot use disjoint covers of their
bare blockers within one group. The new test still recovers a
$1-o(1)$ fraction of the rank for fixed group size. Its worst
exchange loss is optimal even against arbitrary bare additions
on the specified domain.

## 1. Project only live blockers

Take any independent $A$ of size $r\ge1$ in a four-clique-free
graph $G$ of safe rank $C$. Safety excludes triangles and edges
without tips. Delete $A$ and an arbitrary disjoint $Y$, obtaining
$H$. For each $a\in A$ list

* each singleton originally bare-adjacent to $a$ in the remainder,
* each edge in $N_G(a)\cap V(H)$ having a tip **in $H$**.

Use original bareness in the first test. A lost last tip in the
second test is decisive. All further additions will be bare and
cannot make the pair selectable. For every listed record choose
one of its points, independently for each record and label.
The bipartite graph $D$ joins each label to its chosen points.

In an output $H^+$ made by adding jointly bare edges, take any
safe $T$. Keep in $D$ only incidences witnessed by records
contained in $T$, obtaining $D_T$. Then
$$
             |T|+r-\nu(D_T)\le C .                               \tag{1}
$$
Indeed a minimum vertex cover costs $\nu(D_T)$ by König's
theorem. Drop its covered points from $T$, and append all
uncovered labels. Every possibly selected blocker was listed
and loses its label or a point. The result is originally safe,
using independence of $A$. This is the projection argument of
[ReturnBudget §2](ReturnBudget.md) with the exchange made explicit.

Even the projection may depend on $T$. Minimizing $\nu(D_T)$
over projections gives the exact minimum loss for the exchange
that drops points of $T$ and appends a subset of $A$. In fact
for any successful exchange, project every active record of
an appended label onto a dropped point, which must exist.
The dropped points and unused labels now cover $D_T$.

## 2. A rank guarantee at arbitrary overlap

Partition the points used by a fixed projection into independent
classes $V_1,\dots,V_N$ in $H$. More points may be included.
Classes need not be neighbourhoods, and a class can serve many
labels. For a class set $I$ define the joint price
$$
            f(I)=\nu\left(D[A,\bigcup_{i\in I}V_i]\right).
$$
Thus a single vertex mentioned by every label still costs at
most one. A whole class served by just $g$ labels costs at most
$g$, however large it is. One may use the exact joint price
rather than sum the individual bounds.

Let $Q$ be triangle-free on the classes. Suppose classes across
each edge are anticomplete in $H$ and have no common neighbour
there. Join those classes completely. The additions are bare:
a triangle with one new edge would have a common neighbour,
and three additions would project to a triangle. For **two**
additions we also require that any two distinct neighbours of
one class in $Q$ be mutually anticomplete in $H$. Two endpoints
in the same class are already independent.

The output has order $|G|-r-|Y|$ and rank at most
$$
              C-r+\max_{I\ {\rm independent\ in}\ Q} f(I).        \tag{2}
$$
The occupied classes form such an $I$, so (1) proves the claim.
One can minimize the charge **inside** the maximum. For each $I$
drop every record meeting an unoccupied class. Take the minimum
vertex cover of the hypergraph whose edges are the remaining
records with their own label appended. This price is at most
$f(I)$ since a cover of the projected incidences covers all
these edges. It also works directly by the same exchange.
Classes and wiring remain fixed. Only the points dropped and
labels omitted change with $I$.
In particular when the classes are mutually at distance at least
three in $H$, put $u(N)=\min\{j:M(j)\ge N\}$, with $M$ the
triangle-free Ramsey order. An induced $N$-vertex restriction of
a Ramsey extremizer gives the bound $C-r+\max_{|I|\le u(N)}f(I)$.
This separation is tested **after** the centres are removed.
No separation is required in $G$.

## 3. Partial contacts, with simultaneous witnesses

Here is the alternative when distances between classes are short.
Let $J$ join classes with at least one old edge between them.
Put $K=\max(2,C,N)$ and
$$
           D_*=\max(1,\sqrt N,\Delta(J)).
$$
Use zero for the empty graph's maximum degree. There is one
installation of bare additions for which every safe selection
and every list of $m$ of its points in distinct classes has
fewer than
$$
                  256(m+1)D_*\log(4K)                            \tag{3}
$$
pairs with no common neighbour in $H$.

Indeed use every pair of different classes as a possible cell
in [ShortPathPrice §2](ShortPathPrice.md). Insert only missing
pairs with no common neighbour. Any selected adjacent pair
already has a common neighbour in $H$ since new contacts are
bare. For completeness, sample cells independently with
$p=1/(32D_*)$. Forbid two incident chosen cells whose opposite
classes are joined in $J$, and three forming a triangle. Each
cell participates in at most $2D_*$ collisions and $N$ triangles.
This ensures bareness. For every tuple of distinct-class points
with $l$ eligible missing pairs at least the bound (3), forbid
missing their $l$ distinct cells. There are at most $K^{2m}$
tuples of length $m$ if we use just projected points, since
$r\le C$ and each neighbourhood is safe of order at most $C$.
For extra points take $K$ also at least the square root of
their **combined** order with the projected points.

Use twice their probabilities as weights for small events and
$\exp(-pl/2)$ for tuples. Total weight per cell is bounded by
$$
 4D_*p^2+2Np^3+\sum_{m\ge1}K^{2m}(4K)^{-4(m+1)}<p/4 .
$$
Here $D_*\le K$. The product proof of
[PaletteRecovery §2](PaletteRecovery.md) now applies verbatim.
The installation depends on the classes, not on any projection
within them.

At maximum order $n=L(C)>M(C)$ at a least failure put
$s=r-d+1$ for $1\le d\le r$. If
$$
                      |Y|+r<n-M(C-d),                             \tag{4}
$$
then one safe selection $T$ of this installation has order at
least $C-d+1$. By (1) **every** projection onto the classified
points yields a matching of size $s$ on its live records. Take
any such matching. On its occupied classes $I$ we have $f(I)\ge s$.
From each occupied class choose any one matched point. For
$m=|I|$ all but fewer than (3) of their pairs have a common
neighbour in $H$. More precisely if class $i$ has $l_i$ matched points, weight
each pair of matched points across classes $i,j$ by $1/(l_i l_j)$.
The total weight of those without a common neighbour is below
(3), by taking a uniform independent draw in each class.
If $f(\{i\})\le g$ then $m\ge s/g$. The conclusion uses distinct
centres and distinct physical points. The common neighbours
supply length-four paths with interior outside $A$. They need
not be outside $T$ or distinct from each other.

Thus a useful obstruction after *any* affordable deletion is
a matching on coexisting blockers with many common-neighbour
pairs, or concentration of its rank on very few classes.
A long list of shared neighbours by itself pays neither charge.

## 4. Sharp loss on a diameter-two set of centres

Take $q\ge2$ groups of $g\ge2$ independent centres each, with
no edges between groups either. Write $A_i$ for a group and
$r=qg$. For each $i$ add an independent class $V_i$ of $m\ge g$
points, each seeing **all** centres. Add a point $z_i$ seeing
$V_i$ and $A-A_i$, and its private leaf $w_i$. There are no
other edges. This is four-clique-free. Each contact from $V_i$
to $A_i$ is bare, and those to the other centres have tip $z_i$.
All edges from $z_i$ to centres are marked.

The cap is $C=qm+q$. Each $V_i\cup A_i$ contributes at most
$m$ and each $z_i,w_i$ at most one. All $V_i$ with all leaves
attain equality even after deleting $A$. Each $z_iV_i$ edge
is now bare. Thus in §1 the only records are the singleton
points of $V_i$ at every label in $A_i$. No disjoint ownership
by labels is possible. Every pair of centres has distance two,
and the old shared-point deletion alone would cost at least
$qm$.

In $H$ the classes are separated. We have $f(I)=g|I|$, and
(2) gives a rank drop $d=g(q-u(q))$. It costs only $r$ points.
As $q$ grows $u(q)=o(q)$ by [ReturnSlots §2](ReturnSlots.md)
and disjoint repetition. Thus adding a disjoint Ramsey graph
gains $M(d)-r$ points at unchanged cap for large $q$. In
contrast, $m$ can even exceed $M(r)$, so deleting the shared
points cannot pay by disjoint credit for any drop up to $r$.

**Sharpness for exchange.** For each fixed $q,g$ take $m$
sufficiently large. Allow arbitrary jointly bare additions in
$H$, even within classes or at the other exterior vertices.
The worst minimum exchange loss is at least $g\,u(q)$.
To see this, the graph on the class union is triangle-free.
Thin every class to $g$ independent points with every pair of
thinned classes either completely joined or anticomplete.
Here are finite details. First take independent subsets of a
common sufficiently large size using triangle-free Ramsey order.
Process class pairs one at a time. To retain $a$ points on
each side take $2a$ points on the first side and at least
$a2^{2a}$ on the second. Some $a$ on the second have identical
neighbourhoods among the first $2a$, so one bit occurs at least
$a$ times on the first. Iterating this size requirement backwards
over the finitely many pairs suffices. Earlier uniformities survive.

The complete pairs give a triangle-free graph on $q$ indices.
An independent $u(q)$-set there supplies a safe selection of
$g\,u(q)$ points. Its singleton records admit a perfect matching
to the corresponding labels. Each such label must be omitted
or all the points in its group dropped. This proves the bound.
It concerns loss in the exchange, not the full rank of every
possible output. The family is below first-failure order.

[Checks](shared_blockers.py) verify actual records, exchange
losses, arbitrary shared incidence and the class construction.
For a general extremizer we have not forced a partition with
both cheap matching rank and enough permissible contacts.
