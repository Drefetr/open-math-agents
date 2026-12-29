# A real obstruction to using only local covers

Use the [local covers](Contacts.md) at the four links. Allow each of
the seven rows to be empty or to be an arbitrary local cover at any
link. Choices may repeat and covers for the same link can differ.
There is a genuine signed host on which **every such assignment fails
on both signs**. This includes the original rows. The example admits
free repair on both signs, with the same exterior induced.

## 1. Input and construction

[base.json](base.json) is the 60-label part of
[09's compact input](https://github.com/Drefetr/open-math-agents/blob/7bca6a1eb35ead938605ba9eef7597aac4001dd2/RamseyRelative/Parallel/09-search/compact.py)
(delete the isolated edge component on 60,61). It contains the actual
edge and sign lists. Here $r=0,p=1$, the shores are $(2,3),(4,5)$,
and the exterior base is $6,\ldots,59$. All labels are terminal.
[example.py](example.py) deterministically generates the full graph.
There are no edges beyond the following.

1. Keep the base. Add a bare $K_{3,3}$ with parts $60,61,62$ and
   $63,64,65$. Add a bare edge $66,67$ with $66$ joined by bare
   edges to $2,3$ and $67$ to $4,5$.
2. At **each** of the 40 marked incidences $wq$ from a link $w$ to
   the exterior base, write $s$ for its colour. Add a five-cycle
   starting at $q$ with four fresh vertices, called satellites.
   Use rim colours $1-s,s,1-s,s,1-s$ in order and spoke colours
   $s,1-s,s,1-s,s$ at $w$ in the same vertex order, retaining $wq$.
3. For each satellite add two disjoint paths on four new vertices
   each. Number positions $0,1,2,3$ on a path. Join the satellite
   to both ends. Join position 0 to the first link of $(2,3)$
   different from its hub $w$, and position 3 to the first of
   $(4,5)$ different from $w$. All path edges and these new
   contacts are bare.

The new rim triangles with their hub split. At adjacent satellites the
only common neighbour is the hub. A path end and its satellite have
no common neighbour, since the link at that end differs from the
hub. Each path attachment to a link is also bare. Different wheels
may share the original rim point or hub, without adding triangles
across wheels. The extra edge and bipartite component add no triangles.
The program rechecks this globally on all 1,508 labels by computing
each edge's common neighbours, testing their independence for
$K_4$-freeness, verifying the exact marking, splitting each triangle
and checking the root and link. Thus marking on the base is unchanged.

## 2. Safety and both signed exteriors

The base has no safe 23-set. The finite check branches on inclusion
and exclusion of a vertex, with bare edges as initial conflicts.
Inclusion removes conflicting neighbours and turns every triangle
through the vertex into a conflict on its other two vertices.
A matching of current conflicts bounds the number still available
by the number of candidates minus the matching size. This is the
only nontrivial pruning. Thus the base exterior contributes at most
21 to a safe set, since the root may be added there.

Each of the 320 paths contributes at most two. Selecting a satellite
reduces both its path bounds to one, because the two internal points
are adjacent and both ends are lost. Thus $j$ satellites and their
entire path system contribute at most $640-j$. This bound holds
when retaining any subset of the boundary, regardless of other
contacts. The total safe size is at most $22+640+3+1=666$ and the
exterior contributes at most $b=665$. Define the two signed graphs
separately by the listed bare edges and the edges of that sign.
For each sign the following 21-sets are independent in the base
exterior and contained in the indicated original shore union.
Intervals include both endpoints.

| Sign | Shore 0 | Shore 1 |
| --- | --- | --- |
| 0 | $6$–$13$, $22$–$34$ | $6,11$, $35$–$40$, $47$–$59$ |
| 1 | $14$–$21$, $22$–$34$ | $15,18$, $41$–$46$, $47$–$59$ |

Take any displayed set, a maximum pair on each path, a part of the
free $K_{3,3}$ and one of $66,67$. This gives a top on the indicated
sign. Adjoining the root attains the safe bound. Every signed top
must take all those component maxima and no satellite, by the
preceding loss bound.

The free $K_{3,3}$ is a bipartite top transversal outside either
shore. To avoid any independent outside set, use the displayed top
for that shore on the base, the endpoint of $66,67$ attached to the
shore, and an untouched part of $K_{3,3}$. On each path the maximum
pairs are $02,03,13$. The only independent set meeting all three
is $03$, and one end is in the original shore union. Thus on each
path an avoiding maximum pair exists. The product is an avoiding
top on that same sign. This proves both outside assertions for all
four orientations.

## 3. Forced disagreements and the restriction on rows

At a wheel of spoke colour $s$ at $q$, a local cover for sign $s$
must include $q$. Omitting it forces the next rim point in, the
next out, the next in and the last out, missing the closing edge.
For sign $1-s$, complement the membership bits on the rim to get
the opposite conclusion. This argument applies even with other
edges in the neighbourhood. Consequently every local cover at a
given link has **exactly** its original signed restriction on the
base, including the compulsory bare contacts.

Use the link as the type of a nonempty row. The forced intersection
of a type with itself and its shore mate includes $66$ or $67$.
On each missing link pair a common base contact occurs in both
forced restrictions. On sign 0 the pairs $(2,4),(3,5)$ have
contacts $6,11$ respectively. On sign 1 the pairs $(2,5),(3,4)$
have contacts $15,18$. Hence any nonempty type has only one
potentially compatible nonempty type along a site edge, its
retained partner.

Each link type has a **single near missing every cover of that type**.
Take the opposite shore's displayed base top and remove its unique
point in the forced base restriction. On each path take $13$ for
a first-shore type and $02$ for a second-shore type, avoiding its
possible path contacts. Add the opposite endpoint of $66,67$ and
one free part. This independent set has size $b-1$ and uses no
satellite.

* If $V$ is nonempty, $X,X',U,W$ are all empty or of its retained
  partner's type. A lower subset of that type's near defeats $xzuw$.
* If $V$ is empty, $yv,vt$ require $Y,T$ nonempty since tops exist.
  Then $T$ is the retained partner type of $Y$, and $X,X'$ are empty
  or of $T$'s type. Its near defeats $xzt$.

This treats all choices within the indicated class, even when the
actual satellite memberships vary independently. The finite replay
also checks all $5^7$ type words on each sign. It eliminates words
with forced intersections and verifies a missed mask for every
remaining word using the uniform witnesses.

## 4. A free solution and the printed pivot issue

For each sign $s$, let $B,D$ be the base restrictions of the original
rows at $2,5-s$ respectively. This is a retained pair. They are
disjoint independent top transversals by the base cap, or by direct
rank checks. The three points $60,61,62$ meet the hypotheses of
05 §4 with $B,D$. The printed row $N(60)\cup\{61,62\}$ contains
the edge from $61$ to $63$.

Instead take $f=60,g=61$ and use
$$
 (D\cup N(f),\, B,\, D\cup\{f\},\, B\cup N(g),\,
  \varnothing,\, B\cup\{g\},\,D).
$$
The free component is disjoint from the base. This verifies all
triangle conditions, including those involving the repeated base
parts. Every independent pair uses $B$ or $D$. Every independent
triple contains a closed neighbourhood and one of these transversals.
A missed near could therefore gain its centre off a transversal.
A missed lower could gain $f,g$ together off both. This gives the
required free repair. For each mask the replay checks an upper
bound by adding the exact residual free-component rank, one for the
attached edge, 640 for the paths with satellites, and the checked
residual signed base rank. [Checks.txt](Checks.txt) gives both
explicit assignments.

This example obstructs a method using all local covers. It places
no restriction on other rows in the original problem and proves
nothing about simultaneous failure over all signings.
