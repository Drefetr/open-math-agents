# Simultaneous obstruction after every live route and every good signing

The [bag construction](Example.md) can be made independent of the
choice of terminal signing. The same construction reaches arbitrarily
large live debts, minimum degrees off the root, and order-to-cap ratios.

**Theorem.** Fix $d,r\ge1$ and a nonempty, noncomplete triangle-free
graph $F$ with at least two vertices. Choose $t\ge\max(3,r)$.
There exist connected K₄-free noncolourable hosts of exact safe cap $C$
with the following properties.

* Every live route to colourability deletes precisely $d$ vertices.
  In every good signing of every such remainder, the same surviving
  root has the one-bare alternating link. Both terminal signs have
  minimum degree at least $r$ off the root, and both induced
  exteriors are connected with minimum degree at least $r$.
* For either anchor shore of either sign, all the projection statements
  of [Example §3](Example.md#3-the-four-top-and-lower-witnesses) hold.
  In particular there is an independent transversal outside the two
  original rows exactly when $F$ is edgeless. Direct seven sites
  retaining those rows work exactly when $F$ is bipartite. The
  $C-3$ test has witnesses entirely outside the anchors.
* One anchor incidence change suffices in the negative case with
  the other five rows free. Independently, on either terminal sign
  all $d$ lost vertices can be restored with all old pairs fixed.

The ratio $N/C$ for terminal order $N$ can be made arbitrarily large.
This last strengthening is optional. For example take $F=C_5$ and
$d=1$. Even choosing the last deletion, the entire signing and the
anchor shore cannot make the original-anchor test work. There is
no extremality, independence-criticality or bare completion claim.

## 1. Marked edges and live deletions

Use the construction of [Example](Example.md) up to the point just
before the neutral vertices, with $m\ge\max(5,2r)$ indexed vertices
planned per shore. We use two earlier existence results.

1. A vertex-minimal K₄-free graph with no red-blue edge colouring
   avoiding monochromatic triangles exists by Folkman's theorem
   (see [Lange, Radziszowski and Xu](https://arxiv.org/abs/1207.3750)).
   Discard any edges in no triangle.
2. The [distant positive and negative signal senders](../DegreeThree/Forced.md#1-a-k₄-free-device-forcing-relative-edge-colours)
   are K₄-free colourable graphs in which two designated edges
   at endpoint distance at least four are always equal or always
   opposite in colour, respectively. The earlier paper proof uses
   the [Hales–Jewett theorem](https://annals.math.princeton.edu/2012/175-3/p06).
   Both allowed assignments extend by global colour inversion.

Create a fresh reference edge. For every marked edge of the base
away from the root attach a separate sender between this edge
and the reference, prescribing equality or inequality to implement
the displayed assignment relative to the reference. Keep interiors
private. All such signals must participate in triangles, since a
triangle-free edge could be recoloured freely. A triangle or K₄ with
a private vertex lies in a single sender, by distance and the
absence of edges between private interiors. Thus no old bare edge
changes status. No new vertex sees the root. Each new vertex sees
at most one member of each link shore, since its only possible old
neighbours are endpoints of a single old edge.

Up to colour interchange, every good signing now agrees with the
base on all marked edges away from the root. For the link edge
of colour 0 a spoke of colour 0 forces the other spoke to be 1,
and likewise for 1. Propagating around the alternating four-cycle
forces the two shores to have opposite constant spoke colours.
Both choices work. Colouring all edges rather than just marked
edges in the sender argument is harmless since bare edges have no
triangle constraint.

Add $d$ disjoint copies of the seed of item 1. Let $D$ consist of
all the new vertices, including the reference, sender interiors and
seeds, and write $s=|D|$. All further connections will be bare.
The part outside the seeds has an explicit good signing, and one
deletion in any seed makes it colourable. As triangles do not cross
between these parts, every minimal noncolourable marked witness is
inside a single intact seed and uses all its vertices. This proves
the asserted route length, including any adaptive rule selecting
live vertices. The senders survive every such route.

## 2. Paying for all new vertices without enlarging the top projections

The two modules of [Example](Example.md) have size $L=40+2tq$
each, where $q$ is the number of nonedges of $F$. On each shore
make $m$ indexed neutral vertices as before. For **every** point
of the opposite module and **every** $u\in D$, give that point
$r$ private neutral neighbours on this shore. Each such neighbour
also sees one link vertex of this shore missed by its assigned
point. This is possible by §1 and the module construction. Thus
each neutral shore has size
$$
                  H=m+r(L+s).
$$
Join opposite neutral shores completely except for the old indexed
pairs $P_i$ and the pairs assigned to the same $u\in D$.
Join $p$ to the first $r$ indexed neutral vertices on one shore.

All additional edges are bare. Two opposite neutral neighbours
do not share a target or a link vertex, and no adjacent pair
across the shores sees $p$ together. Within a single neutral
neighbourhood the target misses its assigned link vertex, and
no opposite neighbour sees this target. The root sees none of
the added vertices. This also proves that no previous edge has
acquired a triangle in this step.

The ambient order $n$, terminal order $N$ and exact cap are
$$
 n=6+2L+t|F|+s+2H,\qquad N=n-d,\qquad
 b=H+32+tq+t,\qquad C=b+1.
$$
To see the upper bound, a safe set using neutral vertices on both
shores uses at most $2r$ of them. It is confined to an exceptional
indexed pair or the two groups with the same target. Using neither
shore costs at least as much. Hence its exterior size is at most
$$
                  64+2tq+t+s+2r .
$$
This is at most $b-5$ since $m\ge5$, $r\ge1$ and $L=40+2tq$.
Thus even six boundary vertices fit. On a sole represented shore
each selected opposite module point and each selected point in $D$
costs at least one distinct missing neutral vertex. The rest is
exactly the inequality of [Example §2](Example.md#2-safety-at-the-two-highest-ranks)
$$
              |\text{exterior part}|\le b-f-\delta
$$
where $f$ counts absent indexed points there and $\delta$ is the
loss from the 32-point core bound there. The two link shores can
contribute at most $f$ and $\delta$ respectively, and $v,p$ at
most one together.

Take the previous tops and lower witnesses with the enlarged
neutral shore and no member of $D$. All chosen neutral vertices
are still in that shore's anchor rows. The top projections onto
the region outside them are still exactly the chosen bag. Adding
$v$ attains $C$ in the host. All upper estimates for the ranks
$b,b-1,b-2$ still apply, since an independent set of either sign
is safe on the original host. Every top extends by $v$ on the
exterior, so the whole-side rank is $C$. The original-anchor and
one-contact constructions in Example §4 use only the indexed
pairs, bags and anchor rows. Their proofs apply verbatim because
the indexed losses and the original core triangles are unchanged.

Every surviving vertex of $D$ and each module point sees at least
$r$ neutral vertices. Each neutral vertex sees at least $H-r$
opposite neutrals. A bag point sees either a full other bag or
at least $t$ paired neighbours. The neutral graph is connected
(for instance $H>2r$), and every bag reaches a module since $F$
is noncomplete. These are all bare edges inside the exterior.
The link vertices and $p$ meet the required degree via indexed
neighbours. This proves all connectivity and degree claims.

**Restoring the debt separately.** Reinsert each deleted seed
vertex with just its $2r$ private neutral neighbours. These are
independent since the two groups have the same target. There are
no new-new edges. The same neutral count bounds independence
by $C$, as it charged every selected point in $D$ solely through
its private bare contacts. The rest of any independent set is
safe by the old signing. This repair preserves even the five old
boundary vertices and the root. It uses no inference of safety
for independent sets in an arbitrary rewiring.

## 3. Optional unbounded order-to-cap ratio

Here is a way to add many exterior vertices while keeping the
previous projections. Keep all preceding parameters fixed.
For arbitrarily large $h$ take a triangle-free graph on $h$
vertices of independence at most $a=\lceil h^{4/5}\rceil$.
For completeness, on $2h$ points take edges independently with
probability $h^{-3/4}$. The expected triangle count is $O(h^{3/4})$.
The probability of an independent $a$-set is bounded by
$(2h)^a\exp(-h^{-3/4}\binom a2)=o(1)$. With positive probability
there are fewer than $h$ triangles and no independent $a$-set.
Delete a point from each remaining triangle and restrict to $h$
survivors.

A block consists of $g=\lfloor h/a\rfloor$ disjoint copies of
this graph. Its independent sets have size at most $h$. There
is a list of $R=\lceil8h\log h\rceil$ independent rows, each
containing one vertex from every copy, such that every set of
$k\le h$ points meets at least $k$ rows, counted by index.

To prove this, independently choose one uniform point per copy
per row. A fixed $k$-set, with $k_i$ members in copy $i$, is
missed by a row with probability
$\prod_i(1-k_i/h)\le\exp(-k/h)$. If fewer than $k$ rows meet it,
all hits are in some $k$ indices. A union bound over the sets
and indices is at most
$$
       \sum_{k=1}^{h}(h^2R)^k\exp(-k(R-k)/h)=o(1).
$$
Indeed $R\le h^2$ eventually and $(R-k)/h\ge8\log h-1$.
Fix such a list. This is a finite existence argument.

Add four disjoint blocks and on **each** neutral shore $rR$ new
neutral vertices per block, one for each of $r$ copies of its
list. Join a new neutral vertex to the points in its row and to
the first link vertex of its shore. Extend the complete joins
of opposite neutral shores, omitting **all** pairs corresponding
to the same block. There are no old-to-block edges except those
just prescribed. All additions are bare by row independence,
disjointness across blocks and the omitted joins.

Increase $H,b,C$ by $4rR$ each and both $n,N$ by $4gh+8rR$.
On a sole neutral shore, choosing $k$ points from a block loses
at least $k$ new neutral vertices, so all previous estimates
remain valid. If both neutral shores occur, at most $2rR$ new
neutral vertices can occur and the blocks contribute at most
$4h$. Their sum fits within $4rR$. Equality at the desired
old witnesses is achieved by taking all additional neutrals of
the appropriate shore and no block points. The outside projections,
both repairs and all live and degree assertions persist. Finally
$g/\log h$ tends to infinity, giving the claimed ratio.

## Scope of verification

The seed, sender and large-ratio arguments are paper proofs.
[live.py](live.py) checks the neutral accounting and the independent
restoration neighbourhoods in small finite models. These controls
do not instantiate a Folkman seed, prove the sender theorem by
computation, or use a numerical Ramsey threshold.
