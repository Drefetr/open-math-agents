# Equal-type centres via a kernel of triangles

The copies in [CoreFibres](CoreFibres.md) have two roles. At
equal order even a single copy retaining the old centre type
can prevent a strict comparison of link types. Instead track
a family of triangles. Each new triangle has one well-defined
old source even when its vertices have no common projection
working for the whole graph.

This gives the full rooted tree at a smallest active class
whenever the hub passes a local test on its **surviving triangle
family**. There is no type restriction on the centres. In
particular the test works for homogeneous nontrivial link
components of arbitrary chromatic number, without assuming
they are cores. Section 5 states the remaining gap.

## 1. One extremal choice

Fix a safe cap $C$, with safety excluding triangles and bare
edges in a four-clique-free graph. Take maximum order $n=L(C)$.
Use the connected graph types of [CoreFibres §1](CoreFibres.md)
up to order $n$, ordered by a fixed linear extension of the
homomorphism order refining chromatic number. A homomorphism
into a connected target implies weakly smaller type.

For a family $T$ of triangles, the link at $v$ has edges
$xy$ with $vxy\in T$, ignoring isolates. At threshold $\lambda$
call $T$ stable if **every** component of **every** such link
has type at least $\lambda$. Start with all triangles. Delete
each triangle having any corner in a component below threshold
and iterate. This gives the unique largest stable subfamily
$K_\lambda$. Indeed each component of a stable subfamily maps
into the current component containing it. Thus no triangle of
that subfamily can be removed. This argument also applies to
any initial triple family and shows monotonicity.

At the least failure $L(C)>M(C)$ there is always a nonempty
kernel at the first nonbipartite threshold. Otherwise, while
there are triangles, some current full link has a nontrivial
bipartite component. At that vertex retain just one shore of
that component as neighbours, keeping all other contacts.
Every retained spoke there becomes bare, excluding every lost
triangle by its retained endpoint. No old bare edge is removed
and no triangle added. Thus the cap does not rise. The current
triangles remain a subset of the initial family, so the same
step continues until we have a triangle-free graph of order
above $M(C)$, impossible.

Minimize over maximum-order graphs the **highest** threshold
with nonempty kernel. Call the resulting threshold $\lambda$.
At this threshold group active vertices (those in kernel
triangles) by identical kernel link edge sets. Minimize the
number of classes and then their size list lexicographically,
smallest first. This is a fresh tie rule, independent of the
two earlier extremizers. Write $K=K_\lambda(G)$ in the chosen
graph. Members of the same class never occur together in $K$,
and substitution preserves all kernel triples.

## 2. The split test

Take an active hub $h$, $X=N_G(h)$, and a partition $X=H\sqcup U
\sqcup V$ with the following properties.

* $U$ is independent, contains every originally bare neighbour,
  and every edge of $G[X]$ either meets $U$ or lies in $V$.
* Every component with edges in the **kernel link** at $h$
  restricted to $V$ has type strictly below $\lambda$.

In particular the second condition does not test the full
induced graph on $V$. Take an independent extension $P+h$.
Each active centre must have class size at least that of $h$.
This restriction is vacuous at a smallest class.

Delete $Y$ outside the labels. Suppose their surviving full
neighbourhoods are pairwise disjoint and all surviving paths
$h,x,y,i$ of length three to centres start in $H$. Then
$$
                            |Y|\ge |P|.                           \tag{1}
$$

Use the split of [CoreFibres §3](CoreFibres.md). Remove $h$,
double every centre, keeping its surviving neighbourhood $R_i$
at both copies, and add $U-Y$ to copy zero and $V-Y$ to copy
one. Join opposite copies of different centres. No other edges
change. Adjacent copies have disjoint rows and each copy sees
two anticomplete parts. Its link is triangle-free and only
originally marked exterior edges can gain support. The exterior
of any safe selection takes back all represented centres. At
most one occurs twice. If one does, its copies exclude $U$
and every full edge inside $V$, allowing $h$ back too. This
proves the cap and gives order $n+|P|-1-|Y|$.

## 3. Exact transport at the threshold

Write $G'$ for the output. A triangle with a copy uses one
row part only. Give it source centre $i$ for the $R_i$ part,
or source $h$ for the $V$ part, retaining both exterior points.
Exterior triangles are their own sources.

**Image lemma.** At any threshold the sources of a stable
family in $G'$ form a stable family in $G$.

For an exterior vertex $w$, its link in the family maps to
its link in the source family. Keep exterior neighbours fixed
and map a neighbouring copy according to the part containing
$w$. At a copy one must work **component by component**:
a link component lies in one row part, so maps to the link
of its one source by the identity on exterior points. Every
edge of each source link arises from one of these maps.
Hence every component there receives a homomorphism from a
component at least at threshold. This proves the lemma.

Thus no higher threshold appears. At $\lambda$, triangles
with source $h$ cannot occur in the output kernel. Otherwise
a component at copy one would map into the kernel link on $V$
by the image lemma, contradicting the split test.

More precisely let $K_0$ be the largest stable family inside
the triples of $K$ avoiding $Y+h$. Then
$$
        K_\lambda(G')=\text{all independent-copy lifts of }K_0.    \tag{2}
$$
The forward inclusion follows from the image lemma and exclusion
of $h$. For the converse, every such lift exists. Links at
copies are the original $K_0$ links of their centres. Links
at exterior vertices are independent-class blow-ups of their
$K_0$ links. Each nontrivial component contains a copy of its
original component by choosing representatives. The lifts
are therefore stable. This proof permits many extra triangles
in the actual output outside the kernel.

At an order tie the kernel cannot disappear, by the first
optimization. Restriction to survivors and taking the largest
stable family preserve interchangeability within each old
class by symmetry. Equation (2) preserves it also for all
copies. No inactive vertex becomes active, so classes can
only vanish or merge. Neither is possible by the second
optimization. A representative cannot belong to the hub class:
any surviving kernel triple through it would need two common
neighbours with $h$, excluded by separation. Thus the hub
class shrinks while all smaller classes cannot grow. This
contradicts the last optimization and proves (1).


## 4. Full rooted tree with equal or higher centre types

With the hub, split and independent extension of Section 2,
without the separation or deletion hypotheses, there is a
spanning tree on the labels with mutually disjoint path
interiors outside them. Centre-centre edges use two steps via
a point outside $X$. Root edges use two steps or three steps
$h,x,y,i$ with $x\notin H$ and $y\notin X$.

Indeed in the [RootedPaths §2](RootedPaths.md) formula give
each physical point $y$ outside $X$ seeing centres the lists
$N(y)\cap P$ and $N(y)\cap(X-H)$. Give each two-step root
route via $x$ to $i$ its own formal resource with lists
$\{i\},\{x\}$. For a subpartition of the centres with $b$
blocks and a first-step deletion $Z$, pay a resource if it
touches a block and either reaches outside that block or has
a first step outside $Z$. Delete $Z$, paying physical points
and first steps of paying formal resources. Representatives
of the blocks satisfy (1) because every surviving overlap
or permitted three-step route would still trigger payment.
Thus $b$ is at most $|Z|$ plus the number paying. The exact
forest formula gives the tree.

## 5. Finding the split and the surviving obstruction

Suppose every nontrivial component of the **full** hub link
has type at most $\lambda$. In each such component map onto
a smallest induced homomorphic target, its core. Take $H$
to be the union of one fibre per component, $U$ its open
neighbourhood together with all link isolates, and $V$ the
rest. The sets $H,U$ are independent by triangle-freeness
of the cores. The residual components map into cores missing
one point and so have strictly smaller type by
[CoreFibres §2](CoreFibres.md). The kernel test follows.
Any specified marked neighbour may be included in $H$.

In particular if all nontrivial full link components have
one common type, all triangles are stable at that type and
none survive above it. At a smallest active class the full
tree follows for **all** independent extensions, including
when every vertex has redundant neighbours in its link.

There is also a test local to the kernel. Suppose every
component of the kernel link at $h$ has type $\lambda$.
Take one core fibre per such component. Their union can
serve as $H$ whenever it and its open neighbourhood in the
**full** link are independent. Include all full link isolates
in $U$ as before. This works even if extra triangles outside
the kernel give the full link larger type.

Maximality of the threshold guarantees at least one corner
component of type exactly $\lambda$ in $K$, since otherwise
$K$ would be stable higher. It does not put all such components
at one smallest-class hub or rule out higher components there.
Full-link edges outside the kernel can also interfere with
the two required independent sets. These are genuine gaps in
the existence argument. Two-step routes remain possible.

## 6. A test where the two triangle families differ

Take several disjoint icosahedral graphs and replace each
vertex by $l\ge2$ independent twins. All links are pentagon
blow-ups. Use one hub in the first graph and one centre in
each remaining graph. At the hub also attach a new pentagon
joined to the hub alone. Its edges have no other tips. At
the pentagon threshold these extra triangles disappear since
the new points have bipartite links. All old triangles persist.
Use one whole fibre of the old hub link as $H$ and its two
neighbouring fibres as $U$. The additional pentagon lies in
$V$. Thus the full residual link still contains a pentagon,
while the kernel residual link is bipartite.

The split puts this extra pentagon into every second copy's
link alongside the centre link. Its new triangles again peel
away, since the pentagon vertices see bipartite links. The residual old link also gives one complete bipartite block
of $l^2$ triangles per second copy, which peels at that copy.
The remaining kernel loses one member of the hub class and
duplicates the centre representatives. To see this at an
order tie include one disposable isolate per centre after
the first and use these as $Y$. The graph is a local control,
far below maximum order. The [checks](triangle_kernel.py)
compare actual kernel triples with (2), including further
deletions. For this check order the three-chromatic types
admitting no homomorphism from a pentagon before those that do.
This respects the partial order by composition. All link components
tested are at most three-chromatic, so the threshold test is exactly
existence of such a homomorphism. These are finite checks of a
paper proof.
