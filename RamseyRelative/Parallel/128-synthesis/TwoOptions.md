# Two choices per label at full Ramsey scale

The separated-label estimate of [SparseRequests](SparseRequests.md)
can be raised from $t^2/\log^2 t$ to **$t^2/\log t$** with
distinct endpoint pairs and disjoint interiors. Moreover one
can insist on a simultaneous optimal routing of arbitrary
prescribed trees attached to the labels. The core is allowed to
change the tree routings. A common deletion pays for both.

The idea is to use a single large Ramsey graph and offer two
physical labels for each abstract label. Different sites can
make different choices. A failed assignment on a minimal set
of requests needs a forest of actual pair conflicts.

## 1. A template avoiding arbitrary forbidden pairs

Let $M(b)$ be maximum triangle-free order at independence at
most $b$. For $t$ sufficiently large put
$$
 b=\lfloor t/4\rfloor,\qquad N=M(b)-b,\qquad
 q=\lceil 2b^2/N\rceil,\qquad P=t^2/(1024q).
$$
By [Ramsey growth](RankLoss.md), $N=\Theta(t^2/\log t)$,
$q=\Theta(\log t)$ and $P=\Theta(N)$. We use $2q\le t/4$.

Given any graph $F$ of at most $P$ forbidden pairs on $t$
physical labels, there is a triangle-free site graph on at least
$N/4$ vertices with nonempty requests of size at most $q$ such
that

* each request is independent in $F$,
* adjacent sites have disjoint requests,
* every independent set of sites requests at least its own
  cardinality in distinct physical labels.

Take a triangle-free extremizer at $b$ and set aside a maximum
independent set of $b$ abstract labels. Its independence number is exactly $b$ since an isolate could
be added if smaller. Each remaining site requests its neighbouring labels.
Adjacent sites have disjoint requests. Any independent site set
can take all unseen labels, proving the count. The sum of request
sizes is at most $b^2$ by neighbourhood independence at each label.
Keep the at least $N/2$ sites with request size at most $q$.

Retain physical labels of $F$-degree at most $4|E(F)|/t$, at
least half of them by the degree sum (all if there are no edges).
Write $\Delta$ for the maximum degree remaining. Assign two
options to every abstract label by a uniform injection of $2b$
positions into this pool. A site needs one option per requested
label with no forbidden pair among the choices.

**Failure bound.** If a site fails, take an inclusion-minimal
failing sublist of $r$ abstract labels, $2\le r\le q$. On their
$2r$ positions keep the forbidden edges between different labels.
No position is isolated, since an isolated option could be added
to a solution on the other labels. Each component has at least
two positions, so a spanning forest has at least $r$ edges.
For any specified forest of $r$ edges, expose roots first and
then each child after its parent. Each required child has
conditional probability at most $4\Delta/t$ of hitting a neighbour,
since at most $2q$ images are exposed for this test. Thus the
failure probability at one site is at most
$$
 \sum_{r=2}^q {q\choose r}{2r^2\choose r}(4\Delta/t)^r
 \le\sum_{r=2}^q(8e^2q\Delta/t)^r < 1/2 .
$$
Here $e$ is Euler's number and $\Delta\le t/(256q)$.
The binomial count overestimates the number of forests. We
apply the exposure estimate only to forests.

By expectation fix one injection preserving at least $N/4$
sites, dropping the failures. At each survivor choose any
successful representatives. Distinct abstract labels have
disjoint option sets. Thus disjointness on site edges persists
and any union of requests has at least its old size, even if
users of one abstract label disagree. This proves the assertion.
In particular the example with incompatible classes in
[SparseRequests §5](SparseRequests.md#5-a-separation-and-the-remaining-gap)
works at Ramsey scale if one uses $1024q$ nearly equal classes,
still giving only $O(tq)$ sites by separate compatible groups.

## 2. What a common deletion buys

Let $H$ be four-clique-free at safe cap $C$, order $L(C)-k$,
where $L$ is maximum order in this problem. Safety excludes bare
edges and triangles and we freeze these in $H$. This includes
the intrinsic remainder after any $k$ deletions from a maximum
order graph. Take labels at mutual distance at least three,
so their open neighbourhoods (ports) are disjoint and contain
no labels. Designate $t$ roots and prescribe one tree per root
on the labels, forming a forest, with singleton trees allowed.

Inside the union of the **root** port sets, list all bare edges,
all triangles, and all edges touching a bare neighbour of a root.
For the last test the edge must cross port sets, as such a
neighbour is isolated in its own port set. Each listed conflict
meets at least two port sets by neighbourhood safety. Project
each onto **any** one crossing edge in it. Keep the original
conflict as evidence. For every tree demand use the analogous
list on its two port sets, allowing any superset of the projected
crossing edges among actual crossing edges.

For a set $D$ of deleted ports let $h(D)$ count tree demands
whose entire edge list meets $D$ edge by edge. Let $F_D$ join
root pairs with some projected edge surviving. Then
$$
          |E(F_D)|\le P
       \quad\Longrightarrow\quad
          k+|D|-h(D)\ \ge\ N/4-t .                               \tag{1}
$$
In fact the order attainable at cap $C$ is at least
$$
                   |H|-|D|+N/4-t+h(D).
$$

Use §1 on the roots with $F_D$ forbidden. The union of surviving
port sets at any request is safe with all requested bare
neighbours isolated. Otherwise the projection of a violating
conflict survives between two requested roots. Now retain only
blocked tree edges, orienting away from the original roots.
Start each component without an original root by one singleton
site at its shallowest label. Add its children and those of the
original roots by the [leaf rule](BranchReturns.md#2-adding-a-leaf-to-any-template).
A blocked edge admits the pair request. A child's port set
misses every earlier row since its label has never been used.
Thus each blocked edge gains one beyond the one-for-one cost
of adding its child. No edge between sites can join intersecting
requests.

Replace all labels by the sites, joining them to their requested
surviving ports. No four-clique occurs, every site edge is bare,
and every originally bare exterior edge stays bare. Any safe
selection can exchange the sites for at least as many original
labels. Bare neighbours are excluded by isolated contacts,
opposite pairs of triangles by the site, and the labels are
independent. This proves (1). The core and tree payments are
taken in a single output.

## 3. Simultaneous packing in the original graph

An optimum forest routing realizes a maximum number $f$ of
tree demands by their listed middle edges with all ports distinct.
By [PrescribedForests §2](PrescribedForests.md#2-an-exact-formula-independent-of-ramsey-order)
$$
                   f=B-\max_D(h(D)-|D|),
$$
where $B$ counts the tree edges. In particular $f\ge B-k$ by
the tree construction alone, without the hypothesis on $F_D$.

Forbid any initial list of $p$ root pairs. Take a maximal packing
of projected root edges with distinct nonforbidden root pairs
and disjoint ports, subject to **some optimum forest routing**
avoiding all its ports. Maximality allows rerouting the forest
when trying to add an edge. If $m$ edges were packed, then
$$
      \boxed{\quad p+m>P\qquad\text{or}\qquad
        k+2m-(B-f)\ge N/4-t .\quad}                               \tag{2}
$$
Consequently at maximum order with $p\le P/2$, every such
packing has $\Omega(t^2/\log t)$ paths between the roots,
together with the **entire** prescribed forest. This holds
for all projection choices. The same scale holds for
$k=o(t^2/\log t)$ with the optimum forest.

**Proof.** Let $U$ be the $2m$ used ports. In each tree restrict
the lists to avoid $U$. Its optimum is unchanged by hypothesis.
Call a remaining **root** port essential if every optimum in its
tree uses it. There is a set $D\supseteq U$ containing all these
essential root ports with
$$
                      |D|-h(D)=|U|-(B-f).
$$
Indeed on the restricted lists use the minimizing deletion
containing all essential root ports constructed by the
[branch recursion](PrescribedForests.md#combining-branches).
Here each group is a single label and the internal families are
singletons. A demand is blocked on the restricted lists precisely
when it is blocked on the original lists after adjoining $U$ to
the deletion. The minima in different trees add, and adjoining
$U$ costs exactly $|U|$ further points.

Every surviving projected edge outside the $p+m$ excluded pairs
would use two nonessential ports of **different** trees. Each can
be spared by an optimum in its own tree, so the edge could be
added, contrary to maximality. Hence $|E(F_D)|\le p+m$ and (1)
proves (2).

With no branches one can instead pack **whole conflicts**,
reserving even the third point of a triangle and designating
one crossing pair per conflict as before. Maximality then gives
the same alternative with $3m$ replacing $2m$, by deleting all
used points. With branches the projection theorem reserves the
two ports and need not reserve an additional tip in their tree.

## 4. A scale restriction in an actual maximum

For any set of $t$ labels at mutual distance at least three,
prescribe additional branches if desired. At $k=0$ even after
the forest routing, the residual root ports in the joint solution
must number $\Omega(t^2/\log t)$. In particular if one has
assigned $d_i$ children at root $i$, then
$$
       \sum_i(\deg_H(i)-d_i)=\Omega(t^2/\log t)
$$
for large $t$. Taking no branches gives the degree bound on
every separated subset, with the usual interpretation for
small $t$. The stronger conclusion of (2) keeps the actual
paths, allows a forbidden list and rules out concentrated use
of a few pairs.

In particular prune the simple graph of packed root pairs
while its minimum degree is below $m/(2t)$. At most $m/2$
edges are lost. This leaves a subdivision with each edge
replaced by a three-edge path, of minimum branch degree
$\Omega(t/\log t)$, disjoint internally from the prescribed
tree routing.

There is a dichotomy without separation. On any independent
$t$-set in a maximum-order host first delete **all** points
seeing two or more labels. If there are $o(t^2/\log t)$ of
these, the deletion step of
[SparseRequests](SparseRequests.md) now gives
$\Omega(t^2/\log t)$ disjoint-interior three-step paths on
distinct pairs by applying (2) to the separated remainder,
even avoiding any $o(t^2/\log t)$ prescribed pairs. The same
holds with a sufficiently small constant in place of both
little-oh bounds. In the other case many shared points can
still serve the same few pairs.

The stronger routing result requires separated labels. A graph of diameter two
can have no such pair. The argument does not show that the
available labels and contacts in a least failure force a
violation of (1). No comparison threshold is inferred.

[Checks](two_options.py) exercise the obstruction forest, template
choices and reroutable tree packing. The estimates are paper proofs.
