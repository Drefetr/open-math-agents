# Paying for row overlaps along short request paths

At the [universal hub](TopComponents.md), cut whole components of
the centres' shared-neighbour graph outside the hub link. Even if
**every centre has overlapping contacts**, one can force many
internally disjoint three-edge paths across this cut. There is no
charge for all the common neighbours inside the parts. The bound
depends on how many pairs they identify, and can be improved by
charging a physical point only once.

We use the ordered pair template from [CyclicSites](CyclicSites.md)
and [FewPairs](FewPairs.md). Its disjoint-row exponent $3/2$ already
attains the pair ceiling of [SparseRequests](SparseRequests.md).
The step here is to sample the request graph and pay for collisions
only along its surviving paths.

## 1. A common deletion after sampling

Let $G$ be four-clique-free of maximum order $L(C)$ at safe cap $C$.
Safety excludes triangles and edges without common neighbours.
Delete $k$ vertices to obtain $H$. Take independent labels $P$ in
$H$ and put $R_i=N_H(i)$ for $i\in P$. Take any bipartite graph
$D$ on $P$ of maximum degree $\Delta\ge1$. Require for $ij\in D$

* $R_i,R_j$ disjoint,
* their union safe in $H$, with each bare neighbour of either
  label isolated in the union.

For $x$ outside $P$, let $n_j(x)$ count unoriented simple paths of
length $j$ in $D$ with both ends adjacent to $x$ in $H$. For any
power of two $q\ge 2\sqrt\Delta$, put $p=1/q$. Then
$$
 \boxed{\quad k+\sum_x\min\{1,p^2 n_2(x)+p^3 n_3(x)\}
                  \ \ge\ p e(D)/2 .\quad}                       \tag{1}
$$
One may instead count just distinct paths with overlapping end rows,
paying $p^j$ per path. One may mix the rules by paying for some
points first and counting distinct paths for the remaining points.

**Proof.** Map the two shores independently and uniformly, vertex
by vertex, to points and nonvertical lines over the field of order
$q$. Keep incidences, vetoing an edge if at either end another
$D$-neighbour has the same image as the opposite end. As in
[FewPairs §2](FewPairs.md), the survivor $F$ has no four-cycle
and each edge survives with probability at least $p/2$. A specified
simple path of length $j$ survives with probability at most $p^j$.
Expose images along the path, ignoring vetoes. Each fresh image
has incidence probability exactly $p$ given the preceding ones.

For the point rule delete $x$ if any counted path survives. For
the distinct-path rule discard one edge of each offending surviving
path instead. These actions can be simultaneous, since edge removal
cannot create paths. Call the remaining graph $F'$ and the deleted
points $Z$. On every simple path of length at most three in $F'$
the two end rows are now disjoint after restriction.

Use singleton sites and one pair site per edge of $F'$, in left
blocks as in [FewPairs §1](FewPairs.md). Recall the properties
of that ordered construction. The template is triangle-free,
adjacent requests are disjoint, and an independent set of sites
requests at least its size in distinct labels. Each template
adjacency has an $F'$ edge between the requests. This last fact
holds for singleton joins and is inherited when copying their
old neighbours. Thus **any** two labels on opposite sides of a
template edge are at distance at most three in $F'$, using at most
one internal edge of each request.

Replace $P$ in $H-Z$ by the sites with the corresponding row
unions restricted off $Z$. Template edges are bare. Rows contain
no triangle and support no edge bare in $H$, so the output is
four-clique-free and the exterior part of any safe selection is
safe in $H$. It can take all requested labels of the selected
sites in $H$. An old bare neighbour remains isolated in its site
row and hence makes a bare contact, and a selected site forbids
every triangle through a requested label by testing its opposite
edge. Labels are independent. Consequently the output cap is at
most $C$, even if deleting $Z$ changed some supports. Its order
is $L(C)-k-|Z|+e(F')$. Taking expectations proves (1) and both
variants. The same computation gives an expected gain certificate
in a nonextremal input, with the actual order slack replacing $k$.

## 2. The hub cut

Fix the graph and marked hub $h$ of [TopComponents](TopComponents.md).
Take any independent extension $\{h\}\cup P$, $|P|=b$, and put
$X=N_G(h)$. Join centres sharing a neighbour outside $X$ in a graph
$B$ on $P$. Write $d=e(B)$. Split whole components into two parts
of size at least $\epsilon b$ each, for fixed $\epsilon>0$. Consider
only length-three paths between the parts with interiors outside
$X\cup P$. Let $m$ be the size of **any maximal packing** with
disjoint interiors and distinct unordered endpoint pairs.
Then
$$
 \boxed{|X|+m=\Omega_\epsilon\left(
            \min\{b^{3/2},\, b^3/(1+d)\}\right).}                 \tag{2}
$$
This also holds for any vertex $h$ with the stated independent
extension. The special hub supplies additional simultaneous routes
below.

Delete $X$ and the $2m$ interiors. Use all cross pairs except the
$m$ packed pairs as $D$. Their rows are disjoint and anticomplete
by the component cut and maximality. Each single row is safe with
its bare neighbours isolated, so the pair rule applies. No
length-three request path can have overlapping ends. Each pair in
$B$ has at most $b$ possible middle labels for length two. Thus
$$
 |X|+2m+p^2bd\ \ge\ p(|P_1||P_2|-m)/2 .                          \tag{3}
$$
If $m\ge\epsilon^2 b^2/2$ we are done. Otherwise choose the least
power of two $q$ at least
$\max(2\sqrt b,8d/(\epsilon^2 b))$. The error is at most
$p\epsilon^2 b^2/8$, proving (2). In (3) the error can also be
replaced by
$\sum_{x\notin X\cup P}\min(1,p^2 b\binom{|N_G(x)\cap P|}2)$,
which can be much smaller when contacts concentrate.

In particular, if the largest component has size $w\le b/2$,
one can split greedily at $b/4$, and $2d\le b(w-1)$. The scale
in (2) is at least a constant times
$\min(b^{3/2},b^2/w)$. A linear bill with a balanced cut requires
quadratically many overlapping pairs and, by (1) with $p$ a
sufficiently large constant times $1/b$ up to rounding, at least linearly
many distinct shared points. The latter assertion concerns
$|X|+m=O(b)$ and counts only points surviving the deletion.

### Coexistence with the rooted tree

Fix any allowed forbidden first-step set and take the actual
rooted tree for $P$. If $B$ has $r$ components, each must receive
a direct hub arm, since every nonhub tree edge stays inside a
component. Reserve **all** tree interiors before the packing,
at most $2b$ points, and exclude all nonhub tree endpoint pairs
(they are internal anyway). The same proof adds at most $2b$ to
the left of (3). Hence whenever $|X|+b$ is little-oh of the scale
in (2), the full packing order survives simultaneously with this
tree. One can also take one centre per component, split those
$r$ representatives evenly and repeat with $d=0$, reserving just
the hub arms to those representatives if chosen at their ends.
This gives scale $r^{3/2}$ against $|X|+O(r)$. No new extremizer
or compatible choice of independently obtained witnesses is used.

### Cuts through a connected overlap graph

There is also a version requiring no component split. Let $d_0,d_1$
count the within-part and crossing edges of $B$ for an arbitrary
balanced split. Pack only three-edge paths as before. Exclude the
$d_1$ crossing pairs from $D$ as well. If
$d_1\le |P_1||P_2|/2$, then
$$
 |X|+m=\Omega_\epsilon\left(\min\left\{
 b^{3/2},\frac{b^3}{1+d_0},\frac{b^2}{\sqrt{1+d_1}}
 \right\}\right).
$$
Indeed the right side of (3) loses at most $pd_1/2$ and the
error becomes $p^2bd_0+p^3b^2d_1$, since two internal labels
specify the path for fixed opposite ends. Unless $m$ already
reaches $\epsilon^2 b^2/4$, take $q$ the next power of two at
least $\max(2\sqrt b,32d_0/(\epsilon^2 b),8\sqrt{d_1}/\epsilon)$.
Thus even a connected overlap graph with $o(b^2)$ edges forces
a superlinear bill on **every** balanced split. The same holds
after paying to remove $O(b)$ physical points that leave this
sparsity, by counting them in the initial deletion. This also
allows removal of the full tree interiors.

## 3. What still escapes

For example, two large cliques of $B$ each generated by a single
shared point have quadratic pair count but cost at most two by
the point rule. In contrast, with a private shared point per
same-side pair, the distinct-path cost on the complete bipartite
request graph is of order $p^2 b^3$. Even the exact template can
stall on this opening. Give each label a pendant and each same-side
pair a private common neighbour, with no other edges. All cross
requests are legal. In a left block, for every pair of right
neighbours the earlier singleton on the right becomes adjacent to
the later pair site. Their private common point must be deleted.
The symmetric statement holds at a right label by the same
processing-order argument. No four-cycle means no such pair is
counted twice. Thus the deletion bill is at least
$\sum_i\binom{\deg_F(i)}2\ge 2e(F)-b$, preventing superlinear
net gain by these schedules with unchanged rows off the deletion.

This triangle-free control is below maximum order at its cap.
The pendant edges give a matching, and all exterior points form
an independent set of size equal to the cap, so disjoint edges
already beat its order when shared points exist. It illustrates
the cost of dispersed overlap only. A single giant component can
also prevent a balanced component cut. Neither the hub tree nor
(1) yet forces an affordable opening in these regimes.
[Finite checks](pair_paths.py).
