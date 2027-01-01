# Keeping only the targets that pay

Opening labels can make many crossing edges bare. Keep those
edges bare. In the remaining graph we can **discard entire
classes of target edges**, including edges with surviving tips.
This can expose triangles of the original graph. A single
correction per discarded bundle covers the exposure and also
returns the labels. The other bundles pay for a genuine cap drop.

The comparison in §4 has arbitrarily large arrays of the kind in
[NearBundlePacking](NearBundlePacking.md). Keeping all targets
fails at the specified depth, even with additional physical
deletions. Keeping a proper subset pays at that same Ramsey jump.
There is no claim of optimality over arbitrary changes of edges.

## 1. A projection with a cap bound

Use the [near-maximum setup](NearBundlePacking.md). In particular
$H$ has order $n-k$, is four-clique-free and has independent
labels $I$ of total ticket count $B$. Put $c=C-d$, $d\ge1$.
For every safe $T$ in $H$ we have
$$
                     |T-I|+b(T\cap I)\le c .                     \tag{1}
$$
Safety excludes bare edges and triangles. On the remaining
exterior $U$ of order $n-k_0$, keep the forbidden pairs $F$
of that setup, including all surviving bare edges of $H$.
Every member of $F$ is bare on $U$. Pay for removing all
singleton blockers too, increasing $k_0$ accordingly. In the
near-maximum setup these cost at most $2B$ in total once the
four-point extension applies. Hereafter use the updated $U,k_0$.

Group all remaining pairs tipped in $H$ by a label, except those
already forbidden by $F$, into $B$ bundles, allowing empty
bundles and repeated membership. Call the union of the pairs
the targets. Require that on every trace (a subset of $U$
avoiding $F$ and the triangles of $H$) the pairs present from
each one bundle have a common point if nonempty. This is the
conclusion of the four-point test, preserved under restriction.

Build a fixed edge set $O$ on $U$.

* Include $F$ and the three sides of every triangle having no
  target.
* In each bundle consider any two disjoint pairs. If their four
  points avoid $F$, retain the three edges of **one** triangle
  on those points. The trace test guarantees one.
* Retain every triangle of three pairs in the same bundle.

The last two rules are unnecessary within a bundle all of whose
pairs have a common label as tip. Its points are in one
triangle-free neighbourhood, so disjoint pairs already clash
via $F$. In general the rules ensure that any set avoiding
$F$ and the retained triangles still has the one-point property.
Indeed the only pairwise intersecting family of distinct pairs
with no common point is a triangle.

Activate any set $A$ of bundles and take the spanning graph
$$
                    J_A=O\cup\bigcup_{i\in A} P_i,                \tag{2}
$$
where $P_i$ is the edge list of bundle $i$. Other edges of
$H[U]$ need not survive. Delete a set $Z$ meeting every triangle
of $J_A$ containing a pair of an activated bundle. Then
$$
 \boxed{\quad s(J_A-Z)\le c-|A|,\qquad
                  \text{order}=n-k_0-|Z|.\quad}                  \tag{3}
$$

**Proof.** The graph is four-clique-free by restriction. Take
an intrinsically safe $S$ in the output. It avoids $F$ and all
the fixed triangles. Every surviving active pair is bare, so
$S$ contains none. Remove at most one point for each of the
$B-|A|$ inactive bundles to hit all target pairs present in $S$.
The resulting set $S'$ avoids every old triangle: one without
a target was retained, and one with a target has lost a vertex.
Old bare edges were retained as well. All labels can now be
added together in $H$, since singletons are absent and every
opposite pair is either forbidden or hit. By (1),
$|S|\le |S'|+B-|A|\le c-|A|$.

In particular the selected set $S$ itself need not be an old
trace. Merely bounding the corrections on old traces without
the two extra triangle rules would leave a gap in this argument.

For $M(j)$ the triangle-free Ramsey order, the test at a first
failure is $k_0+|Z|<n-M(c-|A|)$. Alternatively a loss strictly
below $\Delta_{d+|A|}(C)=M(C)-M(c-|A|)$ is sufficient at
$n>M(C)$. All costs are for a single output.

## 2. Sampling the bundles

For each physical triangle of $H[U]$, list the inclusion-minimal
sets of bundles whose activation retains all three sides in
(2) and activates at least one of its sides. These certificates
have sizes one to three. If there are missing sides choose a
bundle supplying each of them. If all sides are fixed, choose
one bundle using a side. Minimize the lists. This permits sides
with several different labels or memberships.

Choose any preliminary deletion $Y$ and use only triangles off
$Y$. Assign each certificate occurrence to one point of its
triangle, allowing different assignments on the same triangle.
Let $\mathcal L_v$ consist of the distinct certificates charged
to $v$. Draw $s$ of the $B$ bundles uniformly without replacement,
and delete a point if at least one certificate in its list is
contained in the draw. This hits all required triangles. Thus
at the least failure, for every assignment and $1\le s\le B$,
$$
 n-M(c-s)-k_0-|Y|
 \ \le\ \sum_{v\notin Y}\Pr(\exists Q\in\mathcal L_v: Q\subseteq A)
 \ \le\ \sum_{v\notin Y}\min\left\{1,\sum_{Q\in\mathcal L_v}
                  \frac{(s)_{|Q|}}{(B)_{|Q|}}\right\}.             \tag{4}
$$
Here $(a)_j$ is a falling factorial. The first sum is the exact
mean physical cost. Either upper bound falling short gives the
graph of (3). This uses the same physical accounting as
[PairedTips](PairedTips.md), now with a variable output cap.

## 3. When three activations are essential

For instance, suppose every triangle of $H[U]$ contains a target
and each bundle is within a single label's link. Then $O=F$.
A triangle needs three different bundles, since two sides seen
by the same label would give a four-clique. The same conclusion
applies whenever all nonempty certificate lists use only triples.

Let $N_3=\sum_{v\notin Y}|\mathcal L_v|$. At $B=\Theta(C)$,
$k_0+|Y|=o(C^2/\log C)$, a bound $N_3=O(C^2/\log C)$
already pays. Indeed take $s=\lfloor\theta B\rfloor$ for a
sufficiently small fixed $\theta>0$. By disjoint union and
[Ramsey growth](RankLoss.md),
$$
 n-M(c-s)\ge M(s)=\Omega(\theta^2 C^2/\log C),
$$
with an absolute Ramsey constant and the fixed lower bound on
$B/C$. The expected additional deletion is at most
$\theta^3 N_3$. Choose $\theta$ first, then $C$ large.

More sharply, if $k_0+|Y|=O(C)$ take
$s=\lceil K\sqrt{C\log C}\rceil$ with a sufficiently large
fixed $K$. Then $M(s)-(k_0+|Y|)=\Omega(C)$, so (4) forces
$$
                       N_3=\Omega(C^{5/2}/\log^{3/2} C).         \tag{5}
$$
This counts distinct point and triple combinations, even after
optimizing their assignment. It does not count unlabelled
triangles with multiplicity at will. Unary and binary certificates
can obstruct this saving and must be included in (4) when present.

### Simultaneous witnesses inside every draw

There is also a deterministic conclusion with no multiplicity
assumption. Fix **any** $s$ bundles and $1\le h\le s$. Put
$P_h=n-M(c-h)-k_0-|Y|$. For any integer $r\ge1$, pack
certificate occurrences on these bundles outside $Y$, with
disjoint physical triangles and at most $r$ uses of each
bundle. In a least failure every maximal such packing has size
at least
$$
                 \min\{P_h/3,\ r(s-h+1)/3\}.                    \tag{6}
$$
Indeed if $m$ occurrences violate the bound, delete their
$3m$ points and deactivate the saturated bundles. At most
$3m/r<s-h+1$ bundles were saturated. At least $h$ remain.
Any remaining triangle containing an active side in the new
projection would supply a fresh certificate, since the lists
were defined for every possible activation. Maximality rules
this out, so (3) pays at depth at least $d+h$.

For $s=\lfloor\theta B\rfloor$ at linear $B$, fixed
$0<\theta\le1$, $k_0+|Y|=o(C^2/\log C)$, take
$h=\lceil s/2\rceil$ and $r=\lceil C/\log C\rceil$.
This forces $\Omega_\theta(C^2/\log C)$ disjoint physical
triangles with bounded use of each bundle. If certificates
require three activations then every one of these triangles
uses three different bundles **inside the prescribed subset**.
The packing may change with that subset. This is stronger than
finding many diamonds whose other two sides might disappear
when the unused targets are discarded.

## 4. A control with genuine lost support and a tight ticket bound

Let $q$ grow. Use $s=q^2$ main labels $x_{ij}$ for
$1\le i,j\le q$ and $2q$ auxiliary labels $y_i,z_j$,
all independent, with one ticket each. Write $B=s+2q$.
Use disjoint cells as follows.

* Give each label $m$ private triangle cells, for any $m\ge2$.
  Designate one side of each with that label.
* Give each main label a mixed triangle cell. Designate its
  three sides $x_{ij},y_i,z_j$, one each.

At each label put the two endpoints of each designated side
on opposite shores, arbitrarily. Join the label to both shores
and complete the bipartite graph between the shores. A cross
edge between different cells at the same label will be called
an off-diagonal edge.

Add a neutral point for each cell. For each of the following
pairs add a separate length-three path between its ends using
two fresh internal vertices, keeping all existing edges:

* each neutral point with each vertex of its cell,
* each undesignated side in a private cell,
* each off-diagonal edge.

Write $f$ for the number of cells and $a$ for the number of
added paths. All path edges are bare. A path contributes at most
one internal point, and none if both terminals are taken.

### Triangles and cap

The only exterior triangles are the cells. To see this, an edge
between cells joins vertices carrying a common label. Each vertex
carries at most one main label, one row label and one column
label, and at most two labels in total. A given pair of distinct
labels occurs together at most once. A triangle spanning cells
with two sides at one label is impossible: the two other ends
lie on the same shore and cannot share a second label by that
uniqueness. A triangle on three distinct labels would require
all three label pairs to occur. They must be $x_{ij},y_i,z_j$
and the three vertices are in that one mixed cell. An undesignated
private side cannot take part in a triangle across cells since
one endpoint carries no label. Each label's neighbourhood thus
induces just its bipartite link. This proves four-clique exclusion
and shows that off-diagonal edges become bare on opening.

The cap of the component is exactly $c_0=a+f+B$. The same
upper bound holds with all ticket weights. To verify it, charge
the paths initially at one each, subtracting one for each pair
of selected terminals. Among the neutral point and the three
cell vertices the net contribution, accounting for the first
two kinds of paths, is at most one, plus one if a designated
pair is selected. At most one designated pair per cell is
selected since the triangle is forbidden. For a label with $j$
selected designated pairs, the off-diagonal penalties include
at least $\binom j2$ distinct paths. A selected label allows
no such pair. Thus at most one net bonus per absent label
remains. This proves the bound including selected labels.

For equality through **any prescribed subset of labels**, take
one private designated pair for each absent label, and neutral
points in all other cells. Fill each path with one allowed
internal point. There is no off-diagonal penalty and every
triangle is respected. With no labels selected this is still
safe after opening: the selected pairs retain private tips.

### Compare the projections

Take $F$ to be all bare edges after opening. One bundle per
label contains its designated pairs. These have the one-point
property since two different pairs at that label clash across
a bare off-diagonal edge. There are $mB$ disjoint private
supporting triangles, with every pair of cells of the same label
forcing lost support. No exterior triangle lacks a target.

Keeping all targets retains the mixed triangles. One can still
take all main designated pairs in their mixed cells, with neutral
points elsewhere, if the auxiliary shore choices put the endpoint
shared with a main side on a consistent shore at that auxiliary
label. Make those choices from the start. This avoids every
off-diagonal edge. All paths can contribute one point. Thus
the all-target projection has rank at least $c_0-2q$.
Activating just the main bundles gives a triangle-free projection
with rank at most $c_0-s$ by (3).

For an exact jump comparison put $g=\lfloor s/3\rfloor$ and
$$
              k=\Delta_{1+s}(C)-B-g .
$$
In the input add a separate $K_{k-1,k}$ with a seed on the
larger shore, and disjoint triangle-free padding of cap
$C-c_0-k$ and maximum order at that cap. Opening the seed and
its neighbours costs $k$ and leaves $k-1$ isolates besides the
component and padding. Hence $c=C-1$, $k_0=k+B$.
The main-only output loses $\Delta_{1+s}(C)-g$ and pays strictly.

At the same target cap $c-s$, either keeping the exterior as is
or keeping the all-target projection permits at most $g$
additional deletions under the weak jump budget. In either
graph the selection using all main mixed pairs gives size
$c-2q$ before deletion. Each deleted vertex costs at most two
points: omit it if selected and break any selected pair whose
cell tip it removes. Different selected pairs have disjoint
cells. The remaining chosen edges are supported, and all other
parts were independent. Since $2q+2g<s$ for large $q$, neither
competitor reaches the target cap.

For each fixed component choose $C$ arbitrarily large by the
telescoping argument of [MaskSlack §4](MaskSlack.md), now at
depth $s+1$. On $[N,2N]$ the mean jump is $O((s+1)N/\log N)$.
Choose $N$ so large that $c_0=o(N)$ and $(s+1)/\log N=o(1)$
as $q$ grows. For explicit ratio control take an integer
$u\ge c_0$ plus four times an upper bound on this mean, rounded
up. Then $u=o(N)$ and the mean jump at $u$ is $O(uN/\log N)$.
Choose $C$ meeting four times both means. This gives
$c_0+k\le u$, so the padding alone has order
$(1-o(1))M(C)$. Also $k\ge2$ for large $q$ by
$\Delta_{1+s}(C)\ge M(1+s)$. The input is strictly below
$M(C)$ because the larger-than-benchmark output at cap $c-s$
is triangle-free.

This comparison is at one opening and depth, with no claim
against general edge changes or other reductions. The example
has sublinear ticket total relative to the padding scale.
The unresolved case in a first failure includes dense fixed
ordinary triangles or guards and high multiplicity of distinct
trigger sets. [Checks](selective_targets.py) test the projection,
the physical charge and the control. The general proofs are on paper.
