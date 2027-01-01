# Two simultaneous returns or a linear pentagon opening

Fix a safe maximum $T$ of size $C$ in a four-clique-free graph.
Freeze the original forbidden cliques (bare edges and triangles).
Suppose no safe selection of size at least $C-g$ retains between
$C/3$ and $2C/3$ points of $T$, inclusive. Take $1\le g\le C/12$.

Then **every** disjoint safe selection $S$ of size $C-d$, $d\le g$,
supplies a linear-in-$g$ opening with two simultaneously safe shores.
The paths can be requested across different bisections online.
There is a second version with no contacts between opposite shores
of different blocks. We give a simultaneous order test in which
losses can be paid by other pentagons, even without connecting
the pentagons to each other.

## 1. A split with one discarded centre

Delete $D\subseteq T\cup S$, leaving $T',S'$. For each original
forbidden clique still contained in their union choose **any**
crossing pair. Both shores are safe so this is possible. Let $H$
be the resulting simple bipartite graph. Independent sets in $H$
are originally safe. Recompute this projection after each deletion,
dropping a triangle if even its unprojected point was spent.

Split $T'=A\sqcup B$. Seek a simple three-edge path in $H$ whose
two $T'$ points lie in different parts. Extra edges are allowed.

**If no such path exists**, one can partition all remaining points
except at most one point of $S'$ into two originally safe sets
with exactly $|A|,|B|$ top points respectively.

Indeed, a point of $S'$ seeing both parts can see only leaves of
$H$. Otherwise extend from a neighbour of degree at least two,
using any neighbour in the opposite part at the first end.
Thus each such point centres a whole star component. Outside
these stars every component meets at most one part, by following
successive two-step paths between top points. Orient the two
shores of each component into opposite returns, putting its top
points in their prescribed return. Isolated exterior points are free.
Collect all the mixed stars. Allocate their leaves to the first
return up to the required remaining quota, taking stars intact
in any order until possibly splitting one star. Put all remaining
leaves in the second return. Each intact star puts its centre
opposite its leaves. Discard only the centre of a split star.
This preserves the counts, possibly changing individual memberships.

Consequently if both counts are in the target interval and
$$
                    d+|D|\le 2g,                                  \tag{1}
$$
one return has size at least $C-g$, since together they have at
least $2C-2g-1$ points. This contradicts the gap. The rounding
by one is useful when the last star must be split.

## 2. Spending the actual sources

Start with any exclusions of size $z\le 2g-d$. As long as (1)
holds, bisect the remaining top as evenly as possible or prescribe
any split satisfying the interval test. An even split works
since at least $5C/6$ top points remain and $C\ge12$.
Choose the projection afresh. Take the path just forced and
spend the **whole** original source of each of its three edges.
This costs at most seven vertices including the four path points.
We get at least
$$
               m=\left\lfloor(2g-d-z)/7\right\rfloor+1             \tag{2}
$$
paths with physically disjoint evidence. The two top points of
path $i$ form $A_i$ and the two exterior points form $B_i$.
Both unions are safe at once. Only the four path points per
block are opened. Additional source points were reserved solely
for packing and may stay in the graph.

In a least failure of order $n>M(C)$ take $g=\lfloor\epsilon C\rfloor$
for fixed $0<\epsilon\le1/12$ and $d=\lfloor g/2\rfloor$.
Here $M$ is maximum triangle-free order at the given independence cap.
By [MixedReturns §4](MixedReturns.md) there are
$\Omega_\epsilon(C/\log C)$ disjoint choices of $S$ even after
excluding a small constant times $C^2/\log C$ exterior vertices.
Indeed the final remainder has order at most $M(C-d-1)$ by
smaller-cap comparison, and $n-M(C-d-1)>M(d+1)$ by disjoint union.
Use [Ramsey growth](RankLoss.md). Each layer gives (2) separately.
Exterior evidence is disjoint across layers. Top vertices can recur.

One can also exclude outsiders of degree into $T$ above
$K=O_\epsilon(\log C)$ before taking the layers. The degree sum
on $T$ is at most $C^2$ by neighbourhood safety, so choose the
constant in $K$ large enough for the preceding allowance.
Join two blocks when an original edge runs from the top pair
of one to the exterior pair of the other. Every induced graph
on $q$ blocks has at most $2Kq$ edges by charging the exterior
ends. Repeatedly taking a minimum-degree vertex and dropping its
closed neighbourhood leaves at least $m/(4K+1)$ blocks with
**no** such contact. Edges within a shore remain possible.

The full linear family already qualifies for the linked split
in [RecordSplits §§2–3](RecordSplits.md). At maximum order every
contact-only designation there therefore forces at least
$\lceil m/3\rceil$ disjoint exterior obstructions. The path
sources here need not be records from the earlier incidence packing.

## 3. Let other pentagons pay

Here is a different order test on any of the openings, including
the unthinned family. Write $A=\bigcup A_i,B=\bigcup B_i$.
Delete $Z$ outside the opening and keep the induced exterior $W$.
Install $m$ disjoint pentagons. Join each site to an originally
safe row in $W$, with adjacent rows disjoint. These rules preserve
four-clique-freeness and keep site edges bare. No original bare
edge gets a tip. For an originally safe $R\subseteq W$ cross out
a site if $R$ hits an isolate of its row or contains a row edge.
Such a site cannot accompany $R$. Write $p_i(R)$ for the
independence number on the uncrossed sites of pentagon $i$.

On the opening retain the points individually safe with $R$.
Delete a cover of the pairs within either shore making triangles
with $R$, choosing the cover freely. On the remaining points
project each original forbidden clique contained together with
$R$ and meeting both shores onto any crossing pair. Let $v$ be
the remaining point count and $\nu$ the maximum matching size
of this projection. By bipartite matching-cover duality there
is a **single** return of $v-\nu$ points with $R$. Indeed every
conflict is accounted for by individual availability, a covered
pair or a projected edge. Choices can depend on $R$.

**Exact optimization.** Maximizing $v-\nu$ gives the true maximum
return size. Fix an optimal return $Q$. All its points survive
the individual filter. Cover within-shore pairs by points outside
$Q$. For each remaining mixed conflict choose an opening point
outside $Q$ (one exists since $R\cup Q$ is safe) and project
to it and any opposite opening point of that conflict. Then
$Q$ stays independent. This proves the reverse bound. Finding
the optimal projection is not claimed efficient.

It suffices for every such $R$ that
$$
       \sum_i (2-p_i(R)) \ \ge\
       \min\{2m-C+|R|,\ 2m-v+\nu\}.                                \tag{3}
$$
The first alternative bounds output size directly and the second
decodes all selected sites together. Output exterior selections
are originally safe by the row rules. Thus the cap is preserved
and the gain is $m-|Z|$. When cross-block opposite contacts
are absent, the matching calculation separates over blocks after
the within-shore covers, but (3) still pools the payments.
One can make the exterior test exact too. Restrict to $R$ safe
in the output with no sites selected, evaluating bare edges in
the **whole output**. These $R$ are originally safe. A row
contact is bare exactly at an isolate since adjacent rows are
disjoint. Triangles meeting a site use one row edge. Thus a
maximum independent selection on the uncrossed sites of each
pentagon can accompany this same $R$. The first bound in (3)
is then necessary. The optimized second bound cannot relax it,
since every original return has size at most $C-|R|$.

In particular at maximum order with $|Z|<m$, some one such $R$
defeats even the best cover and projection for the fixed rows.
It has $|R|>C-2m$ and the simultaneous site request exceeds
**every** original return. The matching form is useful for
certifying payments by explicit choices before optimizing.
The exact version alone cannot prove good rows exist.

## 4. Strict pooling control

Use $m\ge2$ disjoint paths $a_i,b_i,c_i,d_i$ in order, with
top-side pairs $a_i,c_i$. Attach private leaves $x_i$ at $a_i$
and $y_i$ at $d_i$. The cap is $3m$ by a perfect matching
and bipartiteness. Open the paths. Put singleton row $x_i$ at
sites 0 and 2 of the **next** pentagon cyclically, singleton
row $y_i$ at site 1 there and empty rows elsewhere.

An exterior selection can lose one unit of path capacity exactly
when it takes both leaves of that path. The middle edge then
remains. With at most one leaf the path still pays two.
Exactly in the two-leaf case the next pentagon loses one unit,
since sites 3 and 4 are adjacent. Thus (3) always holds and
the order grows by $m$. With just the two leaves of one path
selected, its own pentagon can still request two points while
that path can pay only one. A per-block return test fails on
these same rows. This control illustrates the payment rule only.

The gap hypothesis supplies the linear opening, not rows satisfying
(3). Neither the gap nor an affordable row assignment has been
proved universal. The alternative mixed near-maximum also need
not give an order gain.

[Finite checks](split_centres.py)
