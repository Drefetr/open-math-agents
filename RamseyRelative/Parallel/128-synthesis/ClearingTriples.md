# When a surviving target needs three activations

A triangle can appear on one activation and still require three
activations to **resist clearing**. The distinction changes the
power of the sampling probability in the smaller-cap comparison.
There are two ways to count the triples. The second uses only
the two ends of each target, however many tips support it.

## 1. Clearing after the draw

Use [SelectiveTargets §§1–2](SelectiveTargets.md). The opened
four-clique-free graph $H$ has independent labels $I$ with $B$
tickets in total. For every safe $T$ in $H$,
$|T-I|+b(T\cap I)\le c=C-d$, where $d\ge1$. Safety excludes
bare edges and triangles. After removing the labels and blockers
the exterior $U$ has order $n-k_0$. Keep the forbidden bare pairs
$F$ and all prescribed guard triangles from that projection in $O$.
In particular these include all triangles without a target.
Avoiding the guards and $F$ makes the pairs present from each
bundle hittable with one point. Write
$$
 J=O\cup\bigcup_{i=1}^B P_i,\qquad
 J_A=O\cup\bigcup_{i\in A}P_i .
$$
Fix a preliminary deletion $Y$ throughout and compute lists on
$J-Y$. Draw $A$, delete further points $Z$ and start from
$J_A-(Y\cup Z)$. Pin every remaining edge of an active bundle.

At a vertex $z$ take a connected component with edges of its
current link (the graph induced on its neighbours). If bipartite
with all pinned spokes in one shore, retain that shore and erase
the spokes to the other. Either shore works without pins.
Every triangle lost has a retained spoke now bare, since it has
no remaining neighbour in its link component. Bare edges are
never erased. This is a special case of the local method in
[TargetRows](TargetRows.md). Repeat until stuck.

If no pin is still in a triangle, the output has
$$
                 s\le c-|A|,\qquad |V|=n-k_0-|Y|-|Z|.            \tag{1}
$$
Indeed every safe set avoids the original guards on surviving
points and all pinned pairs. Remove one point if needed per
inactive bundle. All targets have then been hit, all old bare
edges are respected, and all labels may return together in $H$.
The ticket bound gives (1). The argument also works when a
guard itself uses a pin.

## 2. Charging the tip

Suppose each nonempty bundle lies in the neighbourhood of one
label of $H$. For a target $xy\in P_i$ and any triangle $xyz$
of $J-Y$, the tip $z$ cannot be in that neighbourhood, by
four-clique exclusion. In particular no $i$-spoke occurs at $z$.

In the link of $z$ in $J-Y$ inspect just the component containing
$xy$. Make the following lists for that occurrence.

* If nonbipartite, list $\{i\}$.
* Otherwise, for every two spokes to opposite shores of that
  component belonging to bundles $j,k$ respectively, list
  $\{i,j,k\}$. Repetition $j=k$ gives a pair.

Charge each occurrence to any vertex of $xyz$, merging equal
sets at a point. Delete points with a listed set contained in
$A$. This guarantees (1). Otherwise a surviving pinned triangle
at termination has a current component at its tip contained in
the original component. In the bipartite case its two shores
must both have pins, since otherwise the step is available.
The two pins give the listed set, a contradiction. Shrinking
components cannot invalidate this implication.

In particular, **only triples** are necessary if these tip
components are bipartite and each bundle's spokes there lie on
one shore per component. The latter condition is automatic for
matching bundles. Neither restriction concerns unrelated link
components. For a given bipartite component, if $a$ different
bundles supply opposite edges and $p,q$ different bundles supply
spokes to the two shores, charging at the tip costs at most
$apq$ distinct triples before merging. No bound on the number
of triangles without targets is required.

## 3. Charging the ends instead

Here is an alternative requiring no count of opposite edges at
tips. Assume at each end of each target that every link component
containing the other end is bipartite. Require the following
compatibility in each such component.

* Spokes of any one bundle are on one shore.
* For $xy\in P_i$, a bundle $j$ cannot supply both a spoke at
  $x$ opposite $xy$ and a spoke at $y$ opposite $yx$.

Opposite means in the same link component on different shores.
The second condition follows from the first when bundles contain
all targets induced on their endpoint sets. Indeed those two
spokes would put $x,y$ in the endpoint set of $j$, hence
$xy\in P_j$. This includes one full bundle per label with
membership at every tipping label. Alternatively it suffices
that, locally, all target spokes with both ends in a given label
neighbourhood are on one shore per component.

For each $xy\in P_i$ let $D_x(y)$ list the distinct bundle
indices on spokes opposite $xy$ at $x$, and define $D_y(x)$
symmetrically. An isolated link point gives an empty list.
Use the triples
$$
              \{i,j,k\},\qquad j\in D_x(y),\quad k\in D_y(x).
$$
Charge each to either $x$ or $y$. The two conditions give three
distinct indices. A surviving pin in a triangle needs an
opposite pin **at each end** in the terminal graph. These give
a charged triple already in the original lists. Thus (1) holds
and the total number $N_3$ of distinct point and triple entries
satisfies
$$
 N_3\le\sum_i\sum_{xy\in P_i,\ x,y\notin Y}|D_x(y)|\,|D_y(x)|.     \tag{2}
$$
One can choose the tip or end proof separately for each pin,
or each supporting triangle, using the applicable hypotheses.
In the end proof the same entry can clear every tip of a pin.

There is a further deterministic restriction when using the
end proof throughout. Follow a terminal triangular pin to an opposite
pinned spoke in its current component and continue at the far
end. Each next pin is itself triangular. A repeated directed
edge gives a closed nonbacktracking walk with every three
successive bundle indices distinct, including across the join.
One may therefore first discard transitions outside directed
cycles in the original transition graph of oriented triangular pins
(states include the bundle index). Current opposite transitions
remain opposite in the original bipartite components. Only
triples along such cycles are needed in (2). Indeed a nonempty
terminal obstruction supplies at least one whole surviving cycle,
even if the starting pin is outside it. Charging the middle pin
of each consecutive triple on those cycles rules this out.

## 4. The price

Let $\mathcal L_v$ be the merged lists. At a first failing cap
$n>M(C)$, where $M$ denotes maximum triangle-free order at
the indicated independence bound, every uniform draw of size
$s$ is subject to the smaller-cap comparison. Taking means,
$$
 n-M(c-s)-k_0-|Y|
 \le \sum_v\Pr(\exists Q\in\mathcal L_v:Q\subseteq A)
 \le \sum_v\min\left(1,\sum_{Q\in\mathcal L_v}
                           (s)_{|Q|}/(B)_{|Q|}\right).            \tag{3}
$$
Here factorials are falling. This charges actual vertices as in
[PairedTips](PairedTips.md). If the upper bound falls short,
some draw and the ensuing clearing give the smaller-cap graph.
With triples alone the cost vanishes for $s\le2$.

For $B=\Theta(C)$ and $k_0+|Y|=O(C)$, the proof of
[SelectiveTargets (5)](SelectiveTargets.md) now forces
$N_3=\Omega(C^{5/2}/\log^{3/2} C)$ even if all the original
trigger lists contained singletons. Indeed take
$s=\lceil K\sqrt{C\log C}\rceil$ for a sufficiently large
constant $K$. Disjoint union gives $n-M(c-s)\ge M(s)$,
leaving $\Omega(C)$ after costs, against $(s/B)^3N_3$.

In particular suppose the end hypotheses hold and the bundles
are matchings inside individual label neighbourhoods. Each has
at most $c/2$ pairs since a neighbourhood is safe in $H$.
If $D$ bounds the number of distinct incident bundles at a
point, (2) gives $N_3\le BcD^2/2$. Thus
$$
                       D=\Omega(C^{1/4}/\log^{3/4} C).            \tag{4}
$$
Below this scale the construction pays regardless of tip
multiplicity. This conclusion uses the ticket and opening
hypotheses above. There is no proof that an actual first failure
supplies such a compatible opening or that (2) is always small.

## 5. A control at the same jump

For $B$ independent labels give each $m\ge2$ disjoint cells.
A cell has a hub $z$ on a four-cycle $a,u,v,b,a$ (join the hub
to all four rim vertices) and a neutral point. For each label
join it to all its $a,b$ points and complete the bipartite
graph between those two lists. The diagonals $ab$ in individual
cells are the targets. All other edges between the lists are
off-diagonal. Add a separate length-three path with fresh
interior for each off-diagonal pair and for every pair among
the six points of a cell except $ab$, retaining existing edges.

Path edges are bare. Exterior triangles are exactly the hub
triangles, since cross-cell edges only connect the two shores
and no hub sees two cells. Each label sees a bipartite link,
so the graph is four-clique-free. Let $a_0$ count paths and
$f=mB$ cells. The ticket bound with one ticket per label is
tight at $c_0=a_0+f+B$. Each path contributes at most one
interior point and zero if both terminals are selected.
Consequently $r$ chosen cell points contribute at most
$r-\binom r2+\mathbf1_{ab\text{ chosen}}$ net. Two chosen
diagonals of one label incur off-diagonal penalties, and a
selected label forbids its own diagonals. This gives the bound.
Take one diagonal per absent label and neutrals elsewhere,
filling each path once, for equality.

Open the labels, putting all newly bare off-diagonals in $F$.
These enforce the one-point test within each bundle. All hub
triangles except $zab$ are guards. Every raw projection $J_A$
still admits the full $c_0$ selection with all labels absent.
An inactive diagonal is missing and an active diagonal still
has its hub. After $r$ additional vertex deletions at most
$2r$ points of this selection need be dropped, omitting deleted
points and breaking selected diagonals whose hub is lost.
Yet every active bundle triggers $m$ disjoint unary triangles.
The link at each such hub is a four-cycle without pinned
spokes. Splitting there leaves the diagonal bare. At full
activation the result is triangle-free and has cap at most
$c_0-B$.

For the exact price use [SelectiveTargets §4](SelectiveTargets.md)
with $s=B$, $g=\lfloor B/3\rfloor$ and
$k=\Delta_{1+B}(C)-B-g$. Adjoin a separate $K_{k-1,k}$
with seed on the larger shore and triangle-free Ramsey padding
of cap $C-c_0-k$. The same telescoping choice there, for each
fixed component and sufficiently large $C$, gives $k\ge2$ and
nonnegative padding, with input order approaching $M(C)$ in
ratio along the sequence. Opening the seed and neighbours
leaves $k-1$ isolates and $c=C-1$. With the labels removed
$k_0=k+B$. At depth $1+B$ even $g$ extra deletions on any raw
projection cannot buy the required drop since $2g<B$. Splitting
pays with slack $g$. The triangle-free output puts this control
strictly below first-failure order for $B\ge3$. This separates
raw projection from clearing at this opening only. The local
move itself was available in TargetRows.

[Checks](clearing_triples.py) exercise the two lists, the
projection and the control. The general arguments are on paper.
