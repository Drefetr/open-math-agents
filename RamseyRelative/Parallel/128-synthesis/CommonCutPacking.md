# One packing across all balanced cuts at the hub

Fix a least failing cap $C$, maximum order $n=L(C)>M(C)$,
and the graph and marked hub $h$ of [TopComponents](TopComponents.md).
Safety excludes bare edges and triangles in this graph. Put
$g=\log C/\log\log C$. For sufficiently large $C$ there is an
independent extension $\{h\}\cup P$ with the following properties.

* There are weights $w_i\ge0$ on $P$ with sum $N=\Omega(n)$ and
  maximum $O(C/g)$. Thus at least $\Omega(C/\log\log C)$ centres
  carry positive weight.
* Reserve a rooted tree given by the hub theorem, with any allowed
  forbidden first steps. Even after excluding a further sufficiently
  small constant fraction of the graph there is **one** family of
  $\Omega(n)$ disjoint exterior forbidden cliques. Each has a fixed
  edge $xy$ and distinct fixed owners $i,j\in P$ giving a path
  $i,x,y,j$. Its entire clique, including any third vertex, avoids
  $N(h)$, the labels, the reserved tree interiors and the exclusion.
* For **every** cut of $P$ with at least $N/4$ weight on each side,
  at least $\Omega(n/\log C)$ of these fixed paths cross the cut.
  Each label occurs at most $w_i$ times. The same pair may recur.

In particular even the dispersed-overlap case of
[PairPaths](PairPaths.md) admits this common packing on a chosen
extension. There is no restriction on sharing neighbours. The
selection of the packing does not require the cut in advance.
The proof uses the internal [mixed conflict bound](MixedConflicts.md)
and classical Ramsey growth, without the stronger independence
preprint used in parts of [DensePools](DensePools.md).

## 1. Assigning the exterior before choosing a region

Let $D=G-N[h]$ and take a maximum **independent** set $P$ in $D$.
For $Y\subseteq V(D)-P$ write $A=N_D(Y)\cap P$. Any independent
set in $Y$ can replace $A$, so $\alpha(G[Y])\le |A|$.

We claim $|Y|\le K(C/g)|A|$ for an absolute $K$. Write $m=|Y|$
and $a=\alpha(G[Y])\le C$. We can assume $m>C a/g$ and $a>0$.
The elementary bound $m\le a(1+a+a^2)$ follows by covering with
closed neighbourhoods of a maximal independent set and doing
the same inside each triangle-free link. Thus $\log a=\Theta(\log C)$,
and $m\ge a^{3/2}$ for large $C$. Apply the pair-list case of
[MixedConflicts §1](MixedConflicts.md) with independence cap $a$
and all edges of $G[Y]$ as the list. It gives
$\Omega(g m^2/a)$ edges. There are at most $Cm/2$, because in
$G$ a whole neighbourhood is safe. This proves the claim.

Hall with $\lceil KC/g\rceil$ slots per label assigns every exterior
vertex of $D$ a neighbouring owner in $P$. Take the expanding
region $U$ of [ContactBudget §4](ContactBudget.md) inside
$V(D)-P$, which has order $n-O(C)$ before choosing $U$.
Here $n=\Theta(C^2/\log C)$ by the order bounds there.
Set $N=|U|$ and $w_i$ equal to the number assigned to $i$ in $U$.
All cuts and exclusions below use these same weights.

## 2. Surviving distances with actual conflicts

On $U-Z$ use the graph whose edges are all sides of original
forbidden cliques contained there. A triangle must survive whole.
Write $\eta\le1$ for the constant of ContactBudget (8).
If removal of $Z$ leaves no such edge between two parts, then
$|Z|$ is at least $\eta$ times the smaller part size, by assigning
$Z$ to either part and taking the empty crossing cover.

Here are explicit robustness details. For $|Z|\le\eta N/1000$,
start with $U-Z$ and repeatedly discard a nonempty subset $S$ of
at most half the current order having fewer than $\eta|S|/8$
external neighbours in the current **induced graph** of the
fixed conflict graph on $U-Z$. If $B$ is the union discarded,
its boundary in the remaining graph has size at most $\eta|B|/8$.
At the first time $|B|\ge N/16$, we have $|B|\le17N/32$.
After deleting $Z$ and that boundary the smaller side has size
at least $|B|/2$ (use $N-|Z|-(1+\eta/8)|B|$ for the other side).
This contradicts the preceding separator bound since
$|Z|+\eta|B|/8<\eta|B|/2$. Deletion can only remove original
conflict records. Thus the procedure stops with more than $7N/8$
points. Balls there grow by a factor at least $1+\eta/8$ up to
half order, giving diameter at most
$$
                 D_* = 2(1+\lceil\log_{1+\eta/8} N\rceil).
$$
An edge on such a route may have its third vertex in the discarded
part, but always outside $Z$. Only $Z$ is unavailable for packing.

## 3. Choosing records once

Give the balanced label cuts any probability distribution. Let
$\rho(x,y)$ be the probability the owners of $x,y$ are separated.
This pseudometric obeys the triangle inequality pointwise before
averaging. On the large surviving region of Section 2 each cut
has at least $N/8$ points on either side. Two independent uniform
points there therefore have mean distance at least $1/32$.
Some pair has at least that distance, so on a shortest route some
edge separates at least
$$
                        \lambda=1/(32D_*)
$$
of the distribution. Its owners are distinct. Reserve any surviving
forbidden clique supplying the edge, using at most three points.

Initially exclude tree interiors and any extra points totalling
at most $\eta N/2000$ inside $U$. This accommodates the tree
because it costs at most $2C=o(N)$. Run
$T=\lfloor\eta N/6000\rfloor$ steps, adding the entire chosen
clique to $Z$ each time. The Section 2 threshold holds throughout.
Start every balanced cut at weight one and halve its weight when
a chosen path crosses it. Use the normalized current weights in
the preceding argument. Balanced cuts exist by the maximum owner
load. At each step the total weight falls by a factor at most
$1-\lambda/2$. If a cut received $r$ paths then
$$
           2^{-r}\le 2^{|P|}\exp(-\lambda T/2),\qquad
           r\ge\lambda T/(2\log 2)-|P|.
$$
Since $|P|\le C=o(n/\log C)$ this proves the theorem. The weights
are a proof of existence and do not call for enumerating cuts.
Disjointness gives the owner load bound. Even after the choice,
deleting $o(n/\log C)$ arbitrary exterior vertices cannot remove
all the crossings of any balanced cut.

## 4. Consequences and limit

In the resulting multigraph on the labels, disconnecting all
pieces down to weight at most $N/2$ costs $\Omega(n/\log C)$
edge removals, by grouping whole pieces greedily up to $N/4$.
Even a **label** separator leaving components of weight at most
$N/2$ must contain $\Omega(C/(\log C\log\log C))$ labels. If its
weight reaches $N/4$ use the load bound directly. Otherwise group
surviving components to weight between $N/4$ and $3N/4$ and put
the separator on the other side. Every crossing uses a separator
label and consumes one unit of its load.

This controls fragmentation of one physical packing. It does
not give distinct endpoint pairs, and the edge of a packed
triangle need not be bare after a proposed rewiring. In particular
one may not count a routed conflict as a unit of cap recovery.
An affordable reduction or an order gain is still missing.
[Finite checks](common_cut_packing.py) exercise the assignment,
surviving supports and simultaneous weighting.
