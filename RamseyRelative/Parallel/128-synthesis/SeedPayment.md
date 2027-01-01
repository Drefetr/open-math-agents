# Turning a maximal payment into a smaller-cap construction

[OverlapCopies](OverlapCopies.md) left the large-payment case open.
Here a large payment can itself determine which vertices to return.
After maximizing over extensions of the inserted set, marginal payments
are available **without additive slack**, even on selections meeting
the reference set. They can fund extra copies in a smaller-cap graph.

This is a conditional reduction. The size of the clearing required
for the maximizing set remains decisive. Section 4 gives a family on
which the construction gains order and drops the cap even though every
vertex originally belongs to a maximum.

## 1. Maximize above the given insertion

Let $G$ be four-clique-free of order $n$ and safe rank $C$. Safety
excludes original bare edges and triangles. Fix any safe reference
$R$, not necessarily maximum. For safe $Y$ disjoint from $R$ put
$$
 \begin{aligned}
 p(Y)&=\min\{|D|:D\subseteq R,\ (R-D)\cup Y\text{ safe}\},\\
 r(Y)&=\max\{|T|:T\cap Y=\varnothing,\ T\cup Y\text{ safe}\},\\
 F(Y)&=p(Y)+r(Y)-C .
 \end{aligned}
$$
In $r$ the extension is unrestricted and can use points of $R$.
For the payment in [OriginalColours](OriginalColours.md) or
[ProtectedPayment](ProtectedPayment.md) on $Y_0\subseteq V$ with
$V,R$ disjoint safe, one has
$$
 F(Y_0)\ge p(Y_0)-|Y_0|-(C-|V|)-(C-|R|).
$$
Start from **any** such nonempty $Y_0$, or any nonempty safe seed
outside $R$. Fix a domain $A\subseteq V(G)-R$ containing $Y_0$.
Choose a safe $Y_0\subseteq Y\subseteq A$ maximizing
$F$ on these extensions. Only the absence of a strictly better
superset is needed. Write $p=p(Y)$, $r=r(Y)$ and $D=C-r=p-F(Y)$.
In particular $D\ge |Y|>0$.

For every $T$ safe with $Y$ and disjoint from it, and **every**
$Z\subseteq T\cap A$,
$$
       r-|T|\ \ge\ p(Y\cup Z)-p-|Z|.                               \tag{1}
$$
Indeed $r(Y\cup Z)\ge |T|-|Z|$ and $F(Y\cup Z)\le F(Y)$.
If $Y$ is inclusion-maximal among maximizers, the right side
improves by one for nonempty $Z$. No common optimizing extension
is assumed for different $Z$.

## 2. A smaller-cap order test

Take any $K\subseteq V(G)-Y$ meeting every original conflict
touching $Y$ at a point outside $Y$. All external neighbours
suffice. Write $U=V(G)-(K\cup Y)$. Choose nonnegative integer
bonuses $w_x$ supported on $X\subseteq U\cap A$. Require
$$
    p(Y\cup Z)-p\ \ge\ |Z|+\sum_{x\in Z}w_x                         \tag{2}
$$
for every nonempty $Z\subseteq X$ safe with $Y$. With the strict
tie-break above one may subtract one on the right.

Replace each vertex of $G[U]$ by $1+w_x$ independent twins, with
complete adjacency along retained edges. The output is four-clique-free
and has safe rank at most $r$. An output selection projects to a set
$T$ intrinsically safe in $G[U]$, hence originally safe. In particular
a bare pair in the remainder still has no tip in the blow-up. By the
clearing $T$ can take back $Y$. Apply (1) and (2) with $Z=T\cap X$,
or just $|T|\le r$ if it is empty. This pays for all repetitions.

At a least failure, $M(j)$ is the triangle-free Ramsey order for
independence number at most $j$, with $M(0)=0$. Smaller-cap
comparison on this explicit output gives
$$
       \boxed{|Y|+|K|\ \ge\ n-M(C-D)+\sum_x w_x.}                  \tag{3}
$$
Equivalently the bonus is deducted from the bill for the entire
drop $D$. With just maximum-order extremality, disjoint union of
the output with a triangle-free extremizer at cap $D$ already
requires $|Y|+|K|\ge M(D)+\sum w_x$. This latter bound also
describes an actual order gain when it fails below first-failure
order. Neither test assumes monotone Ramsey jumps.

### Paying the old obligations only once

There is a fixed $J\subseteq R$ of order at most $2p$ such that
every omission set admitting $Y$ must use at least $p$ points of
$J$. To see this, project each original conflict in $R\cup Y$
to its intersection with $R$. These are singletons and pairs.
Take all compulsory singletons into $J$ and drop the constraints
they cover. In the remaining graph of pairs take a minimum vertex
cover $B$, and let $I$ be its complement. Add $B$ and the
$I$-ends $I_0$ of a maximum matching across $B,I$ to $J$.

For each independent $A\subseteq B$, $|N_I(A)|\ge |A|$ by
minimal size of $B$, since $A$ could be replaced by its neighbours
in $I$. The same inequality holds into $I_0$.
Follow alternating paths from all unmatched points of $B$
in the full bipartite graph, taking unmatched edges toward $I$
and matching edges back. Write $B_1,I_1$
for the reached sets. All neighbours of $B_1$ lie in
$I_1\subseteq I_0$ by maximal cardinality. Apply the original
inequality to $A\cap B_1$. The remaining $A-B_1$ are matched to
distinct points of $I_0-I_1$, proving the assertion. Thus a cover
on $B\cup I_0$ omitting $A$ from $B$ must include at least
$|A|$ other points, proving the claim about $J$.

For each $x\in X$ reserve $t_x\ge1$ original blockers on $R-J$
(bare neighbours or pairs completing a triangle). Make all
reservations vertex-disjoint. Any omission set for $Y\cup Z$
must meet the old bill on $J$ and all reservations of $Z$
outside $J$. Hence (2) holds with $w_x=t_x-1$. Even reservations
inside $K$ count, because they measure insertion in the original
reference set. Only the labels receiving copies must survive.
One can choose the reservations first and then optimize the
clearing, charging the lost bonuses of removed labels.

## 3. A uniform consequence in the unsaturated case

Suppose $R$ is maximum and $A=V(G)-R$. For sufficiently small absolute constants
$\delta,\gamma>0$, at a sufficiently large least failure every
maximizing seed as above with $p\le\delta C$ and every clearing
with $|U|\ge n/2$ satisfy
$$
                       |Y|+|K|\ge n-M(r)+\gamma C.                 \tag{4}
$$
This uses the independence preprint input of
[OriginalColours, §3](OriginalColours.md). With the elementary
bound of [OmissionRecords](OmissionRecords.md) one gets
$\gamma C/\log C$ instead for $p\le\delta C/\log C$.

Indeed start with $R-J$, of deficit at most $2p$. As long as
$f$ labels have received two disjoint blockers each, the remaining
reference deficit is at most $2p+4f$. A candidate with no two
disjoint blockers there can enter after at most two omissions,
by taking a maximal disjoint list. By (2) of OriginalColours
there are at most
$$
         O\left(\frac C{\log C}(2p+4f+O(C^{3/4}))\right)
$$
such candidates. With $n=\Omega(C^2/\log C)$, small enough
$\delta,\gamma$ allow the greedy selection of $\lceil\gamma C\rceil$
distinct labels from $U-R$. No mutual independence is required.
For the elementary version the bound is
$O(C(2p+4f+O(\sqrt C)))$ and one takes
$\lceil\gamma C/\log C\rceil$ labels. Apply (3).

In particular, starting at a positive comparative payment $P$,
there is a single extension $Y$ with $D\le p-P$ such that either
$p>\delta C$, or every clearing leaving half the graph has the
extra linear charge in (4), under the stated preprint input.
The extra charge is beyond the ordinary deletion comparison.
It is not a claim that every clearing is close to affordable.

## 4. A disjoint payment with no initially dispensable vertex

For every $t\ge4$ the following graph has two disjoint maxima,
a payment of $t-1$ between them, and no vertex that can be doubled
at unchanged cap. The conditional construction gains $t-3$ vertices
and lowers the cap by one.

Use a hub $y$ adjacent to $r_1,\ldots,r_t$, with a private leaf
at each $r_i$ for $i<t$. Use two modules with two labels each.
Join labels of different modules completely. Within a module
make the following construction independently.

* For each label $x$ use $t$ private four-vertex paths
  $a_i,b'_i,b_i,a'_i$ in this order. Join $x$ to both ends of
  each of its paths. Call the two ends the ports. Path notation
  is local to a label.
* At each $i<t$ join the two ports of one path completely to
  the two ports of the other label's path at that index. Give
  these four ports two common neighbours $c_i,w_i$. Add $yc_i$,
  and put $w_i$ on a five-cycle with four fresh vertices.

There are no more edges. Every triangle consists of two joined
ports and one of their two common neighbours. There is no
four-clique. In particular all the path edges, contacts to labels,
hub edges and five-cycle edges are bare.

The hub part contributes at most $t$ using the pendant pairs and
$yr_t$. Each path has safe rank two and contributes at most one
if its label is taken. Each five-cycle contributes at most two.
Taking $c_i$ forces one of its two paths to use no ports at all,
hence at most one point. Thus the two paths together with $c_i$
contribute at most four. The last two paths together with their
labels contribute at most four as well. This gives
$$
                        C=t+2(4t+2(t-1)).
$$
For $R$ use all $r_i$, the unprimed pair on each path, and two
alternating vertices of each four-vertex path left on removing
$w_i$ from its five-cycle. For $V$ take $y$ and all the pendant
leaves, the primed pairs, and the complementary pairs on those
four-vertex paths. These are disjoint safe sets attaining $C$.

Every other vertex occurs in a maximum. Starting with $R$ take
one label, keeping only $b_i$ on its paths. Take all the $c_i$
in this module. The label and these $t-1$ points replace the
$t$ lost ports. One can now choose $w_i$ in a maximum pair
on its cycle since its two paths no longer both use ports.
Hence duplicating any single vertex raises the cap.

Take the domain of seeds to be the hub and the four labels, with
$Y_0=Y=\{y\}$. Then $p=t$, $r=C-1$ and $F=t-1$, exactly the
payment against $R$ with inserting set $V$. Each included label
adds $t$ to the omission price through its distinct unprimed ports.
With $y$ present all the $c_i$ are forbidden. Each included label
reduces the total attainable size by at least $t-1$ and consumes
one point of that total. Thus $r$ drops by at least $t$ per label,
so no admissible extension increases $F$.

Remove $y$ and its neighbours, a bill of $3t-1$. All joined port
edges retain their tips $w_i$. Before copying the remaining cap is
exactly $C-1$, witnessed by $V-y$. Each label has $t$ private
blockers on $R$ away from the old charge on the $r_i$. Give each
$t-1$ extra copies. The output still has cap $C-1$ by (1) and
(2) and has order
$$
                        n-(3t-1)+4(t-1)=n+t-3.
$$
This control lies below Ramsey order. It shows that a large disjoint
payment can fund a genuine gain even when unconditional copying
fails at every vertex. The existence of a clearing satisfying the
net order test in every first failure is still open.

[Checks](seed_payment.py) test the marginal construction, the
fixed support and the example.
