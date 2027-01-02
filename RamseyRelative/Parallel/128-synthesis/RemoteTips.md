# Excluding triangle tips away from both ends

A tip that neither endpoint can exclude locally can be excluded
at a different site on the path between them. This gives a direct
cap drop with no vertex payment for the tip. It works for
arbitrarily many simultaneous triangles. In particular, a matching
of difficult link edges can cost nothing even if every local
ownership assignment on the full link fails.

At first-failure order the construction forces a joint
obstruction involving exterior three-step paths, cycles of difficult link edges
and induced pentagons in neighbouring links. Any disjointness of pentagon records is off the hub.

## 1. Paying for a missing return

Use one four-clique-free graph $G$ with safe cap $C$.
A safe set avoids triangles and edges without a common neighbour.
Choose **any** hub $h$, including the one from
[TopComponents](TopComponents.md). Put $X=N(h)$, $d=|X|$,
$H=G-N[h]$. Pay $Y\subseteq V(H)$, keep $W=V(H)-Y$, and
use labels $P=X-Z$ for any $Z\subseteq X$. Keep $G[W]$.

Take a tree on $P$ and install one site per edge, with no
edges between sites. Each site sees a row in $W$ originally
safe in $G$. Thus every new triangle uses an edge already
supported in $G$, the output is four-clique-free, and the
exterior part $T$ of an output safe selection is originally
safe. A selected site excludes all its row isolates and
every whole edge in its row. Require these exclusions to
permit adding each of its endpoints **individually** to $T$.
As in [HubForests](HubForests.md), it suffices to test the
original bare singletons and opposite triangle pairs at each
endpoint. No two-label blocker is assigned yet.

For any nonempty set $J$ of selected edges let $U$ be their
endpoints and $r$ the number of components of $(U,J)$.
The only conflicts in returning all of $U$ are edges $ij$
of $G[U]$ with a common neighbour in $T$. Indeed $X$ is
originally safe. Write $B_T$ for this graph on $U$.
The largest number returnable from $U$ is exactly
$$
                      |J|+r-\tau(B_T),
$$
where $\tau$ denotes vertex cover number. In particular
$\tau(B_T)\le r-1$ suffices for the cap drop. With no
selected sites, return $h$ instead.

## 2. A remote site on an ordered path

Take a path on the labels in order $1,\ldots,p$, writing
$e_i$ for the site between positions $i,i+1$. Suppose every
possible conflict $ij$ with $i<j$ and tip $v$ is either
excluded already when both ends are represented, or satisfies

* $j\ge i+3$ and $v$ is an isolate in the row of $e_{i+1}$,
* the set of earlier endpoints $i$ used by this second rule
  has no consecutive positions.

Then the output has cap at most $C-1$. Indeed if a conflict
is active, $e_{i+1}$ is missing. The selected component
containing $i$ therefore ends at $i$ or $i+1$, with $j$
in a later component. Within each component only the last
two labels can be charged, and at most one of them is an
earlier endpoint under this rule. Dropping that one label
covers all outgoing conflicts of the component. The last
component pays nothing. Section 1 now applies.

The spacing matters. With positions $1,\ldots,6$ and only
$e_1,e_5$ selected, conflicts $1,5$ and $2,6$ can exclude
$e_2,e_3$ respectively. These are two missing edges in
**one** gap. Covering the conflicts costs two but the
component allowance is one. This is a failure of the
endpoint count, without any claim of an actual excess.

## 3. A test directly on the original contacts

Put $R_i=N_G(i)\cap W$. On $P$ form two graphs.

* $F$ joins $i,j$ if some edge runs between $R_i,R_j$.
  This is a three-step path through $W$.
* $B$ joins $i,j$ if $ij$ is a link edge with some common
  contact $v$ nonisolated in both rows. Call each such $v$
  difficult for this pair. In particular $B\subseteq F$.

These are the graphs of [HubForests §3](HubForests.md), with
$F$ the complement of its easy-pair graph. Use an order with
no $F$ edge at distance one or two. For position $i$ let
$D_i$ consist of the difficult tips on edges from $i$ to
**later** labels. Require each $D_i$ independent and the
positions with nonempty $D_i$ nonconsecutive.

Start each site with the union of its two endpoint rows.
Append $D_i$ to the row of $e_{i+1}$ whenever nonempty.
A tip in $D_i$ has a neighbour in $R_i$. It cannot belong
to $R_{i+1}$ or $R_{i+2}$, or have a neighbour in either,
by the distance conditions on $F$. Thus the added points
are isolates. Each starting union is originally safe, with
every isolate of either original row still isolated, since
there are no cross edges. It guards its endpoints individually.
A nondifficult tip is excluded when both ends are represented
because it is isolated at one of them. All other tips obey
Section 2. This gives a physical reduction with **all**
$p-1$ sites, including when the link edges in $B$ have
arbitrarily many tips.

If $D_i$ is not independent, two adjacent tips $v,w$ belong
to different pairs $ij,il$. Common neighbours of one edge
are independent by four-clique exclusion. In the link at $i$
we have the pentagon
$$
                         h,j,v,w,l,h.
$$
It is induced since that link is triangle-free. This is why
a graph recording only common contacts would miss a relevant
constraint. We call the five points $i,j,v,w,l$ its record,
omitting the fixed hub and retaining the difficulty requirement
on both tips.

## 4. Ordering with a common deletion

At the least failure use the notation of HubForests,
$n=L(C)=M(C)+e$, and put $b=M(C)-M(C-1)+e-2$.
Any successful path as above must have
$$
                           |Y|+|Z|\ge b.                         \tag{1}
$$
Indeed the order is $n-2-|Y|-|Z|$ at cap $C-1$.
If no labels remain the inequality holds anyway since
$d\ge b+1$ by deleting the closed hub neighbourhood.

Here is a sufficient scheduling lemma. Suppose $B$ is a
forest of components of size at most $s$, $s\ge1$. Suppose
there is no pentagon record above, and put $D=\Delta(F)$,
zero on the empty graph. After discarding at most
$$
                         2D+1+2sD+2D                            \tag{2}
$$
further labels there is a successful path. With $F$ empty
use all labels immediately.

Call an unprocessed label neutral if it has no remaining
$B$-neighbour. Neutrality persists. Removing the neighbour
of a leaf in any nontrivial component creates at least
one new neutral label. First discard such neighbours until
at least $2D+1$ neutral labels exist or no edges remain.
This costs at most $2D+1$.

While more than $2D$ nontrivial components remain, nominate
one leaf parent per such component. Append a nominee avoiding
the $F$-neighbours of the last two positions, then append
a neutral label avoiding the analogous forbidden set for
its own position. At most $2D$ candidates are excluded at
either step. The supply of neutral labels does not decrease
over a full step. Neutral labels have no forward obligations.
When the loop ends discard the remaining nontrivial components
at cost at most $2sD$. Append neutral labels greedily under
the same distance rule, losing at most $2D$ at the end.
The resulting order satisfies Section 3 since deleting
labels cannot create forward obligations, and no adjacent
tips of the stated kind exist.

For arbitrary forest components first discard at most
$\lfloor d/(s+1)\rfloor$ labels. Root each tree, repeatedly
remove a deepest vertex with current subtree larger than
$s$, and set its child subtrees aside as finished components.
At least $s+1$ vertices leave the process per deletion.
Thus whenever the initial $Y,Z$ eliminate the records and
break all cycles of $B$,
$$
 b\le |Y|+|Z|+\lfloor d/(s+1)\rfloor+(2s+4)D+1.                \tag{3}
$$
The degree here is measured **after** $Y,Z$. This also
permits pruning high-degree labels first.

### Repeated splitting

One can avoid the one-time loss $2sD$ on large components.
Suppose $D\ge1$. Use the initial neutral supply rule only
once. While the nontrivial remaining forest has order $r\ge4D$,
split it by the preceding subtree rule with
$s=\lfloor r/(4D)\rfloor$, discarding fewer than $4D$
vertices. Keep all neutral labels in reserve. Run the nominee
loop until at most $2D$ nontrivial components remain. Their
total order is at most $2Ds\le r/2$. The next round continues
the **same path**, avoiding its last two positions as before.
At termination discard fewer than $4D$ nonneutral vertices
and append neutrals as before. There are at most
$\log_2(1+d/D)$ rounds (the stronger bound
$1+\log_2(d/(4D))$ applies when any round occurs). Thus
$$
 b\le |Y|+|Z|+8D+1+4D\log_2(1+d/D).                          \tag{4}
$$

### A scale consequence

Form $F,B$ initially with no payment, and let $m=|E(F)|$.
Let $w$ be the minimum number of nonhub points hitting all
pentagon records and all cycles of $B$ (a cycle uses its
labels). Deleting the exterior points and discarding the
labels of such a transversal can only destroy records and
edges of $B$. For any integer $D\ge1$ discard also the
remaining labels of degree above $D$ in $F$. Thus
$$
 b\le w+\frac{2m}{D+1}+8D+1+4D\log_2(1+d/D).                 \tag{5}
$$
Here $D$ can be used as an upper bound throughout the
algorithm. Also $b\le 2m$ by dropping all nonisolated
labels of $F$, since all remaining labels then work.

In particular, either $w\ge b/4$ or
$$
               m=\Omega\left(\frac{b^2}{\log(2+d/b)}\right).
$$
Indeed set $L=\log_2(2+d/b)\ge1$. If $b<256L$ use
$b\le 2m$. Otherwise take $D=\lfloor b/(256L)\rfloor$.
Then $d/D\le512L d/b$, so $\log_2(1+d/D)\le 11L$
using $\log_2 L\le L$. The last three terms of (5) cost
at most $b/4$. If $B$ is a forest, a maximal disjoint
packing of pentagon records has at least $w/5$ members.
In general the cycles need not have bounded length, so
(5) makes no such packing claim for them.

## 5. All endpoints obstructed in pairs

Take $m\ge3$ modules with labels $a_i,b_i$ joined to each
other in each module, and two spare labels $s,t$. These are
all the neighbours of $h$. Give every label a private leaf
in the exterior. In module $i$ make two pentagons sharing
just one vertex $v_i$. Join $a_i$ to the entire first
pentagon and $b_i$ to the entire second. For every rim
edge add its own tip adjacent only to its endpoints. There
are no further edges. This graph is four-clique-free.
Indeed each label link consists of its rim, the path from
the common rim point via the other label to $h$ (when
present), and isolated points. The exterior is four-clique-free
and the hub link is a matching with isolates.

No row guarding one of $a_i,b_i$ individually can also
exclude the singleton $v_i$. It would have to make $v_i$
isolated. Its two rim neighbours would be absent from the
row. Across a rim edge with one end absent, the other end
must be a row isolate to exclude the pair. Propagating
around the odd rim is impossible. Every rim pair really
is originally safe and stays supported by its private tip
on the undeleted exterior. Consequently fixed endpoint
ownership in HubForests leaves at least one label per
module outside all pair sites, or pays a deletion in the
module to change that argument.

Here $F=B$ is just the matching. Use the order consisting
of pairs of positions
$$
 (a_1,s),\ (a_2,t),\ (a_3,b_1),\ldots,(a_m,b_{m-2}),
 \quad\text{then } b_{m-1},b_m.
$$
Every matched pair is at distance at least three.
The only forward tip sets are $\{v_i\}$ at the $a_i$.
The remote construction therefore drops the cap by one
with order loss two, independently of $m$.

This is a genuine cap drop. The exterior safe rank is
$C-1$ since a largest exterior selection takes $h$ as
well, and conversely any selected label costs its private
leaf when projecting to the exterior. No exterior edge
relies solely on a label for support. All exterior safe
sets survive without selecting sites, so the output rank
is exactly $C-1$. The family is below first-failure order
for large $m$ since the order is linear in its cap.

The [checks](remote_tips.py) verify the spacing rule,
scheduling and actual supports on the control. The argument
does not show that the original graph must admit a cheap
payment in (3), or that dense exterior paths or cyclic
obstructions force another reduction.
