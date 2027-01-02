# Dropping one rank with cyclic tip conflicts

The path in [RemoteTips](RemoteTips.md) has to keep paying
positions separated. We can instead use sites that each
guard several labels and exclude tips for others. A failed
return then forces a matching of obstructions all missed by
the same sites. Sampling the rows to prevent this gives a
cap drop **without any cycle-breaking or pentagon deletion**.

## 1. The finite theorem

Use any four-clique-free $G$ at safe cap $C$. Safety forbids
triangles and edges without tips. Choose any hub $h$, including the one from
[TopComponents](TopComponents.md). Put
$X=N(h)$, $d=|X|$, $H=G-N[h]$, and make common payments
$Y\subseteq V(H)$, $Z\subseteq X$. Write $W=V(H)-Y$,
$P=X-Z$, $p=|P|\ge2$ and $R_i=N_G(i)\cap W$ for $i\in P$.

On $P$ form the following graphs.

* $F$ joins two labels when an exterior edge runs between
  their rows. Shared points alone do not count.
* $B$ joins adjacent labels $i,j$ when they have a common
  tip in $W$ nonisolated in both rows. Call the set of
  these difficult tips $T_{ij}$. Thus $B\subseteq F$.

Put $L=1+\Delta(F)$. Choose a proper colouring of $B$ with
$q\ge1$ colours. Assign each edge of $B$ to either endpoint
and at each label partition its assigned edges into at most
$r\ge1$ groups. Require the union of the tip sets in each
group to be independent. Single-edge groups always work by
four-clique exclusion. Empty groups may pad the list.
The assignment specifies which label can supply a **separate
veto**, with no obligation to isolate those tips when guarding
the label itself.

**Theorem.** If
$$
                  p\ge128Lqr\log p,                             \tag{1}
$$
one can install $p-1$ mutually nonadjacent sites on $G[W]$
at cap at most $C-1$. The resulting order is
$|G|-2-|Y|-|Z|$. No assumption is made on the number of
cycles, the sizes of the tip sets or the joint chromatic
number of the full links.

For instance $q,r\le1+\Delta(B)$ always suffice. On graphs
$B$ of bounded degree the price in (1) is $O(L\log p)$.
If there are no adjacent difficult tips at any one label
then $r=1$ even for unbounded degree. Here and below logs are natural.

## 2. One row and the simultaneous return test

One site first chooses an independent subset of $F$.
At each chosen label $i$ it either takes the full row $R_i$
or takes just the tips of one of its groups. It sees the
union of the chosen sets in $W$. This union is safe in $G$.
Indeed each full row is a subset of a neighbourhood, each
tip group is independent, and no edges cross between the
chosen sets. All chosen veto tips and all full-row isolates
are isolates in the union.

Consequently the output is four-clique-free. Even when sites
restore support lost in taking $G[W]$, an exterior part $T$
of an output safe selection is safe in $G$. A selected site
excludes all its row isolates and every whole row edge.

For a nonempty set $J$ of selected sites let $U$ be the labels
taken in full mode by at least one of them. Each can return
individually to $T$. A triangle through two such labels and
one point of $T$ must use a difficult tip since any other
tip was excluded by one of the full rows. It cannot occur
if any site of $J$ took the veto group for that pair.

Define $D_J$ on $U$ by keeping the edges of $B[U]$ whose
assigned group was never taken in veto mode by $J$.
All of any independent set of $D_J$ can return to $T$ in
$G$, since $X$ itself is originally safe. It suffices that
$$
                    \alpha(D_J)\ge |J|+1                         \tag{2}
$$
for all nonempty site sets simultaneously. For the empty
selection return $h$ instead. This proves the cap claim
whenever (2) holds. No separate exterior maxima are combined.

## 3. Sampling proof

At a site draw the independent set $S$ of $F$ with probability
proportional to $\lambda^{|S|}$, $\lambda=1/L$. Independently
at each member choose full mode with probability $1/2$ and
each of the $r$ veto modes with probability $1/(2r)$. Use
independent samples for all $p-1$ sites.

**Avoidance estimate.** At $m$ distinct labels specify one
mode each. The chance that the site misses all specifications
is at most $\exp(-m/(8Lr))$, or $\exp(-m/(8L))$ if they are
all full modes.

Indeed condition successively on having missed earlier
specifications. This multiplies the activity of each previously
tested label by one minus its specified mode probability.
All activities are at most $\lambda$, and the current label
still has activity $\lambda$. Its conditional inclusion
probability is at least
$$
             \frac{\lambda}{\lambda+(1+\lambda)^{\Delta(F)}}
                      \ge\frac1{4L}.
$$
To see this compare with the total weight outside its closed
neighbourhood. Sets containing it contribute exactly $\lambda$
times that weight. Sets omitting it contribute at most
$(1+\lambda)^{\Delta(F)}$ times that weight. Multiplying
the conditional miss bounds proves the estimate.

Write $j=|J|$. There are two ranges.

* For $1\le j\le p/(2q)$, failure requires $|U|\le qj$
  by colouring. Pad $U$ to $qj$ labels. All remaining full
  modes were missed by all $j$ sites. Including choices of
  sites and of the padded set, the probability at this size
  is at most
  $$
      p^{(1+q)j}\exp(-pj/(16L))\le p^{-6j}.
  $$

* For $p/(2q)<j\le p-1$, put a loop at each label outside
  $U$ and take the edges of $D_J$ on $U$. If (2) fails
  then every vertex cover has size at least $p-j$.
  The endpoints of a maximal matching cover all the loops
  and edges, so there is a matching of size
  $l=\lceil(p-j)/2\rceil$. Each loop specifies a missed
  full mode, each edge its missed veto mode. Their labels
  are distinct by the matching property. There are at most
  $p^{2l}$ possible lists of these loops and edges, and
  $\binom{p-1}j\le p^{2l}$ choices of $J$. Thus the
  probability at this size is at most
  $$
        p^{4l}\exp(-jl/(8Lr))\le p^{-4l}.
  $$

Both last inequalities use (1). Each $l$ occurs at most
twice, and the sums of the two geometric bounds total less
than one for $p\ge2$. One fixed choice of all rows works.

## 4. Consequences at Ramsey order

In one maximum-order least failure put
$n=L(C)=M(C)+e$, where $M$ denotes triangle-free Ramsey
order and $L(C)$ here denotes maximum safe order. Write
$b=M(C)-M(C-1)+e-2$. Smaller-cap comparison gives
$d\ge b+1$ by deleting the closed hub neighbourhood.
For every payment $|Y|+|Z|<b$, (1) must fail or the output
would have more than $M(C-1)$ vertices.

This also forces many **distinct pairs**. Let $m$ count
edges of the initial $F$ and fix initial parameters $q,r$
for $B$. Discard a positive number $z=\lceil b/2\rceil$
of labels of greatest $F$-degree if $b\ge2$. Then $z<b$,
$p\ge d/2$, and the remaining maximum degree is at most
$2m/z$. Restricting the colouring and groups is legal.
Hence
$$
        d/2 <128(1+4m/b)qr\log d .                              \tag{3}
$$
For $b=1$ use all labels and $\Delta(F)\le2m$ instead.
Also $b\le2m$ by discarding all endpoints of $F$ and
using a path of full pair rows on the rest, as in
[HubForests](HubForests.md). If fewer than two labels
remain, $2m\ge d-1\ge b$ already. Consequently
$$
                 m=\Omega\left(\frac{bd}{qr\log d}\right).
$$
Using the **remaining** degree to bound both $q$ and $r$
gives the unconditional
$$
                 m=\Omega\left(b(d/\log d)^{1/3}\right).
$$
The same proof applies after a common exterior payment
$|Y|<b$, replacing $b$ by $b-|Y|$ and recomputing all
graphs. These estimates remove the exceptional cycle and
pentagon term in [RemoteTips §4](RemoteTips.md). They
need not dominate its estimate when that term is small.

## 5. A schedule on overlapping pentagons

Here is a separation from the sufficient ordering test of
[RemoteTips §3](RemoteTips.md). Take $t$ disjoint modules
sharing only the hub. Each contributes a pentagon of labels
$i$ modulo five adjacent to $h$. Give label edge $i,i+1$
a common exterior tip $v_i$. In the row of $i$ put a rim
pentagon on $v_{i-1},v_i$ and three private vertices, with
the displayed two consecutive. Add a private exterior
support vertex for each rim edge adjacent just to its ends.
Give each label one private leaf. Use only these edges.

The underlying exterior before supports is a pentagon with
a parallel four-edge path on each edge in each module.
It is triangle-free. Adding the supports creates no four-clique.
In a label's neighbourhood its two label neighbours see $h$
and one rim point each, with no edge from $h$ to the rim.
This neighbourhood is triangle-free too. In fact it contains
the induced pentagon through $h$, the two label neighbours
and the two consecutive tips. All exterior edge supports
persist inside $W=V(G)-N[h]$. The cap is exactly one plus
the intrinsic safe rank of $G[W]$. One may add $h$ to an
exterior maximum. Conversely replace each selected label
by its absent private leaf and discard $h$ if present.

Per module $F=K_5$ and $B=C_5$, with just $v_i$ difficult
on edge $i,i+1$. In any ordering at least three positions
per untouched module have later difficult neighbours since
the other positions are independent in its pentagon.
After $k$ payments on labels and exterior vertices,
the spacing test therefore requires
$3(t-k)\le\lceil 5t/2\rceil$, hence $k\ge(t-1)/6$.
This concerns that specific sufficient test only.

Assign edge $i,i+1$ to $i$. Now $L=5,q=3,r=1$. Even
before the large-size bound (1) applies there is a direct
schedule for every positive multiple $t$ of 2000.

* Use four groups of ten site types indexed within each
  group by residues modulo ten. Give each type $t/8$ sites
  and remove just one site overall.
* Number the ten modes per module (five full rows and
  five singleton vetoes) by the same residues. Each group
  uses a cyclic shift to send types to modes. Use shifts 0 and 5 for the
  first group and all triples of other shifts
  equally often across modules. Each site takes the union
  of its modes over modules.

For nonempty $J$ let $x_g$ be the absent fraction of types
in group $g$, $x$ their mean. Thus $|J|\le5t(1-x)$.
Number full modes 0 through 4 and vetoes 5 through 9.
Within either half the average missed fraction over modes
and modules is $\prod_g x_g\le x^4$. Indeed the first
shift and uniform choice within that half give a uniform
first type. The other three types are independently uniform.

At least $5t(1-x^4)$ labels are full and at most $5tx^4$
edges lack vetoes. Dropping one endpoint per such edge,
or averaging the five independent pairs in each pentagon
restricted to the full labels, gives
$$
       \alpha(D_J)\ge\max\{5t(1-2x^4),\,2t(1-x^4)\}.
$$
For $0<x\le3/4$ the first bound beats $5t(1-x)$ since
$2x^3<1$. For $3/4\le x<1$ the second does so since
$2(1+x+x^2+x^3)>5$. At zero all labels return and
$|J|\le5t-1$. Thus (2) holds without paying for any module.
These examples have linear order in their cap by the
private leaves. They test recovery, not extremality.

## Checks and limitation

[The script](mixed_hub_rows.py) checks conditional sampling
with exact weights, returns against actual safe selections
on small graphs, the physical modules, and the shift count.
No Ramsey orders are searched. The proof is on paper.
Dense exterior paths may prevent (1) even after affordable
payments. Nothing here proves a suitable hub always exists.
