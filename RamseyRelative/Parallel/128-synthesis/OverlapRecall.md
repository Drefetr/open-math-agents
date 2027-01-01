# Protecting overlapping lost supports

The [matching restriction](MatchingRecall.md) can be removed.
For a graph of lost edges of degree at most $\Delta$, the relevant
size is how many of its endpoints can occur **in one surviving
selection**. If this is at most $r-O(\Delta^2\log(2nr))$, where
$n$ counts endpoints and $r$ counts anchors, there is no extra
charge in the packet deficit. The surviving links need no colouring
hypothesis. We use strict funding since new contacts can be marked.

On a connected family approaching Ramsey order, no matching
certifies the required drop. Direct deletion and full copying
fail at the smaller cap. Even allowing each label its own fixed
subset of contacts fails in the indicated template. Varying the
rows between copies buys a rank and increases order on that cut.

## 1. Simultaneous coverage after arbitrary row losses

Let $F$ be a graph on $n\ge1$ vertices, $D_0=\max(1,\Delta(F))$,
and $r\ge1$. Put
$$
            L=\lceil 1024 D_0^2\log(2nr)\rceil .
$$
There exist $r$ independent sets $I_i$ of $F$ with this property.
Take **any** $b\ge L$ of the sets and **any** independent $X$
of $F$. After omitting at most $r-b$ vertices of $X$, every
remaining singleton and every remaining pair lies together in
at least one of the chosen sets. The set can depend on the pair.

**Proof.** In each row sample independently at probability
$p=1/(8D_0)$, then keep just sampled vertices with no sampled
neighbour. For a list of $j$ disjoint singletons or pairs with
independent union $W$, the probability a row misses every item
is at most
$$
                     \exp(-jp^2/2).                               \tag{1}
$$
To see why overlapping neighbourhoods are allowed, expose the
sample outside $W$ first. Write $d_v=|N(v)\cap W|$ for outside
vertices, and $Z$ for the sum of $d_v$ on sampled outside vertices.
At least $j-Z$ items have no sampled external neighbour. For
these items the internal tests are independent with success
probability at least $p^2$. Even for $Z>j$ the conditional failure
probability is bounded by $\exp(-p^2(j-Z))$. Now
$$
 \log {\mathbb E}\exp(p^2 Z)
 \le p\sum_v(\exp(p^2d_v)-1)
 \le 2p^3\sum_v d_v\le4p^3D_0j\le jp^2/2.
$$
Here $p^2d_v\le1$. This proves (1).

For a failure take a maximal disjoint list of missing items in
$X$. Its union meets every missing item, so $2j>r-b$. For a
fixed $j$ there are at most $r^{2j}$ choices of the omitted
rows (encode fewer than $2j$ indices with padding, or sum
$\binom{r}{i}$ for $i<2j$), and at most $(2n^2)^j$ lists.
For $r\ge2$ the row bound follows by summing $r^i$, and for
$r=1$ the claim is vacuous. The total failure probability is
bounded by
$$
           \sum_{j\ge1}(2n^2r^2)^j\exp(-Lj/(128D_0^2))<1.
$$
The count never enumerates the independent supersets of a list.

## 2. Recovery in one graph

Open $P\sqcup R$ in a four-clique-free graph $G$ of safe rank
$C$, where $P$ is independent of size $m>0$. Write $E=G-(P\cup R)$.
Safety excludes bare edges and triangles in the indicated graph.
Let $F$ consist of any chosen edges of $E$ supported in $G$ but
bare in $E$, using their endpoints as vertices. Let $\mathcal U$
be the originally safe exterior selections containing no edge
of $F$. Taking all lost edges gives precisely intrinsic safety
in $E$. Assume
$$
    \max_{U\in\mathcal U}|U|\le C-r-t,\qquad
    H=\max_{U\in\mathcal U}|U\cap V(F)|.
$$
Use integers $r\ge1,t\ge0$. For $F$ empty set $L=0$.
Otherwise use §1. Put
$$
           s=\max(0,H-r+\min(r,L-1)).
$$
Suppose every originally safe set avoiding complete edges of $F$
and using $l\ge2$ labels from $P$
has deficit at least $q(l-1)$ with $q\ge 2(r-1)+t+s$.

**Theorem.** There is a four-clique-free output of cap at most
$C-t$ with net order loss
$$
                  K=|R|-m(r-1)-M(r)+r.                            \tag{2}
$$
Here $M(r)$ is maximum triangle-free order at independence cap
$r$. In particular $H\le\alpha(F)$ always suffices as an upper
estimate. The same conclusion with an achievable order instead
of $M(r)$ uses any triangle-free template of that order and
independence number $r$.

Take $r$ independent anchors of the template. Replace each by
one copy of every label, keeping its template neighbours. At
anchor $i$ keep the label's exterior contacts outside $V(F)$
and those inside $I_i$. There are no other new edges. Thus
$F$ stays bare. Template contacts are bare, every other triangle
projects into $G$, and there is no four-clique.

For a safe selection write $U$ for its exterior, $A_x$ for
the selected anchors of each represented label $x$, $l$ for
their label count, $u=|\bigcup A_x|$ and $c=\sum |A_x|$.
Then $U\in\mathcal U$ and at most $r-u$ nonanchors occur.
For $l\le1$ this proves the cap. Otherwise put $b=|\bigcap A_x|$.
Use §1 on these common anchors with $X=U\cap V(F)$, or omit
all of $X$ for $b<L$. Either costs at most $r-b+s$ points.
For empty $F$ nothing is omitted.

The remaining exterior can take all represented labels in $G$
and still avoids all complete edges of $F$.
A forbidden triangle with one label would lift at a common
selected anchor covering its one or two endpoints in $X$.
With no such endpoint use any selected copy of that label.
Bare contacts lift likewise, and two labels cannot share a
forbidden clique. As in [MatchingRecall](MatchingRecall.md),
$r-b\le rl-c-(r-u)$ by counting missing copies per anchor.
The selection therefore has size at most
$$
 C-q(l-1)-l+r-b+s+c+r-u
 \le C-q(l-1)+(r-1)l+s\le C-t.
$$
Counting once gives (2).

**Consequence at maximum order.** In a first failure take
$K<0$ for $t=0$ or $K<M(C)-M(C-t)$ for $t>0$. If the stated
exterior rank drop holds and $q\ge2(r-1)+t$, then
$$
       H+\min(r,L-1)>r+q-2(r-1)-t                                \tag{3}
$$
for nonempty $F$. Otherwise (2) pays. Empty $F$ is impossible
under those premises. In particular when $H\le(1-\epsilon)r$
and $D_0^2\log(2nr)=o(r)$, the opening cannot occur for large
$r$. This applies to every choice of the lost edges certifying
the rank, without any matching or disjointness of their tips.

## 3. A smaller-cap test requiring different rows

Use the [interval choice](DistributedAnchors.md) with large $N$,
$C\in[N,2N]$, $\Delta_i=M(C)-M(C-i)\le AiN/\log N$ for
$1\le i\le N/2$. Put $k=\lfloor(\log N)^{1/5}\rfloor$,
$d=3k$, $r=d-1$, $m=\lceil3AN/\log N\rceil$. All $rm$ labels
are independent. Recall $m$ of them as $P$, including $x,y$.

Use $k$ disjoint pentagons as $F$. All labels other than $x,y$
see every pentagon vertex. Both $x,y$ see the first pentagon
only among the pentagons. These edges of $F$ have no other tips.

At each first-pentagon vertex $v$ put a disjoint five-cycle
with one vertex doubled into two independent twins. Call this
six-point graph $B_v$. Join $v$ to both twins. Label $x$ sees
all six points, and no other label sees any. For each of the
seven internal edges and the two edges to $v$ provide a separate
external tip seeing just its endpoints and a private leaf.
All these leaf edges are bare. The nine tips per module ensure
that all nine edges retain support after the opening. The link
at $x$ is triangle-free since the twins are independent and
different modules are disjoint. These instructions create no
four-clique.

Finally give every label private four-vertex paths. The owner
sees the first end, every other label sees the last. Each ordinary
label owns $2r$ paths. Split $r-17$ paths as evenly as possible
between $x,y$. Let $p$ count all paths. Their full rank is $2p$.
One selected label can keep full rank. When at least two are
selected, exactly their owned paths lose one point each.

Before adding a core the rank is
$B_0=2p+5k+5(6+9)$. This is attained with no labels, taking all
pentagon and module vertices and the private leaves. Any label
costs at least three pentagon points. With $x$ present the first
pentagon and its five modules together lose at least 20 points.
Indeed without $v$, $B_v$ supplies at most three independent
points. With $v$ both twins are forbidden, leaving a four-point
path supplying at most two. This bound is attained with all
five $v$ absent. Tips and leaves contribute at most nine per
module throughout.

This proves the rank since even one ordinary label costs $3k$
and each ordinary label with company costs $2r$ path points.
For the packet price require the selection to avoid complete
edges of $F$. The other $k-1$ pentagons now lose at least
$3(k-1)$ even when only the two special labels occur.
Consequently selecting $l\ge2$ labels costs at least
$2r(l-1)+1$ nonlabel points. With both special labels use
$20+3(k-1)+(r-17)+2r(l-2)$. Otherwise at least $l-1$ ordinary
labels pay $2r$ each and the pentagons pay the rest. This proves
the rank and the packet price $q=2r-1$, with equality for $x,y$
alone. The estimate for a prescribed subset of $P$ also allows
other labels since the bound increases with $l$.

Complete to cap $C$ by a triangle-free extremizer of rank $C-B_0$,
joining one path point by a bridge to a core point outside a
fixed maximum. It is connected by [gluing](AdjacentClasses.md).
The common contacts connect the rest. Here $B_0=O(r^2m)=o(N)$,
so the order ratio tends to one by the interval bound. It is
strictly below one since the noncore order is $O(B_0)<M(B_0)$
by [Ramsey growth](RankLoss.md).

Open all labels. The remaining rank is $C-3k$ since each
pentagon now contributes two. A matching of lost edges can
charge at most $2k$ points on the original label-free maximum.
Even the matching-with-exceptions test of MatchingRecall needs
at least one exception in every pentagon, hence at least $k$
simultaneous exceptions on a suitable independent trace.
Here $H=2k$, $\Delta(F)=2$ and $s=0$ for large $k$. Applying §2
at $t=1$ gives $K=r-M(r)<0<\Delta_1$. With $r$ disjoint template
edges the gain is still $r$ at cap at most $C-1$. Direct deletion
costs $rm>\Delta_d$.

A full copy of any ordinary label restores every pentagon edge,
allowing the original label-free maximum and precluding the drop.
If only full copies of $x,y$ are used, each fibre has size at
most $5k+30$. Take it with full path rank, all leaves and the
fixed core maximum, omitting all pentagons and all $B_v$.
Further sites having no exterior contacts have independence
number at most $r$ by using the exterior optimum. Four-clique
freedom bounds their order by $r(1+M(r))$ by successive closed
neighbourhood deletion. Thus even together these recoveries
leave loss above $\Delta_1$.

**Explicit rows for this family.** There is also a deterministic
installation for every $k\ge7$ with these module sizes. At anchor
$i$ keep contacts on positions $i,i+2$ modulo five on every
pentagon, retaining everything outside them. The exterior still
loses $d$. With at most one label the proof of §2 applies.
With $l\ge2$ represented labels including an ordinary label,
the paths alone cost at least $2r(l-1)$ when at most one
special label occurs. This suffices since $c-u\le r(l-1)$.
With both special labels and at least one ordinary label
the paths alone already cost $2r(l-2)\ge r(l-1)$.

For just $x,y$ let $z$ count selected first-pentagon vertices
missed by every selected $x$ row. Among these five vertices
and their modules at most $15+z$ non-tip, non-leaf points occur.
Indeed the full module contacts remain at every $x$ copy,
and seeing a selected vertex forbids its twins. Relative to
the intrinsic exterior maximum this costs at least $17-z$.
With the paths the further loss is at least
$17-z+r-17=r-z$. If $z>0$, at least two anchors are
missing at $x$ since every position is covered at least twice.
Hence $c-u\le r-z$ in all cases.
Thus even the simpler rows pay here. The universal lemma in §1
does not use this additional path and module slack.

## 4. Why one fixed row per label fails

Keep the template of $r$ disjoint edges and the same $r$ copies
per label of $P$. Permit each label to choose any subset of
its old exterior contacts, repeated at every anchor. No other
changes are allowed. If any pentagon edge regains a tip,
the exterior can take three points there (the two ends and
their common nonneighbour on the cycle), two per other pentagon,
and all the other terms of the exterior optimum. Together with
all $r$ nonanchors this exceeds $C-1$.

So $x,y$ each contact an independent set in the first pentagon.
They miss a common vertex $v$ since two independent sets cannot
cover it. Take all $2r$ copies of $x,y$ and that vertex. In each
$B_w$ at least three points can accompany this choice. Indeed
let $J$ be the common row of $x$ there. Take all points outside
$J$, plus an independent set among the nonisolates of $B_w[J]$
whose contacts to $x$ are supported within the module. For
$|J|\le3$ the outside suffices. For $|J|=4$ there is an edge
since $\alpha(B_w)=3$. For $|J|=5$ there are at least two edges
since maximum degree is three, giving two independent nonisolates
by triangle freeness. For $|J|=6$ take three independent points.
The selected $v$ creates no triangle with a copy since it was
missed. All selected module edges retain their external tips.

Take also two per other pentagon, all leaves, the core maximum
and path selections losing only the $r-17$ points charged
to the special labels. The first pentagon and its modules lose
only 19 instead of 20. Thus the selection has size
$C-19-3(k-1)-(r-17)+2r=C$, defeating the target. This is a failure
of every fixed row in that template, even when rows differ
between labels.

The graphs have a cheaper deletion elsewhere since removing
the noncore costs less than $\Delta_{B_0}$. This does not produce
a first failure or force a funded cut in one. [Checks](overlap_recall.py)
test the local rank calculation, the simultaneous coverage
criterion and the recovery on finite inputs. The asymptotic
existence argument is on paper.
