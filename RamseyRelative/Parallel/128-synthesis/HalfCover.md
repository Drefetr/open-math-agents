# Near-maximum marginals after a common deletion

Let $G$ be four-clique-free of maximum order at safe cap $C$, with
the fewest marked edges at this order. Safe sets avoid triangles
and bare edges, and marked edges are those in triangles. Take
$1\le k=o(C)$ and put $r=C-k+1$. There is a probability law on
safe $r$-sets with every marginal at most
$$
 \boxed{\quad
 \frac{2r}{3r+\tfrac12(\sqrt{2k-1}+\sqrt{2k})^2-o(k)} .
 \quad}                                                           \tag{1}
$$
This includes bounded $k$. For $k=1$ it recovers the denominator
correction $3/2+\sqrt2$ of [CoverSensitivity](CoverSensitivity.md).
For growing $k$ the correction is $(4-o(1))k$. The law is optimized
at the requested depth. Trimming exact maxima uniformly would
only give a correction of $(3+o(1))k$ for growing $k$ using the
previous bound.

More generally delete a prescribed $Z$ of size $k-s$, where
$\epsilon k\le s\le k$ for fixed $\epsilon>0$. Use **intrinsic**
safety in $H=G-Z$. In (1) replace the correction by
$$
               K(k,s)=\tfrac12(\sqrt{2s-1}+\sqrt{k+s})^2.          \tag{2}
$$
The error is uniform for this range and all such $Z$. No estimate
on Ramsey jumps or independence in a residual graph is used.

## 1. What a rare deletion preserves

For a hypergraph of nonempty edges of size at most three, give its
vertices nonnegative weights. Write $\tau$ for minimum cover cost
and $\tau_{-Y}$ for the price after dropping the vertices of $Y$
and all constraints meeting them. For **any** random $Y$ with
$\Pr(v\in Y)\le\eta$ at every point, take $u>0$ with
$c=(1-3\eta-u)/2>0$. Then
$$
               \tau\le(1/c+\eta/u)\,\mathbb E\tau_{-Y}.            \tag{3}
$$
In particular if $\eta=o(1)$ the expected remaining price is at
least $(1/2-o(1))\tau$, by taking $u=\sqrt\eta$ for $\eta>0$.
No independence of the deletions is required. The estimate still
works after conditioning on any event of probability at least
one half, replacing $\eta$ by $2\eta$.

Choose an optimal remaining cover $Q_Y$ disjoint from $Y$ and let
$q_v=\Pr(v\in Q_Y)$. Every edge has sum of $q_v$ at least
$1-3\eta$ by the union bound. Restore a full cover by taking
$$
 Q_Y\ \cup\ \{v:q_v\ge c\}\ \cup\ (Y\cap\{v:q_v\ge u\}).
$$
Indeed any missed constraint must contain a deleted point of
frequency below $u$. Its other at most two points have combined
frequency above $2c$, impossible. At a point with $q_v\ge c$ the
first two terms together cost at most $q_v/c$ times its weight,
and the same estimate holds below $c$. The last costs at most
$\eta q_v/u$ times its weight in expectation. Summing proves (3).
This half bound needs no triangle removal lemma and applies to
growing blocks. It does not protect every block individually.

## 2. Three replacements in the original graph

Let $t$ be the smallest achievable largest marginal of a law on
intrinsic safe $r$-sets of $H$. Such sets exist since deleting
$k-s$ points from a maximum leaves at least $r$ points.
As usual the safe rank of $G$ is $C$ by maximum order.
By finite minimax there are probability weights $w$ with support
$U$ such that every such $r$-set weighs at least $t$, and each
point of $U$ has marginal $t$ under an optimal law. Thus
$|U|\le r/t$. We only need $t>1/2$, so $H[U]$ contains no edge
bare in $H$, by pairwise co-occurrence.

All three operations start with $H$ and a further deletion $Y$.
In each case an excess must use new sites, at most $k$ of them,
so its old part supplies an intrinsic safe $r$-set of $H$ missing
$Y$. The details matter here.

* Given an intrinsically safe row $Q$ of $H$ disjoint from $Y$,
  delete $|Y|\le s-1$ points and put in $k$ independent sites,
  each adjacent precisely to $Q$. There is strict order gain.
  No edge bare in $H$ acquires a tip, and the row is triangle-free.
  The old $r$-set meets $Q$ independently, since a used site
  excludes every row edge. An edge supported in $H$ may lose
  its tips in $Y$ and regain support. This causes no problem for
  safety measured in $H$.
* For an independent row $I$ the same operation permits $|Y|=s$
  if $Z\cup Y$ touches a marked edge of $G$. The order is equal,
  every new contact is bare and marks strictly decrease. The old
  $r$-set misses $I$ entirely.
* With disjoint independent rows $A,B$ delete $k+s$ additional
  points outside the rows and install $K_{k,k}$, attaching each
  side to its row. Again require a mark touched. All new edges
  are bare. The old $r$-set misses one whole row.

These are comparisons to $G$, even when $H$ itself has no
extremality. They all preserve four-clique exclusion. The first
operation cannot in general claim the equal-order mark saving.

## 3. The common cover bill

Write
$$
 h=2t-1,\quad \delta=2-3t,\quad P=kt/r.
$$
Choose $A$ of maximum independent weight in $U$, then $B$ of
maximum independent weight in $U-A$, and put $D=U-(A\cup B)$.
Both rows have weight at most $1-t$ by avoidance with no further
deletion. Both weigh at least $h$. Indeed an $r$-set avoiding
$A$ has weight at least $t$ on $U-A$, and the first operation
on this trace gives an independent intersection of weight at
least $2t-1$. Thus $\delta\ge0$. Every point outside $A$ in
$U$ sees $A$ by maximality, hence is marked in $H$ and in $G$.

If (2) fails along a sequence by a fixed multiple of $k$ in the
denominator, then $\delta/P=O(1)$, so $t\to2/3$. Throughout the
rest of the proof work in this bounded-ratio regime. All three
parts weigh $1/3+o(1)$. Put $w(A)=h+a$, $w(B)=h+b$ with
$0\le b\le a\le\delta$.

Any at most $s$ points of $B$ or of $D$ weigh at most $\delta$,
by deleting them and avoiding $A$. The same holds for points of
$A$ by avoiding $B$ if the deletion touches a mark. If all chosen
points of $A$ are unmarked in $G$, they are isolated in $H[U]$,
so add them to the independent row $B$ and use no deletion.
Consequently the top $L=\lceil\sqrt{kC}\rceil$ points of any part
weigh $O(\lceil L/s\rceil\delta)=o(1)$, by grouping. In particular
each part has at least $L$ points eventually.

Let $x,y,z$ be the $L$-th weights of $A,B,D$ respectively in
units $t/r$. They are bounded above by the preceding $s$-point
estimate and away from zero by the remaining masses and $|U|\le r/t$.
An $r$-set avoiding $A$ carries $1/3+o(1)$ in each of $B,D$,
even ignoring the top $L$ points. Count its points, then repeat
for an $r$-set avoiding $B$, to get
$$
               1/y+1/z\le2+o(1),\qquad 1/x+1/z\le2+o(1).          \tag{4}
$$

For $I=A,B$ let $\tau_I$ be minimum weighted cover cost of all
intrinsic forbidden cliques of $H$ contained in $U-I$. In
particular the witnesses are frozen in $H$. For $I=A$ a heaviest
safe $Q$ there has weight $1-w(A)-\tau_A$. In the first operation
delete $s-1$ top points of $A$ and use row $Q$. The forced
independent intersection has weight at most $w(B)$ and at least
$t+w(Q)+(s-1)xt/r-1$. For $I=B$ interchange the roles, using
the global optimality of $A$. Hence **both** prices satisfy
$$
 \tau_I\ \ge\ \delta-a-b+\frac{s-1}{k}\min(x,y)P.                   \tag{5}
$$
Also $\tau_I\le 1-w(I)-t\le\delta$ by avoidance.

## 4. Charging both openings

Take a uniform $s$-set of the top $L$ points of $B$ and use the
second operation on $A$. The forced $r$-set avoids $A$ and the
deletion. Its weight is at most $1-w(A)-w(Y)-\tau_{A,-Y}$,
by taking its complement within the surviving part of $U-A$.
By (3), since $s/L=o(1)$,
$$
             \delta-a\ge (s/k)yP+\tfrac12\tau_A-o(P).               \tag{6}
$$

Next take a uniform $(k+s)$-set of the top $L$ points of $D$ and
use the last operation. For each deletion choose one actual
response side. Some side $I$ is chosen with probability at least
one half. **Condition** on this side. Each point still has deletion
probability at most $2(k+s)/L=o(1)$. The same calculation gives
$$
             \delta-b\ge (1+s/k)zP+\tfrac12\tau_I-o(P),             \tag{7}
$$
since $w(I)\ge w(B)$. There is no assumption about which side
answers an individual opening.

Add (6) and (7), then use (5) twice. The terms $a+b$ cancel,
leaving
$$
 \frac{\delta}{P}\ \ge\
 \frac{s}{k}y+(1+s/k)z+\frac{s-1}{k}\min(x,y)-o(1).
$$
In any convergent subsequence of the bounded parameters, (4)
gives $z>1/2$ and $x,y\ge z/(2z-1)$ in the limit. Therefore
$$
 \frac{r\delta}{t}\ \ge\
            (2s-1)\frac{z}{2z-1}+(k+s)z-o(k)
          \ \ge\ K(k,s)-o(k).
$$
For the last step put $v=2z-1$ and apply arithmetic-geometric
mean to $(2s-1)/v+(k+s)v$. This contradicts the supposed
violation since $r\delta/t=2r/t-3r$. This proves (1) and (2).

## 5. Scope

The proof reoptimizes over all safe sets at the prescribed depth.
The [survivor law](SurvivorLaw.md) instead couples a deletion to
the marginal of its own responses. One can use the present law
conditionally after each deletion of size $k-s$ in that construction.
Indeed the fixed-point map still averages a fixed probability
vector for each deletion. With conditional bound $T$ from (2),
the resulting marginals satisfy $p_v\le T(1-x_v)$ at every vertex,
where $x_v$ is the probability of deleting it. On live points
$p_v=p$, hence $|V_*|\ge(k-s)/(1-p/T)$ when $k>s$. All response
and deletion events are in one graph.

This is a bound near two thirds. It does not force vanishing
marginals, rule out the separated traces, or prove the Ramsey
comparison. [Checks](half_cover.py) exercise the finite cover
inequality, conditioning, actual row comparisons and final algebra.
No Lean claim is made.
