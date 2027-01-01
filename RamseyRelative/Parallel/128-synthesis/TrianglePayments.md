# Two responses pay for every deleted triangle block

Let $G$ be a four-clique-free graph of maximum order $n=L(C)$
at safe cap $C$. Safety excludes triangles and edges in no
triangle. No mark tie-break is needed. Write $M(j)$ for the
triangle-free Ramsey order at independence at most $j$.

Fix $1\le k\le C$, put $r=C-k+1$, delete any prescribed set
$Z$ of at most $k-1$ points, and work with intrinsic safety in
$H=G-Z$. Let $t$ be the smallest achievable largest marginal
of a probability law on safe $r$-sets of $H$.
Take any integer $b\ge0$ such that deleting any further $b$
points leaves an intrinsically safe $r$-set. Use $b\le |H|-r$.
In particular one may take
$$
 b=n-L(C-k)-1-|Z|.
$$
Indeed this is nonnegative by disjoint union with $k$ edges,
and the order remaining exceeds $L(C-k)$. At the least failing
cap this becomes
$$
                 b=n-M(C-k)-1-|Z|\ge M(k)-|Z|                       \tag{1}
$$
by disjoint union and $n>M(C)$. We use $L(0)=M(0)=0$.

**Finite bound.** Always $t\le r/(r+b)$. If $t>1/2$, put
$\delta=2-3t$, $h=2t-1$, and $m=\lfloor b/3\rfloor$. Then
$$
 \boxed{\quad
  \delta\ \ge\ \frac{2mt}{3r}\max\{h,\,2(h-\delta)\}.
 \quad}                                                           \tag{2}
$$
In particular $t\le2/3$. The gain over the baseline of two thirds
now depends on the **whole deletion price**, even when $k$ itself
is small. For any fixed $\eta>0$, if $r\to\infty$ and $b\ge\eta r$,
then $t$ stays a fixed distance below $2/3$. Indeed when $t\ge3/5$
the first term gives $\delta\ge 2m/(25r)$. The elementary bound
$r/(r+b)$ alone need not improve on two thirds for $b\le r/2$.

In the range $b\to\infty$, $b=o(r)$, (2) gives
$$
                t\le\frac{2r}{3r+(4/27-o(1))b}.                    \tag{3}
$$
It suffices to check sequences with $t\to2/3$, where
$r\delta/t\ge (4/3)m(h-\delta)=(4/27-o(1))b$.
With $Z$ empty at a least failure the available price is at
least $M(k)$. Thus for growing $k$ one can use a superlinear
correction in $k$ whenever $M(k)=o(C)$, by
[Ramsey growth](RankLoss.md). The exact price might be still
larger. For small prices one may retain [HalfCover](HalfCover.md).

## 1. A triangle block forces two separate payments

Use probability weights $w$ on $V(H)$, supported on $U$. Suppose
every safe $r$-set of $H$ weighs at least $t$. All forbidden sets
in the following calculation are frozen in $H$. Write $\tau(X)$
for minimum weighted cover cost of forbidden sets contained in
$X$, including any originally bare pairs there.

For **any safe set** $Q$ of $H$ there are two safe $r$-sets $F,S$
in $H$ with $Q\cap F\cap S=\varnothing$. As in
[OmissionSchedule](OmissionSchedule.md), attach $k$ mutually
nonadjacent sites to all of $Q$ and nowhere else. This preserves
four-clique exclusion and no bare edge acquires a tip. The order
exceeds $n$ even after the preliminary deletion, so an excess
uses at least one site. Its old part contains a safe $r$-set $F$
meeting $Q$ independently, since any selected row edge forms a
triangle with the site. Start afresh at $H$ and attach $k$ sites
to $F\cap Q$. These contacts are bare, so the next excess gives
$S$ missing $F\cap Q$. Both responses refer to the same $H$.
For $Z=\varnothing$ one may use just one site in each operation,
obtaining two exact maxima.

Consequently $w(Q)\le2-2t$ by counting the three sets with
multiplicity. In particular
$$
                    \tau(U)\ge 2t-1=h.                             \tag{4}
$$
Now let $Y\subseteq U$ and take $Q$ safe in $H$ avoiding $Y$.
Each point outside $Y$ contributes at most twice. On $Y$ only
$F,S$ contribute and **each** must omit a cover of the conflicts
in $Y$. Therefore
$$
          w(Q)+2t\le w(Q)+w(F)+w(S)\le 2-2\tau(Y).                  \tag{5}
$$
The covers may differ and may have different actual triangle
witnesses. Only their costs are added. When $|Y|\le b$, intrinsic
survival after deleting $Y$ supplies such a $Q$ of size $r$,
since a safe set remains safe when restoring vertices. This proves
$$
             2\tau(Y)\le\delta\qquad (|Y|\le b).                    \tag{6}
$$
The empty block gives $t\le2/3$. For $Z$ empty, (5) also holds
with $2t$ on its left replaced by twice the minimum weight of
an exact maximum, by the single-site version.

**Constructive reading.** Given weights and a block violating
(6), either a row operation gains order or no safe $r$-set can
avoid the block. In the latter case $H-Y$ has intrinsic rank
at most $C-k$. When $|Z|+|Y|<M(k)$, adjoining a disjoint
triangle-free Ramsey extremizer of cap $k$ gives a strict order
gain. At larger affordable prices (1) the contradiction instead
uses smaller-cap comparison. This implication needs no
identification of independently chosen extremizers.

**Equality control for (5).** Give the complete tripartite graph
with equal parts $A,B,D$ of size $j$ uniform weights. Remove
$l$ points per part as $Y$, with $0<l<j$. Take $Q=(A\cup B)-Y$,
$F=A\cup D$, $S=B\cup D$. The set $Q$ remains intrinsically
safe after deletion, since the third part is nonempty. In the
single-site tests $F$ can accompany the first site (the row has
no isolates and its intersection with $F$ is independent), and
$S$ misses $F\cap Q$. Both are exact maxima. The triangle cover
cost on $Y$ is $l/(3j)$ and the three sizes sum to $6j-2l$.
Thus (5) with the exact-maximum minimum is tight. This tests the
local step only. The example does not have maximum order.

## 2. Selecting one block from the original support

Take optimal weights in the finite minimax characterization of
$t$. Every support point has marginal exactly $t$ in an optimal
law, so $N=|U|\le r/t$. If $N\le b$ an $r$-set can miss $U$,
impossible. Deleting the $b$ heaviest points gives
$t\le1-b/N\le1-bt/r$, proving the elementary bound.
If $t>1/2$, any two support points co-occur with positive
probability, so only triangles are forbidden within $U$.

Pack nonnegative masses on actual triangles in $U$ with total
incident mass at each point at most its weight. Let $\nu$ be the
maximum total mass. First $\nu\ge\tau(U)/3$, by rounding an
optimal fractional cover at threshold $1/3$ and finite linear
programming duality.

A better estimate applies when $\delta$ is small. Choose any safe
$r$-set $Q$ and its two responses $F,S$ from §1. On $U$ the mass
of points appearing at most once is at most $\delta$, since the
total weighted multiplicity is at least $3t$ and never exceeds
two. Remove those points. Every remaining point is absent from
exactly one of the three sets. Colour it by that missing set.
Every remaining triangle has all three colours, since each of
$Q,F,S$ misses a point of it. The remaining triangle cover cost
is at least $\tau(U)-\delta$.

On triangles with three distinct colours a fractional cover can
be rounded at expected cost at most $3/2$ times its weight.
Choose $u$ uniformly on $[0,1/3]$ and randomly permute
$$
                      u,\quad 1/3+u,\quad 2/3-2u
$$
among the colours. Their sum is one, and each threshold is
uniform on $[0,2/3]$. Select vertices whose cover coordinate
reaches their threshold. Each triangle is hit, and coordinate
$x$ is selected with probability at most $3x/2$. By duality the
packing on this subfamily alone has mass at least
$2(\tau(U)-\delta)/3$. Together,
$$
                 \nu\ge\tfrac13\max\{h,2(h-\delta)\}.              \tag{7}
$$

An optimal packing can use at most $N$ triangles. If more occur
with positive mass, their incidence vectors are linearly dependent.
The dependence sums to zero in coefficients since all columns
sum to three. Move along it until some positive mass vanishes,
keeping every load and total mass unchanged. Repeat.

Take the $m$ largest positive masses or all of them if fewer,
and let $Y$ be the union of their triangles. Its size is at most
$3m\le b$. Every cover of the conflicts in $Y$ pays at least
the selected mass, since loads obey the original vertex weights.
Thus $\tau(Y)\ge m\nu/N$, using $m<N$. Substitution in (6) with
$1/N\ge t/r$ proves (2). This selects a single physical deletion
even when packed triangles overlap.

## 3. What remains

In particular, at the least failure with $Z$ empty, concentration
$t\to2/3$ at a given depth forces $n-M(C-k)=o(C)$ there. If the
denominator correction is bounded at depth one, (2) forces
$n-M(C-1)=O(1)$, including the entire order surplus and the
last Ramsey jump. There is no assumption here that consecutive
Ramsey jumps increase. Nor do we show that such a small jump
cannot occur.

The theorem permits laws near one half, and the weights at
different depths can differ. The cap comparison remains open.
[Checks](triangle_payments.py) test the two actual responses,
the cover bill, packing compression and the rounding rule.
This is a paper result.
