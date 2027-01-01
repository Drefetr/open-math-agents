# One opening order separates the failing returns from every maximum

The growing-opening issue in [CoverSensitivity](CoverSensitivity.md)
can be handled differently when the exact maxima concentrate. Use
the two independent rows there. There is one ordering of eligible
marked points such that for **every** growing sublinear $k$ in the
chosen range, opening the first $2k$ points and installing two
opposite groups of $k$ sites each has the following consequence.

* The forced exterior response $R$ has size at least $C-k+1$ and
  satisfies $|F-R|\ge(2-o(1))k$ for **every** original maximum $F$.
* Extend $R$ to any inclusion-maximal original safe set $S$. Its
  deficit $d$ is between $1$ and $k-1$. For every maximum $F$,
  $|S-F|\ge(1-o(1))k$. In particular trimming maxima cannot produce
  the required responses.
* The same $S$ has a quantitative weight loss in §4, and the
  construction gives a finite order or mark reduction test in §3.

The assumption is the bounded-ratio regime of CoverSensitivity §3,
specified below. The key is to charge only the **new** conflicts
after fixing which points return from the missed row. These have
size at most two after projection. A single small set then controls
every near-optimal cover, with error proportional to its own slack.

## 1. A common set for all prices on pairs

In any finite system of singleton and pair constraints with
nonnegative vertex weights, let $\tau$ be the minimum cover
weight. For each $\epsilon>0$ there is a set $H$ such that
$$
 w(H)\le (2+1/\epsilon)\tau,\qquad
 w(Y-H)\le(1+\epsilon)(w(Y)-\tau)
                  \quad\text{for every cover }Y.                    \tag{1}
$$

Start with one minimum cover. Let $H$ be the union and $J$ the
intersection of the covers taken so far. Given a new cover $Y$,
$(Y\cap H)\cup J$ still covers. Indeed if a constraint is hit
by $Y$ only outside $H$, all earlier covers had to use its one
other point. Thus
$$
 w(J-Y)\ge w(Y-H)-(w(Y)-\tau).
$$
Append any $Y$ violating (1). Each unit of increase in union
weight costs more than $\epsilon/(1+\epsilon)$ units of lost
intersection weight. There are only finitely many points. Summing
proves (1), including the zero-price case. This extends the
minimum-cover union argument of [ComplementRows](ComplementRows.md)
to arbitrary weights and simultaneous additive slacks.

## 2. A finite test for one ordered pool

Freeze original bare edges and triangles of a four-clique-free
graph of safe rank $C$. Give vertices nonnegative weights, zero
off $U$, and suppose every originally safe subset of $U$ has
weight at most $f$. Fix two disjoint independent rows $A,B$
inside $U$. For each $I=A,B$ choose a safe $T_I\subseteq U-I$.
Write $e_I=w(U-(I\cup T_I))$. Take a candidate pool
$D_*\subseteq T_A\cap T_B$ of size $N$, each point of weight at
least $c>0$. Write $u$ for the largest point weight. Fix
$0<\epsilon<1$ and $2k\le N$.

For a safe set $S$ put $\sigma(S)=f-w(S)\ge0$. For a fixed
trace $X=S\cap I$ form the constraints on $T_I$ obtained from
all original conflicts inside $T_I\cup X$ by removing $X$.
Both sets are safe, so only singletons and pairs occur. Write
$\tau_X$ for the cover cost and $Y=T_I-S$ for the actual cover.
Restoring $X$ and keeping a maximum-weight compatible portion
of $T_I$ gives
$$
 \tau_X\ge w(T_I)+w(X)-f,\qquad
 w(Y)-\tau_X\le\sigma(S)+e_I .                                     \tag{2}
$$
For the second inequality the only weight of $S$ not in $X$ or
$T_I$ is at most $e_I$. In particular if $|X|\le 2k$ and
$\sigma(S)\le 2kc$, then
$\tau_X\le w(Y)\le2ku+2kc+e_I$ since $w(T_I)\le f$.

Choose a uniform random ordering of $D_*$ and let $P_k$ be its
first $2k$ points. Put
$$
 b_k=\min\left(1,\frac{(2+1/\epsilon)(2ku+2kc+\max_I e_I)}{cN}\right),
 \qquad
 E_k=2\,4^k\,b_k^{\epsilon k}(1+b_k)^C .
$$
Except with probability at most $E_k$, both rows and **all**
original safe $S$ satisfy
$$
 |S\cap(I\cup P_k)|+
   \frac{1+\epsilon}{c}(\sigma(S)+e_I)\ \ge\ (2-\epsilon)k.           \tag{3}
$$

Indeed the two preceding cutoffs discard only automatic cases.
For each remaining trace of size $j$, fix the common $H$ from
(1) before sampling. Its fraction of the pool is at most $b_k$.
The probability of at least $j+\epsilon k$ sampled points in it
is at most $4^k b_k^{j+\epsilon k}$ by choosing positions and
sampling without replacement. Sum over at most $\binom Cj$ traces
of each size, since $I$ is safe. Outside these events,
$$
 |P_k-S|\le |P_k\cap H|+w(Y-H)/c
       \le j+\epsilon k+(1+\epsilon)(\sigma(S)+e_I)/c .
$$
This is (3). There is no union bound over exterior completions.
Any list of budgets with $\sum_k E_k<1$ therefore has one
ordering satisfying (3) at every listed budget.

## 3. Simultaneous replacement and the actual excess

Remove $P_k$ and install a complete bipartite graph with $k$
sites on each side. Attach one side to $A$ and the other to
$B$. The rows are independent and disjoint, so all new edges are
bare and no original bare edge acquires a tip. This preserves
four-clique exclusion. If the cap holds and $P_k$ touches a
mark, we have strict mark descent. One may also open only
$2k-1$ points for strict order gain, losing at most one on the
right side of (3) by removing the last point from the prefix.

In the equal-order version any excess uses at most $k$ sites on
one side. Its old part $R$ is originally safe, misses $P_k$ and
the corresponding $I$, and has size at least $C-k+1$. Thus for
**every** originally safe $S$ we have
$$
 |S-R|\ \ge\ (2-\epsilon)k-(1+\epsilon)(\sigma(S)+e_I)/c.           \tag{4}
$$
In particular, if $S$ extends $R$ and has deficit $d$, then
$|S-R|\le k-1-d$, so
$$
          f-w(S)+e_I\ \ge\
          \frac{c}{1+\epsilon}\big((1-\epsilon)k+1+d\big).          \tag{5}
$$
It suffices to exclude (5) on inclusion-maximal $S$ with $d<k$
to certify the replacement. For the order-gain version subtract
one inside the parentheses. These are sufficient tests only.
The necessary loss holds on every maximal extension of the
**same** actual $R$.

## 4. Applying the test to the weighted obstruction

Use a maximum-order then minimum-marked graph, and the optimal
weights and law on exact maxima of [OmissionSchedule](OmissionSchedule.md).
Thus $t$ is the smallest possible largest marginal, every maximum
weighs at least $t$, and the positive support $U$ has size at
most $C/t$. Put $p=t/C$, $\delta=2-3t$. Assume
$\delta=O(p)$ as $C$ grows. Then $t\to2/3$, $u\le\delta$ and
$U$ has no original bare edge.

Take $A$ of largest independent weight in $U$ and $B$ of
largest independent weight in $U-A$. Recall from
[CoverSensitivity §3](CoverSensitivity.md) that both weights
are between $2t-1$ and $1-t$, that every point of $U-A$ is
marked, and that we may use $f=t+\delta$. For each row take
$T_I$ to be the trace on $U$ of a maximum missing $I$.
This gives $e_I\le\delta$. In $T_A\cap T_B$ the weight is at
least $2t-1$ by inclusion-exclusion, and its size is at most
$C$. Fix **any** $0<\lambda<1/2$ and take the points there
of weight at least $c=\lambda p$. They carry at least
$2t-1-\lambda t$ total weight, bounded away from zero. Since
$u=O(p)$, this supplies $N=\Omega(C)$ eligible marked points.

For every $K=o(C)$ the estimate in §2 gives
$b_k=O_\epsilon(k/C)$ and
$$
 E_k\le 2\exp(O_\epsilon(k))
                    (O_\epsilon(K/C))^{\epsilon k},\quad 1\le k\le K.
$$
The geometric sum tends to zero. Taking $\epsilon$ to zero
sufficiently slowly gives a single ordering with (3) at all
these levels. All equal-order replacements must have excesses.
For every $k\to\infty$ in this range and every exact maximum
$F$, (4) gives $|F-R|\ge (2-o(1))k$ since
$\sigma(F)+e_I\le2\delta=O(p)$. Hence for every maximal extension
$S$ of $R$,
$$
            |S-F|\ge |R-F|\ge (1-o(1))k .
$$
In particular $S$ cannot be maximum. Formula (5) further gives
$$
           t-w(S)\ \ge\ (\lambda-o(1))(k+d)p .                     \tag{6}
$$
One may approach $1/2$ by letting $\lambda$ increase sufficiently
slowly, keeping $N$ large enough for the displayed probability
bound. The separation assertion already holds at any fixed
$\lambda$ in the stated range.

For fixed $\epsilon,\lambda$ the same calculation permits all
$k\le\eta C$ for sufficiently small fixed $\eta>0$, with the
explicit errors in (4) and (5). Choosing a large constant $k$
depending on the bound on $\delta/p$ then forces a **nonmaximum
inclusion-maximal** safe set at bounded deficit by (4). This
last argument needs only that $(1-\epsilon)k+1$ exceed
$2(1+\epsilon)\delta/c$.

## 5. One low-weight set can answer every budget

Here is an obstruction to using the concentration conditions
alone. Take $m$ disjoint triangles on columns $A,B,D$ (one point
of each per triangle), and $m+3$ disjoint four-vertex paths.
Add an independent set $E$ in groups of sizes $m+1,m+1,m$.
Each group sees its entire respective column. Every vertex of
$E$ also sees both ends of every path. These are all edges.
All contacts outside the triangles are bare, since each exterior
neighbourhood in the original blocks is independent.

Without $E$ the cap is $C=4m+6$. With any of $E$, at most one
middle point per path remains. Using one, two or three groups
leaves at most $2m,m,0$ triangle points respectively. The total
in each case is at most $4m+5$. Hence every maximum avoids $E$
and takes two points of each triangle. The uniform measure on
triangle points is optimal for the dual with $t=2/3$. Indeed
choose uniform pairs per triangle and mix the two bipartition
sides equally per path to attain this largest marginal. Both
rows $A,B$ are maximum independent weight choices in the respective
regions of §4. One can take $T_A=B\cup D$, $T_B=A\cup D$.

Open any $2k$ points of $D$, $2\le k\le m/2$. In every output
the same $R$ consisting of all of $E$ and a fixed middle point
of each path remains safe. It is originally inclusion-maximal,
has weight zero and size $C-1$, and misses every opened point
and both rows. It can take an entire new side. Every original
maximum has at least $2m$ points outside $R$. In fact any
replacement opening only triangle points, with all rows confined
to those columns and two nonadjacent new sites, permits this
excess if the exterior is kept induced with its contacts unchanged.

This is not an extremizer. Erasing one edge of any triangle
leaves a path of two bare edges on that triple. Every resulting
safe selection was safe before, so marks strictly decrease.
Also the order is linear in $C$. The example tests the logical
gap between dispersion away from maxima and an order gain.

## 6. Why the bounded-block exception cannot just be enlarged

There is a second, independent control. In [CoverSensitivity §2](CoverSensitivity.md)
one cannot protect all sublinear openings by removing $o(N)$
exceptional points from eligibility, even with unit costs and
actual forbidden cliques. The following family fails already for
openings of order $N/\log N$.

Let $r$ grow, $n=3r-4$ and $M=\binom nr$ (a count in this
section only). Take one point for each $r$-set on $[n]$ and
$n$ independent label classes of size $M$ each, mutually
anticomplete. Join sets meeting in exactly one element. Join
each copy of label $i$ to precisely the sets containing $i$.
The set graph is triangle-free since three pairwise singleton
intersections would require at least $3r-3$ ground elements.
Every edge has a tip. For an incidence one can choose a second
set meeting the first just at the label. Every triangle consists
of two sets and a copy of their unique common element. In
particular the graph is four-clique-free.

Write $\alpha$ for the independence number of the set graph.
For large $r$ we have
$
 \alpha\le \binom{n-1}{r-2}=(1/6+o(1))M .
$
Indeed embed the family unchanged on $n+1=3(r-1)$ ground
elements. Use [Ellis, Keller and Lifshitz, Theorem 1.5 and the
complete intersection bound in Theorem 1.2](https://arxiv.org/pdf/1604.06135#page=3)
with intersection parameter two. The density tends to $1/3$
and $n+1$ meets the two-star threshold exactly.

The minimum triangle cover costs $\tau=M-\alpha$. Taking a full
label class would cost $M$ and otherwise every set edge still
needs a covered endpoint. Now $N=(n+1)M$. Given **any** $o(N)$
exceptions, choose a class $i$ containing only $o(M)$ of them
by averaging. Open all other points of this class, keeping at
least one copy. The bill to cover the remaining triangles is
at most
$
           o(M)+M-\binom{n-1}{r-1}=(2/3+o(1))M .
$
Indeed pay for all remaining copies of $i$ and all sets omitting
$i$. Two unpaid sets that are adjacent meet only in $i$.
No new bare edge arises since every label still has a copy.
The saving is at least $(1/6-o(1))M$. The opening size is
$(1-o(1))M=\Theta(N/\log N)$ by exponential growth of $M$ in $n$.

This does not refute the disjoint-family statement of
CoverSensitivity. There are only $n$ label classes. Nor is it a
candidate first failure. The incidence edges alone form a
spanning bipartite graph whose independent sets are originally
safe, removing every mark. The positive proof in §§1–4 uses
an ordering chosen for two rows, not protection of every opening.

## 7. Remaining obstruction

The theorem rules out explaining every failing response by
trimming exact maxima in the concentrated regime. It does not
show that different budgets need different low-weight witnesses.
A successful conversion still needs to exclude these witnesses
or to reach them with contacts outside the chosen support.

[Finite checks](ordered_openings.py)
