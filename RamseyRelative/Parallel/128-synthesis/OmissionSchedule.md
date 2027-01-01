# Scheduling omissions on exact maxima

This uses maximum order without an overlap gap. In every round
we can choose two actual maxima and meet simultaneous omission
requests to within **one occurrence per vertex over all rounds**.
The requests may change after each pair. In the minimum-marked
case even the second maximum can be required to miss a prescribed
marked vertex chosen after the first.

There is also a strict bound for a single probability law on maxima.
In the minimum-marked maximum-order graph at a first failure one can
make every vertex marginal at most
$$
                         \frac{2C}{3C+1}.
$$
We give the obstruction to taking all marginals at most one half.
It has no original bare edges, carries a triangle packing and has
a quantitative restriction on odd cycles in all its links.

## 1. Two responses

Let $G$ be four-clique-free of maximum order $L(C)$ at safe cap
$C\ge1$. Safety forbids bare edges and triangles. Its rank is $C$
since otherwise one could add an isolated point. A maximum has
size $C$. No Ramsey estimate is used.

For any safe $A$, attach one point just to $A$. Its neighbourhood
is triangle-free and no original bare edge gains a tip. By maximum
order there is an excess using the point, so there is a maximum
$F$ in $G$ meeting $A$ in an independent set $I$. Indeed a row
edge cannot accompany the new point. Row isolates must be missed
as well. Apply the same argument to $I$ to obtain a maximum $S$
missing $I$. Thus
$$
                            F\cap S\cap A=\varnothing.                \tag{1}
$$
This uses the row test of [CompanionForest](CompanionForest.md)
twice in the original graph. The two added points need not coexist.

If $G$ minimizes marked edges at that order, choose **any** marked
vertex $x$ after seeing $F$. In $G-x$ attach one new point to
$I-\{x\}$. All added edges are bare, so this graph of the original
order has strictly fewer marks. An excess is forced. Its old part
is an intrinsic maximum of $G-x$ avoiding $I$, and hence a maximum
of $G$ avoiding both $I$ and $x$. In fact this works after any
such single deletion for any independent avoidance set.

## 2. One sequence for changing requests

In round $i$ request $q_i(v)\in[0,1/2]$ omissions per maximum
at each vertex. Require at every prefix $r$ and each original
forbidden clique $K$ that
$$
                \sum_{i\le r}\sum_{v\in K}q_i(v)\le r.              \tag{2}
$$
The requests can depend on all earlier choices. Write $m_r(v)$ for
the number of the first $2r$ maxima omitting $v$, with repetitions
counted. We can achieve simultaneously
$$
           m_r(v)\ \ge\ 2\sum_{i\le r}q_i(v)-1                       \tag{3}
$$
for every vertex and every prefix.

Indeed take the points strictly behind their cumulative target
at the end of round $r$. They form a safe set. Otherwise a whole
forbidden clique would have fewer than $2r$ omissions in total
by (2), impossible since each maximum omits at least one point
of that clique. In the next round apply (1) to this safe set.
Every lagging vertex gets at least one omission while its target
increases by at most one. Any vertex on or ahead of schedule
falls behind by at most one. Start at zero. The marked exclusion
of §1 can be imposed at every second response, even adaptively.

For constant requests $q$ there is therefore one law on maxima
with inclusion probabilities $p_v\le1-q(v)$, by a subsequential
limit of empirical frequencies on a finite set. Examples include

* $q=1/3$ everywhere, giving inclusion at most two thirds,
* $q=1/2$ on **any induced triangle-free region** and zero
  elsewhere, even when that region contains original bare edges,
* $q=1/2$ on an independent set and $1/4$ elsewhere.

For the second choice every maximum in the sequence is still
a maximum of the full graph. For the first, at times $r$ divisible
by three the discrepancy can be improved to zero: starting from
nonpositive lag, its successive upper bounds are $2/3,1/3,0$
for these constant requests. Equivalently one can start with any
maximum and use (1) on it to obtain a triple covering every vertex
by its omissions.

## 3. A strict marginal bound

Now minimize marks at maximum order. Put
$$
 t=\min_{\mu}\max_v\Pr_{F\sim\mu}(v\in F)
   =\max_{w\ge0,\ \sum w_v=1}\ \min_{F\text{ maximum}} w(F),
$$
by finite minimax. Choose optimal $\mu,w$ and let $U$ be the
positive support of $w$. Every $v\in U$ has marginal exactly $t$
and every maximum in the law has weight $t$, by equality of
expected payoffs. The uniform requests give $t\le2/3$.
We only need consider $t>1/2$. Then $U$ contains no bare edge,
since every two of its points co-occur with positive probability.

For any safe $A$, (1) yields
$$
             2t\le w(F)+w(S)\le2-w(A).                              \tag{4}
$$
Moreover there is an independent $I\subseteq A$ with
$w(I)\ge w(A)+t-1$ by taking $I=A\cap F$ as in §1.

Fix $x\in U$. Since $t<1$, some maximum $B$ in the law misses
$x$. Apply the preceding independent intersection bound to
$A=B\cap U$ to get $w(I)\ge 2t-1$. If $x$ is marked there is
a maximum missing $I$ and $x$ by §1. If unmarked, it has no
neighbour in $U$, so $I\cup\{x\}$ itself is independent and
the single row test gives the same result. Consequently
$$
            w_x\le 1-t-w(I)\le 2-3t.                               \tag{5}
$$
A maximum of weight $t$ has only $C$ points, hence
$t\le C(2-3t)$, giving the claimed bound. This proof also applies
when there are no marks. In that case $U$ would itself be
independent and a maximum could avoid it, ruling out $t>1/2$.

### Extracting an actual improvement

Conversely start with **any** four-clique-free graph of rank $C$
with $t>2C/(3C+1)$. This strict inequality implies $t>1/2$
for $C\ge2$. At rank one the graph is a clique of order at most
two with no triangle, and the only violation is a singleton,
which can be extended by one edge.

Compute the optimal laws above and take $x$ of largest weight,
so $w_x\ge t/C>2-3t$. First test the independent row $\{x\}$.
If no maximum avoids it, installing it gains order. Otherwise
take **any** maximum $B$ missing $x$, of weight at least $t$.
Test the row $A=B\cap U$. If no maximum can accompany it, again
gain one point. Otherwise the resulting $I$ has weight at least
$2t-1$. A maximum missing $I\cup\{x\}$ would have weight below
$t$. Thus for unmarked $x$ installing the independent row
$I\cup\{x\}$ gains one point. For marked $x$, replacing it by
the row $I$ reduces marks at unchanged cap bound. The support
has no bare edge by the same co-occurrence argument, even if
$t=1$. No search over order thresholds is involved. Computing
the laws may require the entire family of maxima.

## 4. What obstructs the half bound?

If $t>1/2$, every triangle transversal $Z$ in $G[U]$ has
$$
                 w(Z)\ge 2t-1,                                      \tag{6}
$$
since $U-Z$ is safe and (4) applies. In particular every maximal
vertex-disjoint triangle packing in $G[U]$ has at least
$(2t-1)/(3(2-3t))$ members by (5). Also $|U|\le C/t$ by summing
marginals. All triangles in these statements are actual triangles
of the original graph.

At any $x\in U$, if the link within $U$ has a cycle of length
$2j+1$, then
$$
                  (2j+1)(2t-1)\le jt,\qquad
                  t\le \frac{2j+1}{3j+2}.                          \tag{7}
$$
Indeed each cycle point occurs with $x$ with probability at least
$2t-1$. A maximum containing $x$ takes at most $j$ cycle points.
The same law tests all links. More generally every nonempty
$Y\subseteq N(x)\cap U$ satisfies
$|Y|(2t-1)\le t\alpha(G[Y])$.

There is a second restriction using the original exterior tips.
For each marked $x$ and any independent $I$ the graph $G-x$
has an intrinsic maximum avoiding $I$. On $U-(I\cup\{x\})$
form the graph of pairs whose only original common neighbour is
$x$. Those pairs are bare after deletion. Its minimum weighted
vertex cover cost satisfies
$$
               \tau_w\le 1-t-w(I\cup\{x\}).                         \tag{8}
$$
Indeed the omitted points of that one maximum in the displayed
region form a cover. For $x\in U$ and the choice of $I$ used
in (5) this leaves at most $2-3t-w_x$ for the cover. Any
matching charges the sum of the lighter endpoint weights
against this same budget.

## 5. Scope

The sequence tests exact maxima. In particular if proposed
contacts require **every** maximum to hit a weighted target
above the upper bound from a feasible omission profile, the
corresponding row construction or mark reduction must succeed
somewhere in the proof. The estimates give upper marginal
bounds. They do not provide the uniform marginals $C/n$ of
[FractionalColumns](FractionalColumns.md), nor do they ensure
that a single maximum realizes all the frequency bounds.
Even a graph consisting of disjoint triangles has minimum
possible maximum marginal $2/3$ at its own safe rank, since
every maximum takes two points per triangle. That example
fails the extremal hypotheses. We do not rule out the support
in §4 in an actual failure or prove the Ramsey comparison.

[Finite checks](omission_schedule.py)
