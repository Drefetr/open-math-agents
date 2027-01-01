# Two-sided prices without an agreement bound

For a prescribed comparison, the raw edge sum of
[HybridCompletion](HybridCompletion.md) can be arbitrarily
inflated by repeated equal requests. [AgreementGroups](AgreementGroups.md)
gave ways to cancel the inflation given a cheap cover or matrix.
Here we get an incidence test which needs neither. Use the actual
triangle-free links **during** orientation. A side with few expensive
users can be given low probability, leaving the opposite side almost
unchanged. At a high current load, just pay the common point.

## 1. Price and consequences

Work in one four-clique-free graph of safe rank $C$. Safety excludes
original bare edges and triangles. Fix a maximum $R$, a disjoint
safe $T$ of deficit $d=C-|T|$, and write $H_T$ for the maximum over
$Y\subseteq T$ of the omissions needed from $R$ to insert $Y$, minus
$|Y|+d$. Use the cleaning $Z$ and actual covers, paid lists $P_x$
and records of [HybridCompletion §1](HybridCompletion.md#1-the-common-bill).

On a pool of $b=\Theta(C^2/\log C)$ such users take binary queries
$f$ with disjoint sides $B_{f0},B_{f1}$ per query. Each side induces
a triangle-free graph. Each query has one point of $R-Z$ whose
payment clears its disputes. Precisely, for an independent set $X$,
if $Q$ contains the supports of all queries meeting $X$ on both
sides, we require
$$
 |X|\le D+|Q|+|\bigcup_{x\in X}P_x|,\qquad
 D=H_T+2d+|Z|\le5H_T+6d.                                         \tag{1}
$$
The sampling proof only needs (1) and that the users paying any one
point induce a triangle-free graph.

**Application.** For common nominations $rt$ with $r\in R-Z$ and
$t\in T$, take users ordinarily omitting $r$ on one side and those
ordinarily omitting $t$ on the other. Take the union of the actual
record edges and use the common choices at their sources. A user
cannot omit both ordinarily. Both sides lie in original neighbourhoods.
Pay $r$ when both sides occur, moving all ordinary occurrences of $r$
to payments and dropping their outgoing records. The remaining records
avoid all ordinary omissions, so [SharedCompletion §1](SharedCompletion.md)
gives (1) with a single completion. There are at most $3C$ such edges,
each side of size at most $C$. Adaptive records also work whenever
split into queries meeting the stated conditions. For example, for
each directed record edge take just users recording that edge against
ordinary omitters of its target, still paying the $R$ end.

Put $l=\log C$, $t=\log l$ (below $t$ is a number), and let
$P=\sum_x |P_x|$, $m_f=|B_{f0}|+|B_{f1}|$. Assume
$P+\sum m_f=O(bl)$, automatic for common nominations by the degree
bound. Drop one-sided queries. On each side designate any subset
as easy and provide a distribution on independent subsets of it
with individual inclusion probabilities $a_x>0$. Give each easy
occurrence cost $\min(t,\log(1/a_x))$, treating it as hard if
the minimum is $t$. All other occurrences are hard and cost $t$.
Let $u_f,v_f$ be the **sums** of costs on the two sides. Set
$$
        \psi(u,v)=u+v-\sqrt{u^2+v^2}.
$$
Let $\mathcal F_0$ consist of queries both of whose sides are
independent, taking all their costs zero. For sufficiently large
$C$ the following budget suffices:
$$
 \boxed{\displaystyle
 P(t+7\log t)+\sum_{f\in\mathcal F_0}m_f\log2+
 \sum_{f\notin\mathcal F_0}
       [\psi(u_f,v_f)+12m_f\log t]\le (1-\epsilon)bl.}            \tag{2}
$$
For fixed $0<\epsilon<1$ it gives $H_T+d=\Omega(C/t)$ using the
internal [MixedConflicts](MixedConflicts.md) estimate, and
$\Omega(C)$ with the preprint input in AgreementGroups. In particular
$d=o(C/t)$ forces payment into the specified $R$. At least failure
the pool size is the scale of any fixed positive fraction by
[Ramsey growth](RankLoss.md). No choice of another comparison is
needed.

* With all occurrences hard, $\psi(u,v)\le(1-1/\sqrt2)(u+v)$.
  Thus for $P=o(bl/t)$ any average number of incidences below
  $(2+\sqrt2-\delta)l/t$ suffices, for fixed $\delta>0$.
  No bound on the number of shared agreements along an edge enters.
* If each query has **one** independent side, the leading term
  vanishes. Even one side of chromatic number at most $t^A$
  for fixed $A$ gives only $O_A(m_f\log t)$, by choosing a
  uniform colour and using $\psi(u,v)\le\min(u,v)$. Thus a small
  constant times $l/\log t$ average incidences suffices with the
  same paid-list hypothesis. In particular all users with bare
  contacts to the queried point on one side form an independent
  subset, since adjacency would give a tip.
* If $H_T+d=o(C/t)$, $P=o(bl/t)$ and
  $\sum m_f=O(bl/t)$, every choice of easy sets must leave
  $\sum_f\min(u_f,v_f)\ge(1-o(1))bl$. With all occurrences hard
  this forces $(1-o(1))bl/t$ total minority membership. Taking
  all bare occurrences as easy instead requires this much minority
  membership **among marked contacts**. These conclusions apply
  afresh to any dense subpool satisfying the size conditions.

## 2. Orient or pay

Start user weights at one. Track the sum of products on unordered
original user edges, initially at most $bC/2$ since neighbourhoods
are safe. Also track $\sum w_x\log w_x$ with zero at zero. Every
step preserves the conditional mean of each weight. Fix
$$
 L=Ct^2,\quad s=\lceil lt^4\rceil,\quad \eta=1/t.
$$
For $f\in\mathcal F_0$ choose one side fairly, double its weights
and zero the opposite side. No internal edge survives, and expected
entropy increase is current query mass times $\log 2$.

For any other query, if current total weight on both sides together
exceeds $L$, pay the one support and do nothing else. Otherwise let
$U,V$ be the **current weighted** sums of the occurrence costs.
Choose orientation probabilities $p,1-p$ by clipping
$U^2/(U^2+V^2)$ to $[\eta,1-\eta]$ (use $1/2$ at zero denominator).
Discard the unchosen side. For each side, writing $p_i$ for its
probability, set $z_i=\sqrt{p_i(1-\eta)}$. Conditional on choosing it:

* With probability $1-\eta$ keep the whole side, multiplying by
  $z_i/[p_i(1-\eta)]$.
* Otherwise use a correction lottery. With conditional probability
  $1/2$ sample the easy independent set. With probability $1/4$
  take a hard remainder, and with probability $1/(4s)$ each take
  one of at most $s$ hard independent classes. Unused probability
  takes nobody. Within this lottery, let $a$ be the inclusion
  probability of a user. Multiply each retained weight by
  $(1-z_i)/(p_i\eta a)$, zeroing all others on this side.

The hard classes are obtained before the draw. For initial hard mass
$W$ peel open neighbourhoods of remaining weight greater than $W/s$
until none exists. They are independent by triangle-freeness, and
the remaining edge potential is at most $W^2/(2s)$. The parameters
give mean multiplier $z_i+(1-z_i)=1$ for every user on a side.
Nonparticipants are unchanged.

**Edge bound.** The whole-side branch contributes exactly the old
potential of each internal edge in conditional expectation, since
$z_i^2=p_i(1-\eta)$. Opposite-side edges disappear. Only the hard
remainder can increase the bill, by at most
$$
 \frac{4(1-z_i)^2}{p_i\eta}\frac{W^2}{2s}
       \le 2t^2 LW/s=O(CW/l).
$$
Summing over all steps gives expected potential $O(bC)$, since
expected total mass processed is at most $\sum m_f$. Payments at
high load cost in expectation at most $\sum m_f/L=O(C/t^2)$,
counting even repetitions.

**Entropy bound.** For an occurrence of cost $c$ on this side the
conditional mean of multiplier times log multiplier is
$$
 z_i\log(1/z_i)+(1-z_i)\log\frac{1-z_i}{p_i\eta a}
       \le (1-z_i)c+9\log t .
$$
Indeed $\log(1/a)\le c+4\log t+\log 8$ for the hard choices and
at most $c+\log 2$ for the easy choices. Multiply by old user
weight to obtain the expected entropy increase. Before clipping,
the scalar product of $(U,V)$ with the square roots of the two
probabilities is $\sqrt{U^2+V^2}$. After clipping, neither probability
is less than $1-\eta$ times its original value, so
$$
 (1-z_0)U+(1-z_1)V\le\psi(U,V)+\eta(U+V).
$$
The extra term is at most the current query mass. As $\psi$ is
concave, $\mathbb E\psi(U,V)\le\psi(u_f,v_f)$ by mean preservation.
Paid steps cost zero entropy and the bound is nonnegative there too.
This proves the query part of (2). In particular one need not
assume that the two sides still have their original proportions.

## 3. From the mean budget to one completion

Process the $P_x$ by the paid-point lottery in
[AgreementGroups §2](AgreementGroups.md#2-why-the-mean-logarithmic-cost-suffices)
with $r=t^2$, the present $L,s$. To recall, authorize a point with
probability $q=\max(1/r,\min(1,W/L))$ at current user mass $W$.
At one leave weights unchanged. Otherwise on authorization take
the remainder with probability $1/2$ or one peeled neighbourhood
with probability $1/(2s)$ each as above, with all users treated as
hard. Zero unselected users of the point and rescale survivors by
inverse joint probability. The multiplier is at most $2rs$.
Edge increase is at most $LW/s$ in expectation at this step,
and expected authorizations total at most $C/r+P/L$.
The expected entropy charge is at most $P\log(2rs)$.

Let $Q_*$ contain all authorized points and all high-load payments.
Any independent subset of positive-weight users has size at most
$D+|Q_*|$ by (1). No later operation revives an unchosen user.
In particular a high-load payment need not be incorporated in a
new orientation or made a second time by an individual user.
We have $\mathbb E|Q_*|=O(C/t^2)$, expected edge potential
$O(bC)$, and expected total entropy at most $(1-\epsilon)bl$.
Only this **total** bound is needed. Zero weights above
$B=C^{1-\epsilon/2}$. Since $w\log w\ge-1/e$, the expected lost
mass is at most $b((1-\epsilon)l+1/e)/\log B$. Sample independently
with probabilities equal to remaining weights divided by $B$.

As in AgreementGroups, the expected order is $\Theta_\epsilon(b/B)$
and expected edge count $O(bC/B^2)$. For order $V\ge C^{1+\epsilon/4}$
apply [MixedConflicts §1](MixedConflicts.md) to all sampled edges
with independence cap
$a=\max(\lceil\sqrt C\rceil,\min(C,D+|Q_*|))$.
Edge count times $a$ is $\Omega_\epsilon((l/t)V^2)$. Cauchy
and the negligible expected order contribution of smaller outcomes
give $\mathbb E a=\Omega(C/t)$. Alternatively the convex
average-degree independence bound from
[Davies et al., Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5)
weighted by order gives $D+\mathbb E|Q_*|=\Omega_\epsilon(C)$,
since the ratio of expected edges to expected order is $O(C/B)$.
This proves §1.

## 4. A simultaneous core on both sides

Here is a consequence in actual induced graphs. Assume
$H_T+d=o(C/t)$, $P=o(bl/t)$ and $\sum m_f\le Kbl/t$ for fixed
$K\ge1$. Put $k=\lfloor l^{1/(8K)}\rfloor$.
Keep both sides of every query active and repeat the following
operations in any order until none applies.

1. Drop one occurrence with fewer than $k$ current neighbours
   **on its own side** of the query.
2. Retire a query if either remaining side is $k$-colourable.
3. Remove a user from the pool if it has fewer than $l/(2t)$
   active occurrences, dropping those occurrences as well.

Then **$\Omega_K(b)$ users survive**. Every survivor belongs to at
least $l/(2t)$ remaining queries. In each of those queries both
remaining sides simultaneously have minimum degree at least $k$
and chromatic number greater than $k$. All edges here are original
user edges. For common nominations the two sides lie in the two
corresponding links. In particular a surviving occurrence cannot
be a bare contact to its side's endpoint.

**Proof.** Suppose the surviving pool is smaller than $b/4$.
Return to the original query lists restricted to the removed users,
of size $b'>3b/4$. For each retired query use its chosen
$k$-colourable side at retirement together with all prior drops
by rule 1 on that side. This union is $k$-colourable by inserting
the drops in reverse order. For an unretired query choose either
side and use just its rule 1 drops. Restrict these easy sets to
the removed users. All other occurrences on the chosen side among
removed users were dropped by rule 3 while active. Hence using
uniform colours and $\psi\le\min$ gives
$$
       \sum_f\psi(u_f,v_f)
         \le (\log k)\sum m_f + t b' l/(2t)
         \le bl/8+b'l/2.
$$
The other costs in (2) are $o(bl)$, so (2) holds with fixed slack.
This contradicts small payment. The proof uses the original
records throughout, even when an earlier user was removed from
one query long before being removed from the pool.

The core conclusion is conditional on the stated incidence and
initial payment budgets. In particular we do not know that every
prescribed pair admits such records, or that a surviving core is
impossible. The payment is comparative. Even a successful test
still needs an order construction. [Finite checks](two_sided_prices.py)
verify the lottery, the optimization and reverse accounting.
