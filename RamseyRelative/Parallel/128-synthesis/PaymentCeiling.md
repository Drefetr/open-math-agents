# Saturation and the order ceiling for marginal copies

[SeedPayment](SeedPayment.md) converts a large payment into a smaller
cap, provided the clearing is cheap enough. Two facts put a limit on
this conversion.

* Even unlimited reuse of the reference points across different
  selections cannot fund more than a Ramsey order at the **unspent**
  payment. This uses smaller-cap comparison a second time.
* At a least failure one can force almost total payment from a small
  part of **any** maximum. For a comparison spread across the graph,
  maximizing the score then necessarily leaves an output of order
  $o(n)$ at cap $C-o(C)$. This applies even if we optimize over all
  seeds without prescribing the small part first.

The second conclusion excludes a strategy in the hypothetical
counterexample itself. It needs no example below Ramsey order.
It concerns the marginal certificate, not all possible recoveries.

## 1. A second comparison on the funded fibres

Use a four-clique-free graph $G$ of order $n>M(C)$ at the least
failing cap $C$. Here $M(i)$ is the maximum triangle-free order at
independence number at most $i$, and $M(0)=0$. Original safety
excludes bare edges and triangles in $G$. On safe sets in any
domain $A$ use a real payment $0\le p(Y)\le B$. As before let
$r(Y)$ be the largest size of an extension disjoint from $Y$ whose
union with $Y$ is safe. Maximize
$$
       F(Y)=p(Y)+r(Y)-C
$$
over safe supersets of a fixed seed in $A$, possibly starting empty.
Fix a nonempty optimizer $Y$. Write $D=C-r(Y)$ and $b=B-p(Y)$.
Then $D\ge |Y|$ and
$$
                         D+b=B-F(Y).                              \tag{1}
$$
Clear $Y$ and a set $K$ disjoint from it meeting every original
conflict touching $Y$. Put $k=|Y|+|K|$ and $U=V(G)-(Y\cup K)$.

Use positive integer bonuses $w_x$ on $X\subseteq U\cap A$.
The marginal certificate requires for each nonempty $Z\subseteq X$
safe with $Y$
$$
          |Z|+w(Z)\le p(Y\cup Z)-p(Y)+\sigma.                     \tag{2}
$$
Take $\sigma=0$, or $\sigma=1$ for integral payments with an
inclusion-maximal optimizer. More generally $\sigma$ can be any
nonnegative lower bound on $F(Y)-F(Y\cup Z)$ on these tests.
It even suffices to test just $Z$ intrinsically safe in $G[U]$.
Indeed for any intrinsically safe $T$ there take $Z=T\cap X$.
Clearing ensures original safety with $Y$, and
$r(Y\cup Z)\ge |T|-|Z|$. Thus $|T|+w(Z)\le C-D$, including
the empty case. Replacing labels by $1+w_x$ independent twins with
complete adjacency across old edges gives cap at most $C-D$.
Projection preserves safety because a bare edge cannot acquire a
tip in a blow-up and a triangle lifts across any three fibres.

**Order ceiling.** Put $h=\lfloor b+\sigma\rfloor$. If $h<C$ then
$$
          |X|+\sum_x w_x\le M(h),\qquad
          n_{\rm out}\le n-k-|X|+M(h).                            \tag{3}
$$
In fact restrict the output to the **entire fibres** over $X$.
Every intrinsically safe set there projects to a safe set of $G[X]$,
hence of $G[U]$. Any edge that became bare on restriction merely
removes options. Apply (2) and $p(Y\cup Z)\le B$ to bound its
order by $h$. This induced output is four-clique-free, so apply
comparison at $h$. No disjoint reservations between tests are
needed.

In particular beating $M(C-D)$ requires
$$
                 k+|X| < n-M(C-D)+M(h) .                          \tag{4}
$$
At maximum order, gaining by appending a disjoint Ramsey extremizer
instead requires $k+|X|<M(D)+M(h)$. With $B=C$, $\sigma\le1$
and $F(Y)=C-o(C)$, both $M(D)$ and $M(h)$ are $o(n)$ by
[Ramsey growth](RankLoss.md). A positive-density clearing therefore
already defeats the appended construction. If $k=n-o(n)$ then
even the direct output has order $o(n)$ whereas
$M(C-D)=\Omega(n)$. This last deduction needs no estimate on
individual Ramsey jumps.

## 2. Many small insertions with a common forbidden exterior

Write $g=\log C/\log\log C$. Given **any** maximum $S$, all but
$O(n/g)$ outsiders have $d=\lfloor c g\rfloor$ vertex-disjoint
blockers on $S$ by [ExteriorPacking, §2](ExteriorPacking.md).
A blocker is a bare neighbour or the two other points of a triangle.
The lists need only be disjoint for the same outsider. The input
uses the internal counting bound there, without the stronger
independence preprint.

There is a partition of $S$ into
$q=\Theta(\sqrt{g/\log g})$ parts $Y_i$, each of order at most
$2C/q$, and a common $W\subseteq V(G)-S$ of order $n-O(n/g)$
such that **each** $x\in W$ has at least $\lfloor\log g\rfloor$
disjoint blockers entirely in **each** $Y_i$.

Indeed independently assign each point a uniform part, taking
$q=\lfloor\sqrt{d/(64\log g)}\rfloor$ for large $C$. In a fixed
part the disjoint blockers of an outsider succeed independently
with probability at least $1/q^2$ each. Their expected count is
at least $64\log g$. The lower-tail Chernoff bound gives failure
probability at most $g^{-8}$ per part. The expected number of
additional exceptions over all parts is at most $nqg^{-8}$.
By Markov we lose at most $n/g$ more with probability tending to
one. The size bounds hold simultaneously with probability tending
to one by the binomial upper tail. This proves the assertion.

Any one part still blocks all of $W$ after arbitrary removal of
fewer than $\lfloor\log g\rfloor$ points from it. Every clearing
for a safe superset of such a trimmed part must delete all of $W$,
since the only point of each displayed conflict outside the
insertion is the outsider itself.

**Single comparison.** Take an intrinsic maximum $R$ in $G[W]$.
It is originally safe, disjoint from $S$, and $|R|=C-O(C/\sqrt g)$.
Indeed if the deficit $a$ is positive then
$M(a)\le M(C)-M(C-a)< n-|W|$ by disjoint union and comparison.
Use $n=\Theta(C^2/\log C)$ and the Ramsey lower bound at $a$.
The order estimate on $n$ also follows by deleting a closed
neighbourhood of size at most $C+1$ and comparing at $C-1$.

For the original omission price on this same $R$, every such part
$Y$ has $p(Y)=|R|$ and $r(Y)=C-|Y|$. Its disjoint payment against
$S$ after both deficits is
$$
                  2|R|-C-|Y|= C-O(C/q).
$$
This resolves existence of a near-total comparative payment when
the comparison set can be chosen afterwards. Yet $Y$ uniquely
maximizes $F$ above itself, since no extension increases $p$ and
each new point decreases the upper bound on $r$ by one. No
positive bonus passes (2) with $\sigma\le1$. The reference is
near-maximum and need not be a prescribed exact maximum.

## 3. Even a free choice of the optimizer can fail

Take any finite nonempty safe references $R_i$ with nonnegative
weights $\lambda_i$ such that $\sum_i\lambda_i|R_i|=C$. Allow
overlap. Use the whole graph as domain and put
$$
 p_i(Y)=|R_i|-\max\{|J|:J\subseteq R_i-Y,\ J\cup Y\text{ safe}\},
 \qquad p(Y)=\sum_i\lambda_i p_i(Y).
$$
Overlap with $Y$ is charged once in each reference, so this agrees
with the original omission price on disjoint insertions. Write
$m_x=\sum_{i:x\in R_i}\lambda_i$. Suppose for some fixed $L$
$$
                         \max_x m_x\le LC/n.                      \tag{5}
$$
For instance partition the graph into any safe sets and use weight
$C/n$ on each. Singleton references give the normalized count of
points unavailable for extension, including the insertion.

A small part from §2 gives $p(Y)\ge\sum_{x\in W}m_x=C-O(LC/g)$.
Consequently every global optimizer has $D+b=O_L(C/q)$ by (1).
For **any** insertion, $R_i-(Y\cup K)$ can accompany it by
clearing, so $p_i(Y)\le |R_i\cap(Y\cup K)|$. This gives only a
positive-density bill under (5) alone. If also
$\min_x m_x\ge c_0 C/n$ for fixed $c_0>0$, then
$$
             c_0 C |U|/n\le\sum_{x\in U}m_x\le C-p(Y)=b .
$$
Thus for two-sided bounds **every optimizer** leaves
$|U|=O_{L,c_0}(n/q)$, and by (3) adds at most
$O_{L,c_0}(n/q^2)$ vertices for $\sigma\le1$. The output misses
$M(C-D)$ by $\Omega(n)$. The same obstruction applies to any
score within $O(C/q)$ of optimal whenever the marginal certificate
is valid, for example a maximizer on extensions of such a seed.

For a general reference distribution the exact surviving mass
inequality $\sum_{x\in U}m_x\le b$ still holds. A successful
near-total score at the direct comparison must leave a region of
order $\Omega(n)$ carrying only $o(C)$ reference mass. This is
a concentration requirement on a possible successful choice.
It does not exclude concentrated references, payments bounded
away from saturation, or copies paid by additional actual rank
loss beyond (2). The general comparison remains open.

[Checks](payment_ceiling.py) test the finite inequalities, intrinsic
restrictions, overlapping references and common blocking parts.
