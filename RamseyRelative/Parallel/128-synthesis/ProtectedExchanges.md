# Preserving a prescribed exchange while moving its omissions

[The interval theorem](ExchangeIntervals.md) controls how many points are absent from a
maximum. It leaves open how large the resulting selections are.
Here the starting point can itself be a good exchange. We give
a local bound on the **additional deficit** and on the **return
of previously missing points**, simultaneously for a family of
changes. All extensions are taken in the original graph.

One consequence at Ramsey order is that around every maximum,
for each sufficiently small fixed $\epsilon>0$, there are
$\exp(\Omega_\epsilon(C/\log C))$ maximal selections of deficit
at most $\epsilon C$ with the same deficit and the same number
of omissions. Their traces on the maximum are pairwise separated
by $\Omega_\epsilon(C/\log\log C)$. Under bounded fractional
chromatic number of the links this improves to
$\Omega_\epsilon(C)$. The latter separation also holds under
a direct condition on the **truncated total** single-entrant price in §4.

The argument uses [private sampling](FirstOmissions.md) on
certificates of minimum covers, including a second set of
certificates protecting an earlier exchange. It allows the
neighbourhoods of the inserted vertices to overlap.

## 1. A finite calculation

In a four-clique-free graph of safe cap $C$, use only its original
bare edges and triangles as conflicts. Let $T$ be any maximum and
$F$ any inclusion-maximal safe set. Write
$$
 R=F\cap T,\quad E=F-T,\quad J=T-F,\quad j=|J|,\quad d=C-|F|.
$$
For each $z\in J$ fix a conflict $\{z\}\cup B_z$ with $B_z\subseteq F$
using maximality. For each candidate $v$ outside $F\cup T$ take
a minimum set $D_v\subseteq F$ hitting the blockers at $v$,
the sets $P\subseteq F$ with $\{v\}\cup P$ a conflict. Define
$$
 q_v=|D_v|,\quad e_v=|D_v\cap E|,\quad
 u_v=|\{z\in J:B_z\cap D_v\ne\varnothing\}|.
$$
For every $y\in D_v$ fix a blocker $P_{vy}$ meeting $D_v$
only at $y$. Such a blocker exists by minimality. In particular
$D_v\subseteq N(v)$.

For a set $I$ of candidates call $y\in D_v$ private at $v\in I$
if $P_{vy}$ avoids the covers $D_i$ of all other $i\in I$.
This tests just the payments actually made. Suppose $I$ is
independent and at most $\theta q_v$ points fail privacy at
each $v$, with $0<\theta<1$. Put $b_v$ equal to the number
of private points in $D_v\cap R$. Then
$b_v\ge(1-\theta)q_v-e_v$.

For every $A\subseteq I$ extend
$$
       (F-\bigcup_{v\in A}D_v)\cup A
$$
to any inclusion-maximal safe $F_A$. The start is safe by
independence and the cover definitions. Write $q(A),e(A),u(A),b(A)$
for the corresponding sums. Put $j_A=|T-F_A|$, $d_A=C-|F_A|$.
Then
$$
 \boxed{\begin{aligned}
 b(A)-u(A)&\le j_A-j\le q(A)-e(A),\\
 d_A-d&\le\min\{q(A)-|A|,\ j_A-j+e(A)-|A|\},\\
 |(F_B-F_A)\cap R|&\ge b(A-B) \qquad(B\subseteq I).
 \end{aligned}}                                                     \tag{1}
$$

Indeed a private point of an active cover cannot return. The
rest of its certifying blocker survives and the entrant is
present. When inactive, that private point was never removed.
Private points are distinct over all owners. At most $u(A)$
old omissions can return since the others retain their entire
$B_z$. This proves the first and last lines. The initial size
gives the first deficit bound. Counting $E$ separately gives
$|F_A-T|\ge |E|-e(A)+|A|$, the second. In particular the
deficit bound at a measured omission count pays only for losses
among old exterior vertices. All these conclusions hold regardless
of which maximal extensions were chosen.

## 2. Selecting the common owners

Take any nonempty candidate pool $V$ and arbitrary nonnegative
weights $w_v$. There are owners satisfying the hypotheses of
§1 with
$$
                     \sum_{v\in I}w_v\ge
                     \frac{\theta}{16 C}\sum_{v\in V} w_v.            \tag{2}
$$
Sample independently at rate $p=\theta/(8C)$. Conditional on
sampling $v$, the probability of another sampled neighbour
is at most $Cp$ since every neighbourhood is safe. A certificate
uses at most two points, each in at most $C$ candidate covers.
Thus the expected number spoiled at $v$ is at most $2Cpq_v$.
Discard owners with a sampled neighbour or more than $\theta q_v$
spoiled points. By Markov the conditional survival probability
is at least $1-Cp-2Cp/\theta\ge1/2$. Removing owners preserves
privacy. Expectation proves (2).

To retain earlier witnesses use the following simultaneous totals
on **all** candidates:
$$
         \sum q_v\le C^2,\qquad
         \sum e_v\le |E|C,\qquad
         \sum u_v\le 2jC.                                           \tag{3}
$$
Each point is charged by at most $C$ covers. For the last bound
sum over the at most two points in each $B_z$, with repetitions
between different witnesses allowed. There is no disjointness
assumption on these earlier witnesses.

## 3. A local interval with a deficit bound

Let $n\ge M(C)$ where $M$ is triangle-free Ramsey order. Use
$\ell=\log C$ and $r=\ell/\log\ell$. For large $C$ there are
absolute positive constants $\xi,\lambda,K,c$ with the following
property. Suppose $d,j\le\xi C$. Use $r=\ell$ instead if every
link has fractional chromatic number bounded by a fixed constant,
allowing constants to depend on that bound. In the first version
require also
$$
                        j\le c C/\log\ell.                           \tag{4}
$$
In the second require $j\le cC$. We may choose
$m$ independent owners for any $1\le m\le c C/\ell$, all with
$$
 \lambda r\le q_v\le K\ell,\qquad
 e_v+u_v\le K j\ell/C,\qquad b_v\ge q_v/2 .
$$

Here is the input and proof. By [LinkSplitting §§2–3](LinkSplitting.md),
all but at most $n/8$ outsiders have price at least $\lambda r$
on $F$ for small enough $\xi$. Indeed the bare singletons or
disjoint triangle pairs there give this price. Its proof uses
[Davies et al., Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5).
The bounded fractional version uses the colour distributions on
the links at points of $F$. By (3), $|E|\le j$, and
$n=\Omega(C^2/\ell)$, a sufficiently large $K$ enforces both
upper bounds outside another $n/4$ candidates. At $j=0$ both
charges vanish identically. Excluding $T\cup F$ leaves at least
$n/2$ candidates. Apply (2) with unit weights and $\theta=1/4$.
Take $c$ small enough that $Kj\ell/C\le\lambda r/4$ and the
supply exceeds $m$. This proves the claims.

Consequently every activation obeys
$$
 \frac14q(A)\le j_A-j\le q(A),\qquad
 d_A\le d+(j_A-j)+(Kj\ell/C-1)|A|.                                  \tag{5}
$$
In particular the additive loss above the actual omission
increment is at most $4Kj\ell/(\lambda r C)$ times that increment.
For $j<C/(K\ell)$ there is no loss of any old exterior point
or any return of an old omission, by integrality.

For $m$ large take a binary code on the owners with distance at
least $m/4$ and $\exp(\Omega(m))$ words. Greedily deleting balls
of radius $\lfloor m/4\rfloor$ works since their size is at most
$3^{m/4}(4/3)^m$ by weighting words by $3^{-\text{weight}}$.
By (1) the corresponding traces on $R$ have symmetric difference
at least $\lambda r m/8$. The omitted counts and deficits each
take at most $C+1$ values, so passing to a common pair costs at
most $(C+1)^2$. Starting with $F=T$ and
$m=\lfloor\min(c,\epsilon/K)C/\ell\rfloor$ proves the opening
claim by (1). More generally the construction can start at a
given maximal exchange in the indicated range, even if its
exterior is dependent. Its original missing points are protected
by their frozen witnesses.

## 4. An adjustable price test for linear separation

For this part start at $F=T$. The finite calculation needs
no external input. At any cutoff $L\ge1$ write
$$
                    W_L=\sum_{v\notin T}\min(q_v,L).
$$
Assume $W_L\ge\gamma C^2$, $0<\gamma\le1$. Set
$H=2L/\gamma$. Discard all labels with $q_v>H$.
By (3) these account for at most $LC^2/H=\gamma C^2/2$
in the truncated sum. Apply (2) with actual price weights
on the remaining candidates, at $\theta=1/4$. The resulting
private owners have total price at least $\gamma C/128$,
with individual price at most $H$.

Take any $0<b\le\gamma C/128$ with $b\ge 2H$.
Stop accumulating owners at total price $b$ or above,
obtaining total price $P$ between $b$ and $b+H$.
Thus all outputs have deficit at most $b+H$. There are at
least
$$
               \left\lfloor\exp(b/(16H))\right\rfloor                \tag{6}
$$
maximal outputs with pairwise trace distance at least $3b/16$.
Indeed two independent uniform subsets have symmetric difference
of expected weight $P/2$. The probability of weight below $P/4$
is at most $\exp(-P/(8H))$ by the bounded-variable tail bound,
since $\sum q_v^2\le HP$ on the chosen owners. For completeness,
each centred fair bit times $q_v$ has exponential moment
$\cosh(uq_v/2)\le\exp(u^2q_v^2/8)$. Multiply and optimize
Markov's inequality at deviation $P/4$. A union bound over
pairs of samples of the stated count succeeds. Each differing
bit moves at least three quarters of its weight on private
points by (1). This proves (6).

For $L=\log C$ and fixed $\gamma,\epsilon>0$, take $b$ a
sufficiently small fixed fraction of $C$. This gives
$\exp(\Omega_{\gamma,\epsilon}(C/\log C))$ maximal exchanges
of deficit at most $\epsilon C$ with **linear** separation
on $T$. One may again impose a common deficit and omission
count. Larger cutoffs interpolate down to fewer outputs.
For example, failure to obtain even a growing family at any
fixed positive relative distance and fixed deficit allowance
forces $W_L=o(C^2)$ for every $L=o(C)$ along such a sequence.

This identifies where the test loses power. If $W_{\log C}$
is $o(C^2)$, then for every fixed $\delta>0$ only
$o(C^2/\log C)$ outsiders can have price at least $\delta\log C$.
Even if $\sum q_v=\Omega(C^2)$, all but $o(C^2)$ of that total
must then lie on the $o(C^2/\log C)$ outsiders above the cutoff.
High total contact incidence by itself does not justify the
exponent in (6) at logarithmic cutoff.

## 5. Scope

The estimates separate the local deficit question from the
width of an interval. They improve the exponent at the initial
end of [ExchangeIntervals](ExchangeIntervals.md) and quantify
the cost of perturbing a given exchange. They do not bound
the starting deficit at a specified middle overlap or give
a cap-preserving order gain.

[Checks](protected_exchanges.py) test the finite assertions.
