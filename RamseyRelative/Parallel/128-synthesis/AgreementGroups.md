# Charging whole groups for repeated agreements

The prescribed comparison in [HybridCompletion](HybridCompletion.md)
charged $2^u$ on an original edge whose compatible endpoints agree
on $u$ fair bits. That can be arbitrarily pessimistic. We can cancel
the whole factor at once, or in parts over overlapping groups. In
particular, **bipartite groups of co-users cost at most one bit each
regardless of the number of repeated agreements inside them**.
At individual coordinates a smaller fractional cost suffices.

## 1. A replacement for the edge hypothesis

Keep one four-clique-free graph of safe rank $C$ and the fixed maximum
$R$, disjoint safe $T$ of deficit $d$, cleaning $Z$ and local records
of [HybridCompletion §1](HybridCompletion.md#1-the-common-bill).
Safety excludes original bare edges and triangles. Write $H_T$ for
the maximum, over $Y\subseteq T$, of the omissions needed on $R$ to
insert $Y$, less $|Y|+d$. Each user $x$ has paid points $P_x$ on
$R-Z$ adjacent to it. Further shared clearings can be made first.
The events $A_x$ exclude simultaneous disagreements. We use precisely
the following consequence of completion, for every independent set
$X$ of simultaneous passers:
$$
 |X|\le D+|\bigcup_{x\in X}P_x|,\qquad D=H_T+2d+|Z|\le5H_T+6d.       \tag{1}
$$
This uses one completion of the surviving part of $T$ into $R$.

Take $b=\Theta(C^2/\log C)$ users, the scale of a dense pool at
least failure by [Ramsey growth](RankLoss.md). Write $l=\log C$,
$t=\log l$, $\pi_x=\Pr(A_x)>0$ and
$$
         g_{xy}=\Pr(A_x\cap A_y)/(\pi_x\pi_y).
$$
On arbitrary groups of users draw nonnegative factors $F_{ix}$,
one joint draw per group $i$. Outside its group a factor is one.
Require mean one individually, independence **between** groups
and independence from the initial trial. A group may depend on
the whole graph and all prescriptions, fixed before the draws.
Write
$$
  h_{ix}=\mathbb E[F_{ix}\log F_{ix}],\qquad
  r_{ixy}=\mathbb E[F_{ix}F_{iy}]
$$
with zero contribution at zero. Use finite distributions. Suppose
$$
 \begin{aligned}
  \sum_{xy\in E(G[\mathrm{users}])} g_{xy}\prod_i r_{ixy}
       &=O(bC),                                                  \tag{2}\\
  \log(1/\pi_x)+\sum_i h_{ix}+ |P_x|(t+3\log t+3)
       &\le(1-\epsilon)l \qquad\text{for every user}              \tag{3}
 \end{aligned}
$$
for fixed $0<\epsilon<1$. Then
$$
                  H_T+d=\Omega(C/t).
$$
The preprint input of HybridCompletion strengthens this to
$\Omega(C)$. For $d=o(C/t)$ the first estimate is a payment
**into this prescribed maximum**. In (2) it suffices to bound
each summand by a constant since every neighbourhood is safe.

## 2. Why the mean logarithmic cost suffices

Start with $W_x=1_{A_x}\prod_i F_{ix}/\pi_x$. It has expectation
one, and its expected product on an edge is the summand in (2).
Independence across groups gives exactly
$$
       \mathbb E[W_x\log W_x]=\log(1/\pi_x)+\sum_i h_{ix}.
$$
Apply the paid-point steps of
[HybridCompletion §2](HybridCompletion.md#2-a-finite-sampling-bound)
**without any preliminary clipping**. For precision use $r=t^2$,
$L=Ct^2$, $s=\lceil lt\rceil$. At a paid point with current total
user weight $W$, authorize with probability
$\max(1/r,\min(1,W/L))$. At probability one leave everything
unchanged. Otherwise use the triangle-free neighbourhood lottery
there. The retained weight multiplier is at most $2rs$ and each
weight preserves conditional mean. Thus a step at $x$ adds at most
$\log(2rs)$ to its expected $w_x\log w_x$, since conditionally the
increment is at most the old weight times $\log(2rs)$.

For clarity, that lottery peels independent open neighbourhoods
of weight above $W/s$ until the remainder has weighted maximum
degree at most $W/s$. Conditional on authorization, keep the
remainder with probability $1/2$ or each peeled class with
probability $1/(2s)$, allowing an empty outcome. Rescale by inverse
joint retention probability. Only the remainder can contribute
internal edges, of expected potential at most $LW/s$ when the
lottery is used. Products on edges to nonusers preserve mean.
With $k=\max |P_x|=O(l/t)$, the sum of expected group weights
over these steps is at most $kb$. Thus at termination, writing
$Q$ for the authorized points,
$$
 \mathbb E|Q|\le C/r+kb/L=o(C/t),\quad
 \mathbb E\sum_{xy\ {\rm edge}} w_xw_y=O(bC)+Lkb/s=O(bC).
$$
Moreover $\mathbb E w_x=1$ and
$\mathbb E[w_x\log w_x]\le(1-\epsilon)l$ by (3).

Now zero the weights above $B=C^{1-\epsilon/2}$. Since
$z\log z\ge-1/e$, the expected weight lost at each user is at most
$$
        \frac{(1-\epsilon)l+1/e}{(1-\epsilon/2)l}.
$$
A fixed positive fraction survives in expectation. This final
truncation is important even for bounded factors repeated many times.
Sample independently with probabilities given by the remaining
weights divided by $B$. The order $V$ and edge count $E$ satisfy
$\mathbb E V=\Theta_\epsilon(b/B)$ and $\mathbb E E=O(bC/B^2)$.
Every independent subset has size at most $D+|Q|$ by (1).

Here are the two final comparisons. Raise $\min(C,D+|Q|)$ to at
least $\lceil\sqrt C\rceil$ and call the result $a$. On outcomes
$V\ge C^{1+\epsilon/4}$, [MixedConflicts §1](MixedConflicts.md)
for pairs gives $Ea=\Omega_\epsilon((l/t)V^2)$. Cauchy gives
$\mathbb E E\,\mathbb E a\ge\Omega_\epsilon((l/t)(b/B)^2)$,
since the smaller outcomes contribute $o(b/B)$ expected vertices.
This yields $\mathbb E a=\Omega(C/t)$ as required. Alternatively
apply the convex bound $f(v)=c\log(v+2)/(v+1)$ from
[Davies et al., Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5)
as in [LinkSplitting](LinkSplitting.md), weighting outcomes by
order. Then $D+\mathbb E|Q|\ge\mathbb E V\,f(2\mathbb E E/\mathbb E V)
=\Omega_\epsilon(C)$.

## 3. One group can settle many coordinates

Use the graph of **compatible original edges**, those with $g_{xy}>0$.
In a group choose a random independent set in this graph, with
inclusion probabilities $a_x>0$. Multiply members by $1/a_x$ and
nonmembers within the group by zero. Internal compatible edges now
have multiplier zero in (2), and the charge at $x$ is $\log(1/a_x)$.
Edges leaving the group have multiplier one. Incompatible edges
never need to be covered.

In particular, take fair partial binary words and let $u_{xy}$ count
equal shared bits. Fix any constant $u_0$. Cover all compatible edges
with $u_{xy}>u_0$ by groups, giving each group a proper $q_i$-colouring
of its **entire compatible induced graph**. Choose a uniform colour.
All uncovered terms are at most $2^{u_0}$. For word lengths $m_x$,
a sufficient budget is therefore
$$
     m_x\log 2+\sum_{i:x\in i}\log q_i+|P_x|(t+3\log t+3)
                 \le (1-\epsilon)l.                              \tag{4}
$$
Groups need not be disjoint or indexed by bits. In particular one
bipartite component of the compatible graph can be used as one group,
even with different payments and arbitrarily many different repeated
words. Merely colouring the heavy edges can be invalid since a
light internal edge might then have both ends in one colour.

A useful diagnostic follows. For a dense pool with the individual
budget before groups bounded by $(1-2\epsilon)l$, if $H_T+d=o(C/t)$,
every such cover must have more than $\epsilon l$ total logarithmic
colour cost at **all but $o(b)$ users**. Otherwise restrict to the
positive fraction with cost at most $\epsilon l$, retaining the
old events, groups and colours by restriction. The preceding theorem
then applies there. The same assertion holds with fractional
inclusion costs. In particular, a high cost confined to a small
exceptional vertex set cannot explain failure.

## 4. Paying only for the required reduction

Full exclusion is optional. Suppose a group is bipartite in the
compatible graph. Give its shores opposite signs and multiply by
$1\pm z$ according to these signs times one common random fair
sign. For $0\le z\le1$ this has internal edge factor $1-z^2$ and
individual charge
$$
       h(z)=\tfrac12((1+z)\log(1+z)+(1-z)\log(1-z)).
$$
Thus group reductions multiply on edges, with additive individual
cost. For example take one group per value of each fair word
coordinate, restricted to users prescribing that value. If these
groups are bipartite, use $z=1/\sqrt2$. Every shared agreement
factor two cancels, including on edges with unbounded agreement.
For $|P_x|=o(l/t)$ uniformly this proves payment whenever
$$
      m_x\le (1-\delta)\frac{\log C}{\log 2+h(1/\sqrt2)}
$$
for fixed $\delta>0$. This allows over $0.71\log_2 C$ bits for
sufficiently small fixed $\delta$. Coordinate groups from common
nominations lie in neighbourhoods, so they are triangle-free.
Bipartiteness is an additional hypothesis.

For general groups and desired internal factor $0<\rho<1$, fix
$0<v<\sqrt\rho$ and $q=v^2/\rho$. With probability $q$ give the
entire group multiplier $v/q$. Otherwise use the independent set
from §3, with multiplier $(1-v)/((1-q)a_x)$ on members and zero
on the rest of the group. The internal compatible edge multiplier
is exactly $\rho$ and the charge is
$$
 v\log(v/q)+(1-v)\log((1-v)/(1-q))+(1-v)\log(1/a_x).
$$
These draws can also be mixed with full exclusions on other groups.
All draws serve to choose actual users. No deletion is made in the
original graph and no new tip is assumed.

## 5. One convex test and its obstruction

There is a way to avoid prescribing groups at all. Define the slack
$$
 s_x=(1-\epsilon)l-\log(1/\pi_x)-|P_x|(t+3\log t+3)
$$
and suppose every $s_x>0$. Let $\mathcal E$ consist of compatible
original edges. If empty, (2) holds directly. Otherwise minimize
$$
  J=\min_{K\succeq0,\ K_{xx}\le 2s_x}
                  \sum_{xy\in\mathcal E}g_{xy}\exp K_{xy}.           \tag{5}
$$
This is convex on a compact set. **$J=O(bC)$ suffices for payment.**
Indeed realize $K$ as a Gram matrix of vectors $v_x$. Use one
standard Gaussian vector $Z_0$ in their space and give user $x$
the factor
$$
 \exp(\langle Z_0,v_x\rangle-\|v_x\|^2/2).
$$
Completing the square gives mean one, entropy charge $K_{xx}/2$
and pair multiplier $\exp K_{xy}$. The argument of §2 applies
unchanged since all these moments are finite and truncation is
last. In particular the test pays for positive correlations on
light edges as well.

There is an exact dual. Write $A(p)$ for the symmetric matrix
with off-diagonal entries $p_{xy}/2$ on compatible edges, zero
elsewhere, for a probability distribution $p$ on $\mathcal E$.
Then
$$
 \boxed{\displaystyle
 \log\frac{J}{bC}=
 \max_{\substack{p,\ y\ge0\\ \operatorname{diag}(y)+A(p)\succeq0}}
 \left(\sum_{xy}p_{xy}\log\frac{g_{xy}}{bC p_{xy}}
                  -2\sum_x s_x y_x\right).}                       \tag{6}
$$
Use zero for absent mass. For fixed $K$ the logarithm of its
objective divided by $bC$ is the maximum of the first sum plus
$\operatorname{tr}(A(p)K)$, by Jensen with equality at masses
proportional to $g_{xy}\exp K_{xy}$. At a minimizing $K$ those
masses give the gradient, so that same $K$ minimizes the linear
term over the feasible set by the directional derivative condition.
Thus the maximum of the linear minima gives equality. The linear
minimum is the maximum of $-2\sum s_x y_x$ under the displayed
matrix constraint by semidefinite programming duality. Indeed the
multipliers for $K_{xx}\le2s_x$ are $y_x\ge0$, and a small positive
multiple of the identity is strictly feasible.

Consequently, under $H_T+d=o(C/t)$, on **every** dense subpool
with these slacks, a single distribution and diagonal must give
a surplus tending to infinity in (6). This is stronger than
requiring a large raw edge sum. For example if the compatible
graph is bipartite, testing the matrix on its sign vector requires
$\sum y_x\ge1$. More generally a cut of $p$-mass $a$ requires
$\sum y_x\ge 2a-1$ by the same calculation. These cut tests all
use the same optimizing distribution. Equation (6) is exact for
the Gaussian construction only. Failure there does not exclude
the zero multipliers of §3.

**Remaining issue.** The theorem removes the exponential edge test
for groups fitting the displayed budgets. Neither a universal cheap
cover nor an order gain from the prescribed payment is proved.
[Exact checks](agreement_groups.py) exercise the group products,
charge identities, clipping and the light-edge caveat. The
asymptotic argument is on paper.
