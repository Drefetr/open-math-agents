# Exact frequencies at linear size

There is no logarithmic loss for the fixed-size law of
[PrescribedMass](PrescribedMass.md). In fact every set in the
law can be taken to induce a **bipartite** graph. We can also
give a prescribed independent group large individual probabilities,
with a joint guarantee and exact frequencies on the rest.

The key change from [ReserveActivation](ReserveActivation.md) is
to allow marked contacts between the two parts. Two independent
sets cannot contain a triangle in their union. At the two ends
of any edge the lists of bare blockers are disjoint. This gives
the edge moment exactly and removes the need to peel classes.

## 1. The theorem

Let $H$ be four-clique-free of maximum degree at most $d$, for
sufficiently large $d$. All witnesses are in $H$. A safe set
contains neither a triangle nor an edge with no common neighbour.
Write $N=|H|$.

**Diffuse targets.** There are absolute constants $K,c>0$ such
that for
$$
         Kd\le D\le N,\qquad 1\le r\le cD\log d/d,                 \tag{1}
$$
every vector $p$ with $\sum p_i=r$ and $0\le p_i\le r/D$ is the
vector of inclusion probabilities of a single law on safe
$r$-sets inducing bipartite graphs.

**Large targets on one independent set.** Fix $0<\epsilon<1$.
With $K,c$ now depending on $\epsilon$, the same conclusion
holds for any independent $S$ of size at most $r$ when the upper
bound $r/D$ on $S$ is replaced by $1-\epsilon$. Moreover one
can arrange, for distinct $i,j\in S$,
$$
        \Pr(i,j\text{ both chosen})\ge
                      (1-\epsilon/4)\min(p_i,p_j).                \tag{2}
$$
Outside $S$ the bound $r/D$ still applies. A feasible target
vector with these hypotheses is all that is required.

At first-failure order take $d=C$ since every neighbourhood is
safe. For $D\ge\eta C^2/\log C$ this reaches $r=\lfloor c_\eta C
\rfloor$ with $c_\eta>0$. In particular this applies to any fixed
positive fraction of the graph by [Ramsey growth](RankLoss.md).
It also holds in induced regions with intrinsic safety. It is
not necessary to assume a first failure for (1) itself.

**External input.** We use [Davies, Dhawan, Methuku, Nguyen and
Seo, Theorem 1.7 and Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5).
With constant degree weights in their theorem, every nonnegative
objective $w$ on a four-clique-free graph of maximum degree $d$
has an independent set of weight at least
$\kappa(\log d/d)\sum w_i$. At average degree $u$ the unweighted
bound is at least $\kappa |V|\log(u+2)/(u+1)$. Decrease the
absolute constant $\kappa>0$ as necessary. The results here are
conditional on this preprint input.

## 2. An independent completion with few lost priorities

Fix $0<\theta<1/4$. Let $S$ be independent and $R$ a disjoint
reserve of size $n$. For constants $K_0,a,b>0$ depending only
on $\theta$, assume
$$
              n\ge K_0d,\qquad |S|\le a n\log d/d.                \tag{3}
$$
There is a joint law on $J\subseteq S$ and independent $I\subseteq R$
such that $J\cup I$ is safe, $|I|\ge b n\log d/d$, and
$\Pr(i\in J)\ge1-\theta$ for every $i\in S$.

For $x\in R$ put $B_x=\{i\in S:ix\text{ bare in }H\}$.
If $xy$ is an edge then $B_x\cap B_y=\varnothing$, since any
common point would supply a tip on both contacts. This fact
uses the original edge statuses even when $R$ is thinned.

Set $\xi=\theta/8$, $k=\lfloor\log d/(4\log(1/\xi))\rfloor$,
$\rho=d^{-1/4}$. Keep $X=\{x\in R:|B_x|\le k\}$.
By $\sum |B_x|\le |S|d$, choosing $a$ sufficiently small gives
$|X|\ge 3n/4$. Independently omit each seed with probability
$\xi$, putting the others in $J$. Sample $Y\subseteq X$ by
requiring all of $B_x$ omitted and a private coin of probability
$\rho\,\xi^{-|B_x|}\le1$ to succeed. Thus
$$
       \Pr(x\in Y)=\rho,\qquad
       \Pr(x,y\in Y)=\rho^2\quad(xy\in E(H[X])).                   \tag{4}
$$
No such identity is required on nonedges. Write $T=|Y|$,
$\mu=\rho |X|$. Bias the outcome by $T/\mu$, giving probability
law $\mathbb P_*$. Under this law
$$
 \mathbb P_*(i\in J)=(1-\xi)
     \left(1-\frac{|\{x\in X:i\in B_x\}|}{|X|}\right),
 \qquad
 \mathbb E_*\frac{2e(H[Y])}{T}
      =\frac{2\rho e(H[X])}{|X|}\le \rho d.                       \tag{5}
$$
The first identity follows by summing the joint probabilities
with each sampled point. The second is (4), with empty outcomes
having zero biased mass. This bypasses any concentration assumption
about repeated bare contacts.

The biased probability of $T<\xi\mu$ is at most $\xi$. That of
average degree above $\rho d/\xi$ is at most $\xi$ by Markov.
Choose $K_0$ so that $d/|X|\le\xi$. After conditioning on neither
bad event each seed has probability at least $1-4\xi\ge1-\theta$,
by subtracting the bad probabilities before normalizing. The
average-degree input gives an independent $I$ in each such $Y$
of size at least
$$
       \kappa \xi\mu\frac{\log(\rho d/\xi+2)}{\rho d/\xi+1}
                    \ge b n\log d/d
$$
for suitable $b>0$. The two parts are independent, with no bare
contact across them. Their union has the required safety in $H$.

**Why allowing marked contacts matters.** In a complete tripartite
graph with parts $S,R,\{z\}$, all seed-reserve edges have tip
$z$. No two nonempty subsets across these parts are anticomplete.
Yet every subset of $S\cup R$ is safe in the graph. Recomputing
safety after removing the unselected $z$ would wrongly reject
every mixed answer for the original problem. And if two adjacent
reserve vertices share a seed neighbour, treating both contacts
as blockers would correlate their survival, breaking (4).

## 3. Signed scores and exact frequencies

To prove (1) assume $D$ integral, rounding down if needed.
For any real scores subtract the mean of their highest $D$ values.
It suffices to exhibit a safe bipartite $r$-set of nonnegative
shifted score. Indeed the maximum original score over the target
box is $r$ times that mean, and finite convex separation then
gives every target simultaneously in the sense of one law per
vector.

Let $P$ be the total positive shifted score. All positives lie
among the top $D$ and their sum balances the negative mass
there. Each of the top $\lfloor D/2\rfloor$ has score at least
$-2P/D$. On the positive region the weighted independence input
gives an independent $S$ earning at least $\kappa P\log d/d$.
Take $S$ empty for $P=0$. If $|S|\ge r$, trim and finish.

Otherwise remove $S$ from the top half to form $R$, so
$n\ge D/3$ for large $d$. Use §2 with $\theta=1/8$, choosing
$K\ge3K_0$ and $c\le\min(a/3,b/3,\kappa/4)$.
Some outcome retains at least $(1-\theta)\kappa P\log d/d$
score on $J$. Trim its compatible $I$ to $r-|J|$. The loss is
at most $2rP/D$, which proves the score assertion. This also
covers $P=0$. No signed version of the external estimate is used.

## 4. Completing the exact targets outside the seed

Let $\lambda=1-\epsilon/2$, $\theta=\epsilon/8$ and
$P=\sum_{i\in S}p_i$. We first build a law of total probability
one with seed marginals $p_i/\lambda$, then use it only with
probability $\lambda$. We need its exterior marginals $z_x$ to
obey $\lambda z_x\le p_x$ simultaneously.

Give the exterior arbitrary nonnegative prices $u_x$ and put
$A=\sum_{x\notin S}p_x u_x$. Use a reserve of all positive-target
exterior points with
$$
                      u_x\le (1+\epsilon/4)A/(r-P).
$$
Since $r-P\ge\epsilon r$, the reserve carries at least
$\epsilon(r-P)/(4+\epsilon)$ target mass by Markov, including
when $A=0$. Its size is at least $\epsilon^2D/5$. Thus (3)
holds and the independent completion has at least $r$ points,
by increasing $K$ and decreasing $c$ as functions of $\epsilon$.

Apply §2 and write $q_i=\Pr(i\in J)\ge1-\theta$. With one
independent uniform number retain $i\in J$ when that number is
at most $p_i/(\lambda q_i)\le1$. Trim $I$ to complete to $r$.
After scaling by $\lambda$ the joint probability for $i,j$ is
at least $(1-2\theta)\min(p_i,p_j)$ by a union bound before
thinning. Also the scaled expected exterior price is at most
$$
         (\lambda r-P)(1+\epsilon/4)A/(r-P)\le A.
$$
Here $\lambda r-P\le\lambda(r-P)$. Apply finite minimax over
price distributions to the payoff $\sum_x u_x(\lambda z_x-p_x)$.
The candidate laws obey common linear seed and pair conditions,
so mixing keeps them. A single such law therefore fits every
exterior capacity.

The remaining probability $1-\lambda$ requires exactly the
exterior vector $(p_x-\lambda z_x)/(1-\lambda)$, nonnegative
of sum $r$ and maximum at most $r/((1-\lambda)D)$. Use §3 with
$D'=\lfloor(1-\lambda)D\rfloor$ on the exterior, taking constants
to satisfy (1) there as well. The exterior has at least $D'$
points by the mass bound, and restoring $S$ preserves safety.
This proves the large-target theorem.

## 5. A cut test with no slack in the exterior prices

Take any cut $U,V$ of a least failure and apply the theorem in
$H=G[U]$. Project each original crossing forbidden clique to
any one of its crossing edges to get a bipartite graph $F$.
Write $d_i$ for the projected degrees in $U$. At each $v\in V$
pick a highest-target seed $i_v$ among $S\cap N_F(v)$, skipping
empty lists. Then
$$
 |V|-M(C-r)
 +(1-\epsilon/4)\sum_{v\in V}\sum_{i\in S\cap N_F(v)-\{i_v\}}p_i
                 \le \sum_{i\in U}p_i d_i.                        \tag{6}
$$
Use $1\le r\le C$. Each sampled set must reach at least
$|V|-M(C-r)$ distinct contacts. Otherwise smaller-cap comparison
off the contacts gives an intrinsic safe $(C-r+1)$-set joining
it in $G$. Each further selected seed alongside the selected
representative at $v$ pays one duplicate. Apply (2) and sum.
The exterior charges in (6) use the **exact requested** rates,
so the diffuse part can be allocated to cheap points before
looking for a violating cut. The seed must be independent, a
restriction absent from the smaller-seed result in
[ReserveActivation](ReserveActivation.md).

This does not guarantee a violating cut. The constants in (1)
give a fixed positive fraction at Ramsey order, with no claim
of reaching $r=C$ or proving the comparison. The general result
is a paper proof conditional on the cited preprint.

[Checks](linear_frequencies.py) test the edge moments, the
necessity of retaining marked contacts, biased sampling, exact
mixtures and the duplicate charge.
