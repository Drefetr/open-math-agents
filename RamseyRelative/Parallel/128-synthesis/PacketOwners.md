# Linear simultaneous omissions in every positive-density region

The dense regions in [WeightedOwners](WeightedOwners.md) can be
handled. We first thin the **vertices** while retaining the ratio of
order to degree. We then assign blockers, charging common neighbours
*in this sample*. If the assignment stalls, the disputed points can
be deleted together in small packets. Each packet has its own
triangle-free set of users.

## 1. Theorem and inputs

Let $G$ be four-clique-free of safe rank $C$, with
$n\ge M(C)$ where $M(C)$ is maximum triangle-free order at
independence number at most $C$. Safety excludes triangles and
edges lying in no triangle, always in the original graph. Write
$$
                 l=\log C,\quad t=\log l,\quad u=l^{1/8}.
$$
Fix $\epsilon>0$ and an integer $h\ge1$. For sufficiently large $C$,
take **any** $h$ safe sets $T_i$ of size at least $(1-\xi)C$,
where $\xi>0$ is sufficiently small depending only on $\epsilon,h$.
In **any** region of at least $\epsilon n$ vertices there is an
independent set $J$ outside the bases, with
$$
                 |J|=\Theta_{\epsilon,h}(Ct/l).
$$
On each base every $x\in J$ has $\Omega(l/t)$ blockers, disjoint
within and across owners on that base. A blocker is a singleton
bare neighbour or a pair forming a triangle with $x$. Consequently
for every $U\subseteq J$ and every $i$,
$$
 p_i(U)=\min\{|A|:A\subseteq T_i,\ (T_i-A)\cup U\text{ safe}\}
                  \ \ge\ \Omega(l/t)|U|.                         \tag{1}
$$
In particular $p_i(J)-|J|=\Omega(C)$ simultaneously. The bases
can overlap. Constants are uniform in their choice. No minimality
of marks or first failure assumption is needed. Small common
exclusions on the bases are allowed within the deficit tolerance.

We use the [Ramsey lower bound](https://arxiv.org/abs/1302.6279)
and the independence bound of
[Davies et al., Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5)
as in [LinkSplitting](LinkSplitting.md). For a four-clique-free
graph of average degree $d$ the latter gives independence at least
its order times $f(d)=c\log(d+2)/(d+1)$ for an absolute $c>0$,
by convexity. This is a preprint input. Every neighbourhood is
safe, so $\Delta(G)\le C$ and these bounds give $n=\Theta(C^2/l)$.

## 2. An induced sample with few triangles

Begin on the given region minus the bases, of order $n_0=\Omega(n)$.
We produce an induced graph $F$ with
$$
   D=K C^{3/4},\qquad N=|F|=\Theta(DC/l),\qquad
   \Delta(F)\le D,\qquad \#\text{triangles}(F)=O(ND^2/u),         \tag{2}
$$
where $K$ is a fixed sufficiently large constant. Only the maximum
degree, four-clique exclusion and the order scale are used here.

Give each active vertex weight one. Use active edge potential
$E=\sum_{xy\in E_{\rm active}}w_xw_y$ with unordered edges.
Retire vertices of weight exceeding $C^{1/8}$, retaining their
weights in a separate account. Also retire any vertex of weighted
degree exceeding $8C$ (sum of active neighbour weights), charging
its weight separately. Give the weight test priority. Ignore zero
weights. Otherwise, if some active open neighbourhood $A$ of
weight $W$ has internal potential greater than $CW/u$, update it.

The graph on $A$ is triangle-free. While possible remove the
current neighbours of a vertex of remaining weighted degree above
$C/(2u)$ as an independent class. There are at most
$s=\lceil16u\rceil$ such classes since $W\le8C$. Remaining
potential is at most $CW/(4u)$. Keep the remainder with
probability $1/2$ or one individual class with probability $1/(2s)$
each, with unused probability keeping nothing. Zero the other
weights of $A$ and multiply kept weights by the reciprocal probability.
Leave the exterior unchanged.

Every weight preserves its conditional mean. Edges to the exterior
preserve expected potential. The expected new internal potential
is twice the remainder potential, at most $CW/(2u)$. Thus the
expected drop exceeds $CW/(2u)$. The process is finite with a
deterministic step bound since each updated positive weight either
vanishes or at least doubles until retirement.

Initially $E\le n_0 C/2$. Summing conditional drops gives
$\mathbb E\sum W\le n_0u$ over updates and expected mass retired
for degree at most $n_0/16$. Track $\sum w\log w$ including both
retirement accounts, with zero contribution at zero. Its conditional
increase is at most $W\log(2s)$ per update. All nonzero weights
are at least one. Expected mass retired for weight is therefore
at most $8n_0u\log(2s)/l=o(n_0)$. Total expected mass including
retirements remains $n_0$. Fix an outcome with active mass
$M\ge n_0/2$. At termination,
$$
 E\le4CM,\qquad 3\sum_{xyz\ {\rm triangle}}w_xw_yw_z
     =\sum_v w_v E(N(v))\le 8MC^2/u.
$$

Thin independently at probabilities $p w_x$, $p=C^{-1/4}$.
The order is at least $pM/2$ with probability tending to one.
Expected edges and triangles are at most $4p^2 CM$ and
$8p^3 MC^2/(3u)$ respectively. By Markov both bounds hold
within factor eight in one such outcome. Remove vertices of
degree above $D=KpC$, losing at most $64pM/K$ points.
For $K\ge512$ there remain at least $pM/4$. Retain exactly
$\lfloor p n_0/8\rfloor$ vertices. Choose a uniform subset of that order. Expected triangle
count shrinks by at least the ratio of new to old order. Fix
an outcome at most this expectation. This proves (2).

## 3. A packet bound for the sample

Here and below put $k=\lfloor l/(1000t)\rfloor$. Fix $\eta>0$.
There is $\zeta>0$ such that the following is impossible for large
$C$. A safe base $S$ of deficit at most $\zeta C$ outside $F$
has at least $\eta N$ candidates in $F$ each able to enter after
its requested deletions. Each requests at most $3k$ indexed
subsets of $S$ (packets). Assume

* each packet has at most $l^2$ points and the sum of all packet
  sizes is at most $Cl^2$,
* users of any one packet induce a triangle-free graph in $F$.

No disjointness of packets is required. To see this, give the $m$
candidates weight one and process packets in any fixed order.
Take $s=\lceil l^{12}\rceil$. At a packet of current user weight
$Z$ authorize its deletion with probability
$$
             q=\max\{l^{-3},\min(1,Z/(D\sqrt{s}))\}.
$$
If $q=1$, leave weights alone. Otherwise peel independent classes
of user neighbours above weight $Z/s$ as in §2, at most $s$
classes. On authorization use the same remainder and class lottery
as in §2, dividing by **joint** retention probability. Without
authorization zero all users. A zero mass step needs no lottery.

The expected cost of the union deleted is bounded by
$$
 Cl^2/l^3 + \frac{l^2}{D\sqrt{s}}\sum\mathbb E Z
       \le C/l+3kml^2/(D\sqrt{s})=o(C).
$$
Here $\sum\mathbb E Z\le3km$ by mean preservation. Each update
increases expected edge potential by at most $Z^2/(sq)$
conditionally, since the remainder has potential at most
$Z^2/(2s)$ and exterior edges preserve mean. For $q<1$ this is
at most $DZ/\sqrt{s}$, and for $q=1$ the increase is zero.
Final expected potential is at most $mD$ for large $C$.
Every weight is bounded by $(2sl^3)^{3k}\le C^{1/8}$.

Sample independently given weights with probabilities
$\theta w_x$, $\theta=C^{-1/4}$. Expected order is $\theta m$
and expected edges at most $\theta^2 mD$. By Jensen weighted by
sample order the expected independence number is at least
$$
              \theta m f(2\theta D)=\Omega_\eta(C).
$$
Here $\theta D=K C^{1/2}$ and $m\ge\eta N$. Any independent
subset can enter simultaneously with the undeleted base. Every
individual request was paid, and no forbidden clique uses two
independent entrants. Its size is bounded by the initial deficit
plus the deletion cost, impossible for small enough $\zeta$.

## 4. Assigning lists while controlling four-cycles

Work on each $T_i$ separately. Set $\eta=1/(8h)$ and take
$\zeta$ from §3, then $\xi\le\zeta/2$. Process $F$ in any order.
Each point $z$ of the base has a set $A_z$ of earlier owners
listing it. Stop using a point at load
$R=\lceil 4kN/(\zeta C)\rceil=O(D/t)$. Also bar $z$ for the
current owner $x$ when
$$
               \sum_{y\in A_z}d_F(x,y)>D^2/u,                    \tag{3}
$$
where $d_F$ counts common neighbours. Greedily take disjoint
blockers at $x$ avoiding all barred and saturated points until
$k$ have been found or the attempt stalls. Keep only full lists
and charge all their points. The final saturated set $B$ has
size at most $2kN/R\le\zeta C/2$.

Suppose at least $2\eta N$ attempts fail. On $S=T_i-B$ a failed
owner can enter by removing its fewer than $2k$ attempted points
still present, together with its barred points still present.
Indeed a missed blocker would have been available at the stall.
We now group the latter deletions. Use the **final** $A_z$ and at
each $v\in F$ form the packet
$$
           P_v=\{z\in S: |N_F(v)\cap A_z|>D/(2u)\}.
$$
It has at most $4ku$ points since each neighbour lists at most
$2k$. A point barred by (3) for $x$ is in $P_v$ at more than
$D/(2u)$ neighbours $v$ of $x$. Indeed the final sum
$\sum_{v\in N_F(x)}|N_F(v)\cap A_z|$ is above $D^2/u$,
and small terms contribute at most half that threshold. There
are at most $2ku$ points barred by (3) at $x$, by summing over
$z$ and using $\sum_y d_F(x,y)\le D^2$ (including the diagonal).

Sample packet centres independently with probability $u^2/D$.
For a fixed failure the probability of missing any required barred
point is at most $2ku e^{-u/2}=o(1)$. The probability of having
more than $2u^2$ sampled neighbours is $o(1)$ by the binomial
tail bound. With positive probability at most $4Nu^2/D$ centres
were sampled and at least $\eta N$ failures pass both tests,
by Markov. Have these failures request the packets of their
sampled neighbours and singleton packets for the attempted points.
The total packet volume, counting each index once, is at most
$$
                  C+16Nku^3/D\le Cl^2.
$$
Each packet has size at most $l^2$. Each owner requests at most
$2k+2u^2\le3k$. Users of a centre packet lie in its neighbourhood,
and users of a singleton lie in the neighbourhood of that base
point. These are triangle-free by four-clique exclusion. This
contradicts §3 and proves the failure bound.

## 5. One independent selection

Keep the common successes $X$ of size $N'\ge3N/4$ and set
$H=F[X]$. For nonedges use
$w_{xy}=k^{-1}\sum_i |L_i(x)\cap L_i(y)|$ with $L_i(x)$ the
points of the kept blockers. These are new pair weights unrelated
to the sampling weights. Their maximum weighted degree is at most
$2hR=O(D/t)$. By charging each shared point at the **later**
owner in §4,
$$
              \sum_{\{x,y\}\notin E(H)} w_{xy}d_H(x,y)
                  \le 2hN'D^2/u .                                \tag{4}
$$
The lists at earlier owners only grew, and restricting to $H$
can only lower common-neighbour counts.

Use [the finite selection inequality](WeightedOwners.md#1-finite-selection-inequality)
with $\beta=t/16$, $\lambda=l^{1/64}/D$. Its local term satisfies
$$
 P_\beta\le 3\,\#\text{triangles}(F)+2\beta hN'D^2/u,
 \qquad 2\lambda^2 P_\beta/N'=O((1+t)l^{1/32}/u)=o(1).
$$
For mean selected size $m$, the inequality gives
$\log(\lambda N'/((1+\lambda)m))\le O(Dm/N')+o(1)$.
Thus $m=\Omega(N't/D)$, since at $m\le cN't/D$ the left side
is at least $t/64-O(\log t)$ and $c$ can be taken small.
Removing owners above load $1/2$ costs at most
$N'\lambda e^{-\beta/2}=o(N'/D)$ in expectation.
Trim an outcome to size $\Theta(N't/D)=\Theta(Ct/l)$.
Each retained owner loses at most half its blockers per base on
discarding every blocker touching another retained list there.
This proves (1). All sampled graphs were induced, so these owners
are independent in the original graph.

## 6. A common seed or a linear extension score

The distinction between a payment and an extension score matters.
For $A\subseteq J$ let $\delta(A)$ be $C$ minus the maximum
original safe order through $A$. Put $b=\lfloor k/2\rfloor$,
$q=\lfloor(b-1)/2\rfloor$ and $m=|J|$. Fix $0<\sigma<1$.
Choose a **nonempty** $Y\subseteq J$ maximizing
$$
                       q|Y|-\delta(Y).
$$
The following alternative uses this same seed for all bases.

* If $|Y|\ge\sigma m$, its [extension score](SeedPayment.md)
  on **each** base is
  $p_i(Y)-|Y|-\delta(Y)\ge (b-1-q)\sigma m+q=\Omega_\sigma(C)$
  at maximum order. Indeed every singleton lies in a maximum
  there by [CompanionForest](CompanionForest.md), so the
  objective is at least $q$. More generally subtract the
  smallest singleton deficit from this lower bound.
* Otherwise put $P=J-Y$. The joint hypotheses of
  [DeficitRoutes](DeficitRoutes.md) hold with $a=\delta(Y)$
  and $h_x=q$ throughout $P$. Indeed for **every** $B\subseteq P$,
  optimality gives
  $\delta(Y\cup B)\ge\delta(Y)+q|B|$.
  Thus the remaining conditional deficits total $\Omega_\sigma(C)$
  even for arbitrarily small fixed seed fraction $\sigma$.
  If all singleton deficits vanish one can take $|Y|=1$ whenever
  the optimizing value is $q$, by choosing a singleton in a tie.

In the second case there is an explicit order test. For any
preliminary deletion $K$ outside $J$ making $N(Y)-K$ safe and
isolating there all surviving bare neighbours of seed points,
let $\Delta$ be the cut shortage in
[DeficitRoutes §2](DeficitRoutes.md#2-the-joint-cut-and-the-construction)
for these weights. There are no edges internal to $Y$ and $P$
is anticomplete to it. The construction gives order at least
$n+\delta(Y)+\Delta-|K|$ at cap $C$. At maximum order every
such common clearing therefore costs at least $\delta(Y)+\Delta$.

The theorem removes both density exceptions to the simultaneous
payment. It does not bound the cost of that last clearing from
above. The large-score case likewise still needs a funded
construction, as discussed in [PaymentCeiling](PaymentCeiling.md).

[Checks](packet_owners.py) exercise the update laws, induced
sampling, packet coverage, common-neighbour accounting, all-subsets
assertion and common seed inequality. The asymptotic proof is on paper.
