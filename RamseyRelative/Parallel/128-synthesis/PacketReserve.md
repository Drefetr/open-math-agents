# Keeping a small safe packet while sampling the exterior

There is a single distribution on originally safe sets which keeps
each point of a prescribed small safe packet with probability tending
to one, yet gives **every** exterior point the usual logarithmic
independence lower bound to leading order in the same theorem.
This applies even to the parts of maxima in
[PaymentCeiling §2](PaymentCeiling.md), each of which blocks almost
the entire graph when held fixed.

At Ramsey order this reserves a linear amount of cap against **all**
simultaneous ticket allocations on that packet. We also obtain the
bound for the abstract successful rows of [MixedCapacity](MixedCapacity.md)
without needing an underlying copy inequality. The estimates are
upper bounds on available credit. They do not guarantee an affordable
opening.

## 1. A common distribution

Let $G$ be four-clique-free of maximum degree at most $C$. A safe
set avoids triangles and edges in no triangle, tested in $G$.
In particular every open neighbourhood is safe, so the degree
hypothesis holds at safe rank $C$. Fix a safe set $I$ of size
$L>0$ and any region $V$ disjoint from it. Write $u=\log C$.

There is a law on safe $S\subseteq I\cup V$ with
$$
 \Pr(i\in S)\ge 1-o(1)\quad(i\in I),\qquad
 \Pr(v\in S)\ge (a-o(1))u/C\quad(v\in V)                         \tag{1}
$$
in either regime

* $I$ independent and $L=o(C)$,
* $I$ arbitrary safe and $L=o(C/\log\log C)$.

Here $a>0$ is the constant for four-clique-free graphs in the
preprint [Davies et al., Theorem 1.5](https://arxiv.org/pdf/2611.04297#page=5).
We use its distribution on independent sets with individual
probabilities at least
$f(d)=a\log(d+2)/(d+1)$ at degree $d$, reducing $a$ if needed.
This function is decreasing and convex, for example by integrating
$a/(1+t(d+1))$ over $0\le t\le1$.

For both proofs use sets of users $A_i\subseteq V$. Call a point
light if it belongs to at most $K$ sets, heavy otherwise. In the
light experiment authorize some indices and sample light points
only, all of whose indices are authorized. Suppose each index has
authorization probability at most $\epsilon$, each light point
is sampled with probability $\rho$, and given its presence its
expected degree in the induced sample is at most $\rho D$.
Apply the cited theorem inside each sample. By conditional Jensen
the resulting independent set $X$ includes each light point with
probability at least $m=\rho f(\rho D)$. Keep all unauthorized
indices together with $X$.

Provided this union is safe and each $A_i$ is safe, mix in a second
experiment with probability
$$
 \sigma=\frac{Lm}{K+1+Lm}.
$$
In it take just $A_i$ for a uniform index. Each heavy point then
receives at least $\sigma(K+1)/L=(1-\sigma)m$. Thus the finite
lower bounds in (1) are respectively
$$
                  (1-\sigma)(1-\epsilon),\qquad (1-\sigma)m.      \tag{2}
$$
In the second experiment an entire safe neighbourhood may be used.
No independence assertion about that output is required.

## 2. Independent packets and abstract tickets

Use the original bare neighbours of $i$ inside $V$ as $A_i$.
These sets are independent, since adjacent users would support
the alleged bare edges. The light union is safe because both sides
are independent and no bare edge crosses between them.

Authorize indices independently with probability $\theta\in(0,1)$.
A light point of multiplicity $j$ whose indices are authorized
is independently thinned with retention probability $\theta^{K-j}$.
Then $\epsilon=\theta$, $\rho=\theta^K$, and **adjacent** light
points have independent inclusion since their index lists are
disjoint. Take $D=C$. For example put
$x=\min\{\sqrt{C/L},\sqrt u\}$, $K=\lfloor u/x\rfloor$,
$\theta=\exp(-\sqrt x)$. Then $\log(1/\rho)=o(u)$,
$m\sim au/C$ and $\sigma=O(Lx/C)=o(1)$.

More generally let $A_i$ be any independent sets in the exterior
and suppose every independent $X\subseteq V$ satisfies
$$
 |X|+\sum_{i:X\cap A_i=\varnothing} b_i\le c,\qquad b_i\ge0.
$$
In the light experiment collect unauthorized tickets, and in the
heavy experiment collect none. Both exterior outputs are now
independent. Taking expectations proves
$$
 \boxed{(1-\sigma)\big[m|V|+(1-\theta)\sum_i b_i\big]\le c.}       \tag{3}
$$
For [MixedCapacity §1](MixedCapacity.md) choose **one arbitrary
successful row per label** and take its isolated vertices as $A_i$.
An independent trace cannot see a row edge. Thus when its deficit
is below the ticket sum, every missed isolate set forces the
corresponding charge to be at least $b_i$, simultaneously.
At larger deficit the inequality is automatic. This proves (3)
for arbitrary menu sizes, empty isolate sets included.

## 3. Safe packets with edges

Use $A_i=N_G(i)\cap V$. These are safe and triangle-free. The
light union will be anticomplete across the two parts. Adjacent
users can now share many indices. For example join an independent
packet to both ends of an edge. Naive common authorization alone
can inflate conditional neighbour probabilities by $\theta^{-L}$.

We adapt the weighted splitting of [PacketOwners](PacketOwners.md)
to control the degree **at each sampled point**. Give light
vertices initial weight one, omit heavy vertices, and process each
index once. Choose an integer $s\ge1$, a threshold $B>0$ and
$0<\theta<1$. At current user mass $Z$ authorize with probability
$$
                     p=\min(1,\max(\theta,Z/B)).
$$
If $p=1$ do nothing. Otherwise on rejection zero all users.
On authorization peel from the positive users independent classes
as follows. While some vertex in the remaining user graph has
neighbours there of weight greater than $Z/s$, remove those
neighbours as one class. Triangle-freeness makes the class
independent and there are at most $s$ classes. Keep the remainder
with probability $1/2$, or each peeled class with probability
$1/(2s)$, using unused probability for the empty set. Zero the
other users and multiply survivors by the reciprocal of their
overall retention probability, including authorization.

Each weight preserves its conditional mean. Hence $\mathbb E Z\le C$
and $\epsilon=\theta+C/B$ suffices. A positive final weight is at
most $(2s/\theta)^K$ and certifies all its indices were authorized.
For a fixed light vertex $v$ track
$$
                 w_v\sum_{z\sim v}w_z .
$$
Terms with at most one endpoint in the update preserve their means.
For an updated $v$ the internal terms can survive only together in
the remainder, with expected product multiplier $2/p$. Their new
conditional expectation in total is at most
$2w_v Z/(ps)\le 2w_v B/s$ when $p<1$. This also bounds the
increase, which is zero at $p=1$. Summing over at most $K$
incident updates and using $\mathbb E w_v=1$ gives a final
expectation at most
$$
                         D=C+2KB/s .
$$
Now sample independently conditional on the weights with probabilities
$\rho w_v$, $\rho=(\theta/(2s))^K$. Dividing the expected incident
sampled edge count by $\rho$ gives exactly the required conditional
degree bound $\rho D$.

Set $t=\log u$, $s=\lceil u^4\rceil$, $B=C\sqrt s$,
$\theta=1/u$ and
$K=\lfloor\sqrt{(1+Lu/C)u/t}\rfloor$. Since $Lt/C=o(1)$,
$1+Lu/C=o(K)$ and $K=o(u/t)$. Thus $D\sim C$,
$\log(1/\rho)=o(u)$, $m\sim au/C$ and $\sigma+\epsilon=o(1)$.
This proves (1).

## 4. What this rules out at Ramsey order

For any nonnegative weights $w$ satisfying $w(S)\le c$ on safe
sets, (2) gives
$$
          (1-\sigma)[(1-\epsilon)w(I)+m w(V)]\le c.               \tag{4}
$$
In particular take $c=C-d$, exterior weights one, and label
weights $1+h_i$ as in [PacketBlocks](PacketBlocks.md). If
$n\ge M(C)$ and $|V|\ge\eta n$ for fixed $\eta>0$, then
$$
                     d+L+\sum_i h_i\le C-\Omega_\eta(C)
$$
by the [Ramsey lower bound](https://arxiv.org/abs/1302.6279).
The same reserve applies to $d+\sum b_i$ in (3). Conversely,
if the left side approaches $C$ within $o(C)$, the exterior
must have order $o(C^2/\log C)$. This uses the actual graph in
which the credit bound holds, even if its marks have changed.

**Limit on balanced groups.** Suppose $L=o(C)$,
$d+L+\sum h_i=C-o(C)$ and $C-d\ge\delta C$ for fixed
$\delta>0$. Even granting zero physical charges in
[PairedTips](PairedTips.md), no partition in PacketBlocks can
produce order above $M(C-d)$ for large $C$. Indeed the exterior
is already $o(C^2/\log C)$. Each group of size $j\le L$ supplies
at most $O(j^2/\log(j+2))$ sites by [Ramsey growth](RankLoss.md).
Over all repetitions $\sum j=L+\sum h_i\le C$, so the total is
$O(CL/\log(L+2))=o(C^2/\log C)$ as well. The benchmark is
$\Omega_\delta(C^2/\log C)$. This limits the actual site graphs,
even with heterogeneous tickets and optimally chosen groups.
It says nothing against pooling many labels into one request.

There is a version **before** clearing. For the conditional credits
of PacketBlocks with seed $Y$ and packet $P$, take $I=P$ and let
$V$ consist of all outsiders individually safe with $Y$. Use §2
with bare contacts in the original graph. Every independent
exterior output can accompany $Y$ and its retained labels. A
triangle with two seed points is excluded by individual safety,
one with a seed and a label by anticompleteness, and one with two
exterior points by independence. Thus (4) holds with $c=C-d$
and $w(i)=1+h_i$ even here. Near-total conditional credit requires
almost every outsider to be blocked by the **seed alone**, before
any target deletion. In particular this is impossible for
$|Y|=o(C/\log C)$ at Ramsey order since at most $C|Y|$ outsiders
touch it.

Finally, in a graph of safe rank $C$ the light experiment alone
with high probability loses $o(L)$ packet points by Markov.
Together with $\sigma=o(1)$ and the cap on every output, (1)
therefore gives an independent extension of size $\Omega_\eta(C)$
inside any specified region of size $\eta n$ after dropping
$o(L)$ points. Repeat on the unused region down to half its size
to obtain $\Omega_\eta(n/C)$ disjoint extensions, each with its
own omissions.

**Common omissions.** One can even get $C^{1-o(1)}$ disjoint
linear extensions after the **same** $o(L)$ omissions. Conditional
on the authorization and sampling outcome, let $p_v$ be the
independent-set marginal on that sample (zero off it). The common
lower bound $f(\deg_{\rm sample} v)$ need not be small enough
for packing. Instead use
$$
        p'_v=\min\{p_v,f(\rho D/2)\}.
$$
This thinning still has unconditional light-experiment marginal
at least $\rho f(2\rho D)/2$ at every light point by conditional
Markov. Heavy points number at most $LC/(K+1)=o(C^2/u)$ by
incidence counting. Hence the expected thinned size is linear.
Discard outcomes with more than $\sqrt\epsilon L$ authorizations,
losing at most $\sqrt\epsilon C$ in expectation. Fix a remaining
outcome with conditional thinned mean at least $\beta C$ for a
constant $\beta>0$. After excluding any union of $r$ previously
chosen extensions, the conditional mean on unused points is at
least $\beta C-rC f(\rho D/2)$. Greedy extraction works up to
$\lfloor\beta/(2f(\rho D/2))\rfloor=C^{1-o(1)}$ extensions.
All accompany the very same unauthorized packet. This applies
to the parts in PaymentCeiling §2 since their size is
$o(C/\log\log C)$. It does not make the extensions mutually
compatible in one safe set. Nor can the independent regime
extend to all $L=C$. A maximum independent set of a triangle-free
Ramsey extremizer already uses the whole cap, contradicting (1)
by expectation if that extension held.

[Checks](packet_reserve.py) test finite update identities, the
shared-edge obstruction, heavy mixing and safety. The distribution
theorem and asymptotic conclusions are paper proofs.
