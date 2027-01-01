# Simultaneous exchanges into one prescribed maximum

Fix the **recipient** $R$ first. We prove that either it receives
a linear net payment from a given disjoint near-maximum $T$, or a
linear number of points of $T$ can be exchanged for distinct
neighbours in $R$ in **every combination**. More generally this
works inside any prescribed positive fraction of $T$. The only
price hypothesis concerns insertions from $T$ into $R$.

There is a stronger restriction at exact size. For a fixed maximum
source, at most **two** pairwise disjoint large recipients outside
it can resist a linear payment from it. Deleting at most $3C$ points
leaves only recipients admitting a linear payment from that source.
The cap and the number of demands remain symbolic.

**Scope correction.** The global small-payment hypothesis of
[CommonConcentration §§4–6](CommonConcentration.md) is already
impossible asymptotically by [PaymentCeiling §2](PaymentCeiling.md),
as also noted for related arguments in [HybridCompletion](HybridCompletion.md).
In that proof small parts of one maximum block a common exterior
of order $n-o(n)$, and the recipient is then chosen inside it.
The payment is $C-o(C)$. The finite concentration estimates remain
valid. Section 4 below recovers the common deletion without assuming
any small payment and explains exactly which one-sided bounds the
rest of that argument needs.

## 1. Data and the two types of exchanges

In one four-clique-free graph of safe rank $C$, freeze bare edges and
triangles as forbidden cliques. Take a safe $R$ of size $C$ and a
disjoint safe $T$ of size $C-d$. Define
$$
 p(Y)=\min\{|B|:B\subseteq R,\ (R-B)\cup Y\text{ safe}\},
 \qquad h=\max_{Y\subseteq T}(p(Y)-|Y|-d)_+.
$$
The positive part matters. On a single triangle with $|R|=2$
and $|T|=1$ the raw maximum is $-1$. A blocker of $x$ on a safe set is a
bare neighbour singleton or a pair making a triangle with $x$.

For any $L\subseteq T$ of size $l>0$ we obtain distinct pairs
$(t,r_t)$ with $t\in L$, $r_t\in R$, $tr_t$ an edge, such that
for every sublist $J$ of their first coordinates,
$$
                      (T-J)\cup\{r_t:t\in J\}\text{ is safe}.
$$
The number of pairs is at least
$$
 \boxed{\quad\frac13\left(\frac{l^2}{l+12C}-10h-12d\right).\quad}    \tag{1}
$$
One of two uniform types suffices.

* Every $r_t$ is blocked on $T$, and all its blockers contain $t$.
* Every $r_t$ is individually free on $T$, and each $t$ makes a
  triangle with $r_t$ and another free point of the same completion.

Thus if $h+d=o(C)$, every fixed positive fraction gives a linear
family. Even the set of coordinates belonging to **no** single
adjacent swap has order $O(\sqrt{C(h+d)})$. The same conclusion
holds for coordinates not covered after taking a maximal sequence
of disjoint batches of the guaranteed sizes on the coordinates
remaining. Distinct batches need not work together.

## 2. Proof by filtering the deleted coordinates

First clean $R$ as in [PrescribedCompletion](PrescribedCompletion.md).
Repeatedly reserve two disjoint remaining blockers of any one
$t\in T$, deleting their points. The owners of $k$ steps cost at
least $2k$ on $R$ and number at most $k$. Thus $k\le h+d$.
The removed set $Z$ has size at most $4(h+d)$. On $R'=R-Z$ each
nonempty blocker family of $t$ has a common point $c_t$.
Indeed intersecting singletons and pairs without a common point
would include the edges of a triangle in a link.

Call $r\in R'$ free if it has no blocker on $T$. For each nonfree
$r$ choose one blocker $B_r$ there. For each $t\in B_r$ do the
following.

* If some blocker of $r$ on $T$ misses $t$, choose one and join
  $t$ to all its points in an auxiliary graph on $T$.
* Otherwise $t$ is a possible single exchange for $r$. Remember
  this possibility. Also join $t$ to each **different** $u$
  with $c_u=r$.

The first rule contributes at most $4C$ edges. The second contributes
at most $2|T|$, since each $u$ names at most one $r$ and each
$r$ has at most two possible exchanges. Choose an independent
$D\subseteq L$ of order $m\ge l^2/(l+12C)$ by the random-order
bound. Only the auxiliary graph is used for this independence.

Complete $T-D$ with a largest compatible subset of $R$, then
discard $Z$ from the completion to obtain $B\subseteq R'$.
The definition of $h$ gives
$$
                 |B|\ge m-h-|Z|\ge m-5h-4d.                       \tag{2}
$$
Write $B=B_1\sqcup B_0$ for its nonfree and free points, of sizes
$k,f$. Every $r\in B_1$ has a point $t\in B_r\cap D$.
By the first rule all blockers of $r$ contain $t$, since otherwise
the chosen blocker missing it would also have to meet $D$.
Choose one such $t$ as its trigger. By the second rule **every**
$u\in D$ with $c_u=r$ equals this trigger.

For any subset of $B_1$, remove its distinct triggers from $T$
and add the subset. A conflict using one entrant has been hit.
A conflict using two entrants must have its tip $u\in D$ by
the completion, and one entrant is $c_u$. Hence the tip has
also been removed. The cap applied to all of $B_1$ gives at
least $k-d$ distinct triggers. Take one entrant for each. This
proves the first type.

For the second type consider $u\in D$ making a triangle with
two members of $B_0$. Assign it its centre $c_u$, necessarily
in $B_0$. If $s$ different centres are assigned, deleting them
from $B_0$ leaves a set which can accompany all of $T$. Indeed
individual members are free, and all conflicts with two members
were hit. Thus $s\ge f-d$. At least $2s-m$ centres are assigned
just once. Use these centres with their unique assigning tips.
For any selected centres, a triangle with two of them and a
retained tip would have assigned that tip to one of them, which
is impossible. This gives at least $2f-2d-m$ pairs of the second
type. The larger of the two bounds is at least
$(2k+2f-4d-m)/3$. Substitute (2) to obtain (1).

The second rule is needed in the first-type proof. Knowing that
each entrant separately has a trigger does not settle triangles
using two entrants.

## 3. Exact sources and the number of resistant recipients

Now fix **any** maximum $F$ as source. A slot $s\in F$ can be
exchanged for at most two outside vertices. In fact each such
vertex must see $s$ by maximality. Two substitutes must be
adjacent, since otherwise both could enter $F-s$. Three would
form a four-clique with $s$. Conversely an outside vertex can
serve at most two slots by looking at any one of its blockers.

Take a disjoint safe recipient $E$ of size $C-e$. Use the net
payment
$$
 h_E=\max_{Y\subseteq F}\left(c_E(Y)-|Y|-e\right)
$$
with $c_E$ the corresponding omission cost. Let $L$ be the slots
of $F$ having no substitute in $E$, $l=|L|$. Then
$$
                       h_E+2e\ge \frac{l^2}{l+8|E|}               \tag{3}
$$
when $l>0$. Indeed every member of $E$ has a blocker on $F$.
Use just the first auxiliary rule, on $L$, for every member of
$E$. An independent $D$ of size at least the right side cannot
release **any** member of $E$ on $F-D$. A released member would
give a single exchange in $L$. Thus $c_E(F-D)=|E|$, proving (3).
In particular the paying insertion can be required to force
complete omission.

For example if $h_E+2e<C/81$, then $l<C/3$. Three pairwise
disjoint such recipients outside $F$ would require more than
$2C$ slots counted with multiplicity, impossible. And outside
$F$ and all its substitutes, a deletion of at most $3C$,
**every** safe recipient satisfies $h_E\ge C/9-2e$.
At a least failure the remaining induced graph has an intrinsic
maximum of size $C-O(\sqrt{C\log C})$ by
[smaller-cap comparison](RankLoss.md). The same existence holds
after any further $O(C)$ deletions. Only the incoming price from
$F$ is asserted. This does not settle the price into $F$.

### One short menu for the entire remainder

Outside those $3C$ points, even the choice of the paying insertion
can be restricted to a fixed list of $O(\log C)$ possibilities,
with a smaller linear margin. For each outside vertex use its
first-rule graph on $F$, with at most four edges. A deletion
$D\subseteq F$ can release that vertex only if it contains one of
these edges. Take independent samples of density $1/16$ on $F$.
With $K\log C$ samples, for sufficiently large absolute $K$ and
large $C$, each coordinate occurs in at least $1/32$ of the
samples and each pair in at most $1/192$ of them, by binomial
tails and a union bound over $O(C^2)$ events. Fix these samples.

For any $E$ in the remainder the mean deletion size is at least
$C/32$, and the mean number of individually released members
of $E$ is at most $4|E|/192$. Taking the best $F-D$ on this list
gives payment at least $C/96-2e$. This uses no bound on the number
of possible recipients.

## 4. Repairing the common deletion argument

A power-saving exception bound for **any** prescribed safe bank
$F$ of deficit $a$ follows from [WeightedPatterns §1](WeightedPatterns.md)
with the elementary random-order bound, without any payment
assumption. At most
$$
                         O(C^{2-1/64}+Ca)                          \tag{4}
$$
outsiders have at most three disjoint blockers there. For each
such point the union of a maximal packing gives a cover of size
at most six. In that finite inequality take $b=k=6$,
$r=\lceil C^{1/64}\rceil$, $s=\lceil 48e^2 r^6\rceil$ (here
$e$ denotes Euler's number), $\gamma=1/W$ and $f(u)=1/(1+u)$.
Then $W=O(r^{36})$, $\rho=r^{-5}$ and $\gamma\rho C/r$ tends
to infinity. The left side for $N$ outsiders is at least
$rN/(3C)$ for large $C$. This proves (4).

Consequently the common deletion in
[CommonConcentration §4](CommonConcentration.md) works for
$r_0=\lfloor C^{\epsilon/64}\rfloor$ prescribed disjoint
banks of deficits $O(\sqrt{r_0 C\log C})$, by a union bound.
For $0<\epsilon<1/2$ the total loss including the banks is
$O(C^{2-\epsilon/3200})$ or better. One can take successive
intrinsic maxima as there. They need not have equal singleton
prices. Only the lower bound of four disjoint blockers is used.

For the subsequent cleaning, seed and peeling arguments one
needs only
$$
       c_{F_i}(Y)\le |Y|+d_W+d_{F_i}+H
       \quad(Y\subseteq W)
$$
for each indicated recipient and relevant disjoint selection $W$.
There is no reverse inequality. With $H\le C^{1-\epsilon}$
the same template and exponents in §§4–6 apply with this reduced
bank count, which still exceeds $C^{(\epsilon/3200)/12}$.
If one of these inequalities fails we already get a payment into
a specified bank. In particular the single prescribed maximum
version is unconditional as a dichotomy.

Thus under resistance into a prescribed maximum $R$, one can
choose a disjoint near-maximum $T$ behind the common deletion,
so **every** $t\in T$ has at least four disjoint blockers on $R$.
Nevertheless (1) forces linearly many simultaneous exchanges in
the opposite direction, into $T$ from $R$. Every such swap is
asymmetric: $t$ cannot replace its partner in $R$, even if two
more points of $R$ are also removed. These statements concern
the same original sets.

This leaves a specific issue. The many simultaneously swappable
near-maxima can overlap $R$ after the swaps. A bound only on
incoming payments from disjoint sets cannot be reapplied to
those rows without accounting for that overlap. No order gain or
new numerical threshold follows here.
[Finite checks](recipient_swaps.py) test the auxiliary graphs,
the two types of simultaneous returns and full omission.
