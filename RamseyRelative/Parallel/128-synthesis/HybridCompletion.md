# Orient some disagreements and pay the others together

## Which comparison is still open?

There is a quantifier issue in the recent chain. At the least failing
cap, [PaymentCeiling §2](PaymentCeiling.md#2-many-small-insertions-with-a-common-forbidden-exterior)
already gives the **unrestricted** disjoint payment in
[FixedOwners §1](FixedOwners.md#1-result). Indeed for a maximum $S$
it gives $Y\subseteq S$ of size $o(C)$ and an intrinsic maximum $E$
in a common exterior of size $n-o(n)$, with $|E|=C-o(C)$.
Every point of $E$ is blocked by $Y$ alone. Hence
$$
 c_E(Y)-|Y|-d_S-d_E=2|E|-C-|Y|=C-o(C).
$$
Here and below $d_A=C-|A|$. Thus the global nonpayment branches of
FixedOwners and JointProtection do not have to be ruled out again
asymptotically. Their finite conditional estimates do not imply those
branches occur. The displayed argument prescribes the **source**,
whereas here we prescribe the **recipient** $R$ and the other side
$T$ before any sampling. We never switch comparison sides.

## 1. The common bill

Use one four-clique-free graph $G$ of safe rank $C$. Safe sets avoid
its triangles and bare edges. Let $R$ be a maximum and $T$ a disjoint
safe set of deficit $d$. For $Y\subseteq T$ let $p(Y)$ be the fewest
omissions from $R$ allowing $Y$ to enter. Put
$$
 H_T=\max_{Y\subseteq T}(p(Y)-|Y|-d).
$$
Use [SharedCompletion §1](SharedCompletion.md#1-a-joint-price-with-exceptions).
Greedily remove two disjoint blockers of one $t\in T$ at a time
from $R$ until impossible. The owners of $j$ steps cost at least
$2j$ omissions, so the removed set $Z$ has size at most $4(H_T+d)$.
On $R'=R-Z$ the blockers of each $t$ have a common point when
nonempty, by triangle-freeness of its link.

Each exterior user $x$ pays $P_x\subseteq R'\cap N(x)$ and ordinarily
omits $U_x\subseteq (R'-P_x)\cap N(x)$ and $D_x\subseteq T\cap N(x)$.
Together they hit every blocker of $x$ on the two sides. From each
$r\in U_x$ record one whole blocker on $T$ if any, and from each
$t\in D_x$ record a common point of its blockers on $R'$ if any.
Recorded points must avoid the user's ordinary omissions.

**Move any further occurrences from $U_x$ to $P_x$**, dropping
records sourced there. Choices can vary by occurrence. Use the
updated data throughout. A disagreement occurs when a record hits
another user's ordinary omission. Give the users events $A_x$ in
one probability space such that disagreeing users cannot both pass.
For example use one bit per disputed nomination $rt$, prescribing
opposite values for ordinary omissions of $r$ and $t$ on that
nomination. With adaptive records one may instead use one bit per
target point, separating those recording it from those ordinarily
omitting it. Only disputed coordinates need be used.

For any independent set $X$ of passing users,
$$
 |X|-\left|\bigcup_{x\in X}P_x\right|\le D:=H_T+2d+|Z|\le5H_T+6d. \tag{1}
$$
Indeed complete $Y=T-\bigcup D_x$ by a largest $A\subseteq R$.
For $U=\bigcup U_x$, the set $(A\cap U)\cup T$ is safe. A blocker
on $T$ for a point of $A\cap U$ would have a recorded example
inside $Y$. A triangle on two such points and a removed $t$ would
put its recorded common point in $U$. Both are impossible. Thus
$|A\cap U|\le d$. Remove $Z,U$ and the paid points from $A$ and
insert $X$ with $Y$. Counting proves (1), in fact with the price
of this $Y$ in place of $H_T$ on the right before the last inequality.

## 2. A finite sampling bound

Take $b$ users with $\pi_x=\Pr(A_x)>0$, at most $k$ payments
each, and put
$$
 B=\sum_{xy\in E(G[\text{users}])}
 \frac{\Pr(A_x\cap A_y)}{\pi_x\pi_y}.
$$
Only actual user edges enter. For independent fair bits an edge
with opposite prescriptions costs zero, otherwise it costs $2^u$
for $u$ equal shared prescriptions. For $r>1$, integer $s\ge1$,
$L>0$ and $0<\theta\le\min_x\pi_x(2rs)^{-|P_x|}$ there is a
random induced sample of passing users with order $V$, edge count
$F$ and a common authorization set $Q\subseteq R'$ satisfying
$$
 \begin{aligned}
 \mathbb E V&=\theta b, &
 \mathbb E F&\le\theta^2(B+Lkb/s),\\
 \mathbb E|Q|&\le C/r+kb/L, &
 \alpha(\text{sample})&\le D+|Q|.                              \tag{2}
 \end{aligned}
$$
In particular all authorizations are actual points. This allows
a payment to have many mutually adjacent pairs of users.

**Proof.** Start each passing user at weight $1/\pi_x$ and others
at zero. Expected unordered edge potential (sum of endpoint
products) is exactly $B$. Process each paid point once. Its users
lie in one original neighbourhood and so induce a triangle-free
graph. Given current user weight sum $W$ there, authorize with
probability
$$
 q=\max(1/r,\min(1,W/L)).
$$
At $q=1$ leave weights unchanged. Otherwise, among these users
peel open neighbourhoods of remaining weight greater than $W/s$
as independent classes until the remainder has maximum weighted
degree at most $W/s$. There are at most $s$ classes. On rejection
zero all these users. On authorization keep either the remainder
with probability $1/2$ or one class with probability $1/(2s)$
each, allowing an empty outcome. Divide retained weights by the
joint retention probability and zero the others in this group.
Leave nonusers unchanged.

Individual weights preserve conditional mean. Products on edges
leaving the group do too. Only the remainder contributes internal
edges after the update, with conditional expected potential at most
$W^2/(sq)\le LW/s$ when $q<1$. At $q=1$ the increase is zero.
The sum of expected $W$ over the steps is at most $kb$. This gives
both the edge and authorization bills. Finally sample independently
given the weights with probabilities $\theta w_x$, valid by the
individual multiplier bounds. All surviving users have all payments
authorized and passed the same initial trial. Apply (1).

## 3. A near-full logarithmic budget

Let $l=\log C$, $t=\log l$, and assume $b=\Omega(C^2/l)$ and
$B=O(bC)$. Fix $0<\epsilon<1$. Suppose every user satisfies
$$
 \boxed{\quad \log(1/\pi_x)+|P_x|(t+3\log t+3)
                   \le (1-\epsilon)l .\quad}                    \tag{3}
$$
Then
$$
       H_T+d=\Omega(C/t)
$$
using only [MixedConflicts §1](MixedConflicts.md#1-a-uniform-lower-bound-on-every-conflict-cover).
With the same preprint input as [PacketOwners](PacketOwners.md)
this strengthens to **$\Omega(C)$**. At the least failure of order
$n>M(C)$, $M$ the triangle-free Ramsey order, every fixed
positive-density pool has the required order by Ramsey growth.
The theorem also works for $b$ of the stated size without minimality.

Indeed use $r=t^2$, $L=Ct^2$, $s=\lceil lt\rceil$,
$\theta=C^{-1+\epsilon}$. Then $\log(2rs)\le t+3\log t+3$. Use $k=O(l/t)$. We have $b=O(C^2/l)$ at least failure
by [Ramsey growth](RankLoss.md) and smaller-cap comparison.
In general first restrict to a subpool of order $\Theta(C^2/l)$
with the same bound on $B$ by uniform subsampling. Consequently
$$
  \mathbb E|Q|=o(C/t),\qquad
  \mathbb E F=O(\theta^2 bC),\qquad \mathbb E V=\theta b.
$$
For clarity, $Lk/s=O(C)$ and $kb/L=O(C/t^3)$.

On $V\ge C^{1+\epsilon/2}$ apply the pair case of MixedConflicts
at cap $a=\min(C,D+|Q|)$, raised to at least $\lceil\sqrt C\rceil$.
The cap bound follows from (2) and original independence. Thus
$F=\Omega_\epsilon((l/t)V^2/a)$ on these outcomes. Cauchy gives
$$
 O(\theta^2 b C)\,\mathbb E a
 \ \ge\ \Omega_\epsilon((l/t)(\theta b-C^{1+\epsilon/2})^2).
$$
This proves the first assertion. For the second, apply the convex
average-degree independence estimate used in
[LinkSplitting §1](LinkSplitting.md#1-a-finite-sampling-rule),
weighting outcomes by $V$. It gives
$$
 D+\mathbb E|Q|\ge \theta b f(2\mathbb E F/(\theta b))
              =\Omega_\epsilon(C),
 \qquad f(v)=c\log(v+2)/(v+1).
$$
The external input here is [Davies et al., Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5).

## 4. Choosing what to clear

For fixed common nominations, take the graph of still disputed
edges $rt$. To clear any sublist, pay $r$ only at users ordinarily
omitting it on that sublist. This removes that omission altogether,
including its outgoing record. Incoming records can still point to
the paid point. Give each remaining disputed edge an independent
fair bit. If a user has $h_x$ live prescriptions, its test in (3) is
$$
             h_x\log 2+|P_x|(t+3\log t+3)\le(1-\epsilon)l.
$$
Thus a whole star of expensive agreements can disappear at one
extra payment per affected user. Check $B$ **after** moving the
payments, since removing an opposite prescription may revive an edge.
For adaptive records the target-bit implementation works without
a common nomination graph. Any other joint law excluding all
remaining disagreements works as well.

For example if every user has $o(l/t)$ paid points and at most
$(1-\epsilon)\log_2 C$ remaining bits, and compatible adjacent
users agree on at most a constant number of bits, the theorem
applies with a smaller margin. The bits are counted **once per
user**, even for many paid classes. If agreements are heavy, one
can first pay all $R'$ ends supporting them and retest. A sufficient
test is that each user then pays $o(l/t)$ points and the residual
bit length and agreement bounds hold. In particular the empty
word case only needs the payment bound.

Conversely, for a prescribed $R,T$ with $H_T+d=o(C/t)$, in any
dense family passing the individual budgets with fixed slack, the
normalized edge sum $B/(bC)$ must diverge, even on every dense
subfamily. With fair bits this requires compatible adjacent pairs
with unbounded agreement. If a common clearing keeps the budgets
and eliminates that concentration, it certifies payment. This
conclusion uses neither the unavailable global nonpayment premise
nor an assumption of independence among co-users.

There is no assertion that a dense family with such budgets always
exists. Even with zero disagreements paying all required omissions
can exceed the budget. Also (1) is an omission from a completion,
not an induced graph deletion. For $d=o(C/t)$ a large $H_T$ is
genuine payment into the prescribed $R$, but the construction
does not yet increase order at fixed cap. The near-saturation
warning in PaymentCeiling still applies. See the
[finite checks](hybrid_completion.py) for the common trial,
clearing and conditional weight estimates.
