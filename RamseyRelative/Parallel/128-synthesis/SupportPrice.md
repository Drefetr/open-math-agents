# One price for rank loss and disappearing support

The price of a return in [PriceRemainder](PriceRemainder.md)
can be reduced by the number of edges losing their second tip.
This gives one graph where the two losses have a **joint** budget.
The support term has a further use. After a short temporary
deletion, every large selection has enough spare tips to serve
almost all possible labels with bounded reuse. We can then
choose the labels after seeing the selection, keeping it safe
after deleting all chosen labels.

## 1. A finite reduction or a simultaneous inequality

Let $G$ be four-clique-free of order $n>M(C)$ and intrinsic
safe rank $C$ at the least failure. Safety excludes triangles
and edges without a common neighbour (tip) in the host. Write
$B_r=n-M(C-r)$ for $1\le r\le C$. The optimization uses only
the fact that a deletion losing at least $r$ ranks
must cost at least $B_r$ vertices.

For an induced graph $J$ let $e_2(J)$ count edges with at least
two tips in $J$. Define
$$
 L_J(W)=e_2(J)-e_2(J-W).
$$
This includes lost endpoints. A surviving edge going from many
tips to one or none is charged just once. Write $s(J)$ for
intrinsic rank. For $\lambda,\mu>0$ and $R\ge r$ with
$$
             \lambda R+\mu e_2(G)\le B_r,                         \tag{1}
$$
there is $H=G-Z$ of rank $c=C-i$, where $i<r$ and
$|Z|\le\lambda i+\mu L_G(Z)$, such that **every** $W\subseteq H$
satisfies
$$
 \boxed{\lambda\min\{c-s(H-W),R-i\}+\mu L_H(W)\le |W|.}           \tag{2}
$$
We identify a graph with its vertex set in set operations.

Maximize $\lambda\min(C-s(G-Z),R)+\mu L_G(Z)-|Z|$, preferring
smaller deletions. The empty deletion earns zero, so (1)
excludes $i\ge r$. Comparing with $Z\cup W$ proves (2).
Equivalently start at the original graph and take any strict
improvement in (2). The gains telescope. Crossing rank loss
$r$ then gives an actual deletion costing less than $B_r$,
even if the last step overshoots. Otherwise the procedure
terminates with (2). No intermediate graph inherits extremality.

For example, if all intrinsic selections of size $c-d+1$ in
$H-W$ admit $d$ returns in $H$, with $1\le d\le R-i$ and
$d\le c$, then the test is
$$
                     |W|-\mu L_H(W)\ge\lambda d .
$$
To see this, such a selection plus its returns would exceed
$c$. The returns can differ between selections. Even a
certificate that uses no exposed edges can earn the credit.
Its value is assessed on the actual deletion, not separately
on overlapping private bills.

### Full depth and a shared-bill test

If $\lambda j+\mu e_2(G)\le B_j$ for every $r\le j\le C$,
take $R=C$ and omit truncation throughout. The same optimizer
proof works using the bound for the actual loss. This version
holds at both scales below.

Work in this $H$. For each candidate $x$ let $W_x$ be the union
of a common deletion $Y$, a private list $A_x$ containing $x$,
and requested sets from a fixed menu. Assume
every intrinsic selection in $H-W_x$ can take back $x$ in
$H$. Assign nonnegative targets $p_x$ realized by one law
on independent sets with the union of requested sets always
of size at most $b_0$. For example use [SharedBills §2](SharedBills.md)
with physical sizes as prices. Let $P_v=\{x:v\in W_x\}$.
For a twice-supported (at least two tips) edge $e$ in $H$ let $I_e$ be its tips
and $a_v=\max_{x\in P_v}p_x$, taking empty maxima as zero.
Define
$$
 f_e=\max\left\{
 \max_{x:e\text{ loses its second tip or an endpoint in }H-W_x}p_x,
 \quad\max_{z\in I_e}\left(1-\sum_{v\in I_e-\{z\}}(1-a_v)\right)
 \right\}.
$$
Then
$$
 \boxed{\lambda\sum_x p_x+\mu\sum_e f_e
   \le |Y|+b_0+\sum_{v\notin Y}\min(1,\sum_{x:v\in A_x}p_x).}      \tag{3}
$$
For a sampled independent set delete the union of its bills.
All returns coexist in $H$ by independence and restoration to
the individual hosts. The rank term earns at least the sampled
size times $\lambda$. Each edge disappears from the count if
a triggering candidate is sampled, or if all but one of its
tips are paid. For each tip the payment probability is at least
$a_v$. A union bound on nonpayment gives the second expression
even if no individual bill exposes the edge. Sum expectations
in (2). Thus (3) counts each physical edge at most once, with
an allowance for different bills completing one another.

For a local separation take the complete tripartite graph with
two vertices per part, $R=1,\ i=0,\ \lambda=3/2,\ \mu=1/10$.
Its rank is four and deleting one point keeps four. There are
twelve twice-supported edges and deleting one vertex loses
eight. So each term in (2) **alone** fits every deletion.
Deleting one point in each of two parts leaves rank three
and just one twice-supported edge. The two terms sum to $2.6$
at cost two. This tests the local inequality only, without
(1) or a first-failure claim.

## 2. A common probe and a rule for choosing spare tips

Here is the useful part of (2) on a selection. For any $U$
in $H$, at most $|U|/\mu$ edges with at least two tips in
$H$ have exactly one tip outside $U$. This is the one-tip
case of [CommonTipPacking](CommonTipPacking.md), now at the
residual price after paying for the rank loss as well.

Fix a positive integer $b$. Choose $w\le |H|$ with
$$
             e^{-bw/n}\sum_{j=0}^C\binom nj<1.
$$
There exists one $w$-set $Q$ in $H$ such that every intrinsic
selection $T$ in $H-Q$ has fewer than $b$ different vertices
that are sole tips in $H$ of edges in $T$. Indeed for each
possible $T$ of size at most $C$ list these tips before the
probe. A uniform $w$-set simultaneously hits every list of size
at least $b$ with positive probability. A surviving selection
could not have had a hit. This is the [LiveBatches](LiveBatches.md)
probe. In all subsequent assignments **restore $Q$**. In
particular a point of $Q$ can serve as a spare tip in $H$.

Fix such a $T$. For any originally safe set $S$ call a blocker
of $x\notin S$ an originally bare neighbour singleton in $S$
or an edge in $S$ forming a triangle with $x$. Suppose that
for every $E\subseteq T$ of size at most $u$, all but $b$
vertices of $H-T$ have $k$ disjoint blockers on $T-E$, for
an integer $k\ge1$. The exceptional labels may depend on $E$.

**Assignment.** For positive integer capacities $D,F$ with
$2n/D\le u$, all but at most
$$
                       2b+\frac nF+\frac{n}{F\mu k}                         \tag{4}
$
vertices of $H-T$ can be assigned one blocker on $T$ and, for
each pair blocker, a spare tip in $H$ different from its label.
Each selected point is used at most $D$ times and each spare
tip at most $F$ times. A pair record with its two tips is an
induced diamond by four-clique exclusion.

Discard the initial sole tips. Process the rest in any order,
giving one record wherever possible while respecting capacity.
Let $E$ and $U$ be the final saturated selected points and
spare tips respectively. Then $|E|\le 2n/D$ and $|U|\le n/F$.
Discard up to $|U|$ failed labels that themselves belong to $U$.
A remaining failure outside the exceptional set for this final
$E$ has $k$ blockers avoiding $E$. None can be bare. Each edge
has at least two tips in $H$ since the sole tips were excluded,
and every tip except the failed label must lie in $U$.
Each such edge therefore has a unique tip outside $U$, its
label. Different remaining failures expose different edges,
all charged to $L_H(U)\le |U|/\mu$. This gives (4). The term
$n/F$ matters in this argument because an edge losing all its
tips need not determine a unique label.

## 3. Deleting the labels together

Make a graph on assigned labels. Join any pair whose full
records (including labels) intersect. Also for every edge on
$T$ with at least two tips in $H$, choose any two such tips
and join them if both are assigned labels. These extra edges
number at most $\binom C2$. Sole tips were never assigned as
labels. Every independent set of this auxiliary graph gives
physically disjoint records, and $T$ remains intrinsic in $H$
after deleting all their labels. Indeed no edge of $T$ loses
all support. The chosen spare tips survive as well.

At most $2D+2(F+1)$ other records can meet any one record,
since each point outside $T$ occurs once as label and at most
$F$ times as spare tip. Discarding at most $b$ further labels
leaves auxiliary maximum degree at most
$$
                d=2D+2(F+1)+\lceil C^2/b\rceil.                  \tag{5}
$
This last trimming uses only the sum of the extra degrees.
For an integer $J\ge\max(1,d)$ sample independently at rate
$1/(4J)$ and discard every label with a sampled auxiliary
neighbour. Each label survives with probability at least
$3/(16J)$. If independence in $G$ is required too, also
discard vertices of sampled original degree above
$D'=\lceil C/J\rceil$. This costs at most $1/(16J)$ in
probability at each label by conditional Markov. Apply the
weighted independent-set law of [LinearFrequencies §1](LinearFrequencies.md)
to the remaining induced graph of maximum degree at most $D'$.
Thus every retained candidate can simultaneously have
marginal at least
$$
                \frac{\kappa\log(D'+2)}{8J(D'+1)}.                \tag{6}
$
The elementary alternative uses numerator one, by colouring.
Here the degree cap $C$ follows from neighbourhood safety.
For any fixed number of prescribed selections one may intersect
the assigned lists and union the auxiliary graphs before this
step, adding their degree bounds. Physical disjointness is per
selection. The same labels may have different records on each.

## 4. Scales at Ramsey order

Write $l=\log C$ and $t=\log l$. For fixed $0<\eta<1$ use
$b=\lfloor\eta n/32\rfloor$. There are two regimes, with
constants depending on $\eta$. In the second row the weighted
and blocker estimates depend on the [Davies et al. preprint,
Theorem 1.7](https://arxiv.org/pdf/2611.04297#page=5).

| Input | Rank scale $s$ | $\lambda$ | $\mu$ | $D$ | $F$ |
|---|---|---|---|---|---|
| Elementary | $C/l$ | $\Theta(C/l^2)$ | $\Theta(1/(Cl^2))$ | $\Theta(C)$ | $\Theta(Clt)$ |
| Preprint | $C$ | $\Theta(C/l)$ | $\Theta(1/C)$ | $\Theta(C/l)$ | $\Theta(Ct/l)$ |

In both regimes put $k=\lfloor\gamma l/t\rfloor$. By
[SharedBills §3–4](SharedBills.md), all but $b$ outsiders
have $k$ disjoint blockers on every originally safe selection
of size at least $C-\xi s$, for sufficiently small fixed
$\xi,\gamma>0$. For clarity the elementary instance uses
the elementary marginal in that proof. If $b$ outsiders
each had fewer than $k$ disjoint blockers, both ends of
a maximal packing (including singletons just once) give
at most $2k$ singleton omission requests per outsider.
The sampler gives $\Omega_\eta(s)$ simultaneous independent
entrants losing at most $4C/l^4$ points. Choose $\xi$ small
and reduce $\gamma$ to fit the request limit. This would exceed
the cap. The exceptional set is per selection.

Take $r=\lfloor\xi s/4\rfloor$ and use full depth. By [Ramsey growth](RankLoss.md),
$n=\Theta(C^2/l)$ and $B_r\ge M(r)+1=\Omega(s^2/l)$.
Choose the two price constants sufficiently small that (1)
holds with $R=r$ and $|Z|\le\lambda r+\mu e_2(G)\le b$,
using $e_2(G)\le nC/2$. Simultaneously require the full-depth
inequalities, possible since $B_j\ge M(j)+1=\Omega(j^2/l)$
for all $j\ge r$ and $\lambda=O(r/l)$. Take $w=O_\eta(C l)$ satisfying the probe
bound. Use $u=\lfloor\xi s/4\rfloor$, $D=\lceil2n/u\rceil$
and $F=\lceil 2n(1+1/(\mu k))/b\rceil$. These give the table.

Every intrinsic $T$ in $H-Q$ of size at least $c-r$ qualifies
since $i+r+u\le\xi s$. Such selections actually exist by (2).
Even after any further deletion $W$ with $|W|+w<\lambda r$,
one may use any maximum of $H-(Q\cup W)$, since its size is at
least $c-\lfloor(w+|W|)/\lambda\rfloor$. For the assignment
restore $W$ as well as $Q$. In particular at $W=\varnothing$
the initial selection is within $O_\eta(l^3)$ or $O_\eta(l^2)$
of the rank **of $H$**, respectively. These are not bounds
on its deficit in $G$.

By (4)–(5), outside fewer than $\eta n/2$ original vertices
(including $Z$ and $T$), all candidates have the stated law.
Consequently in any prescribed region of order at least
$\eta n$ one can take, on the same selection, the following
numbers of labels up to positive constant factors. Use
$J=\lceil\max(1,d)\rceil$ and sum marginals.

| Input | Disjoint records | Also independent labels in $G$ |
|---|---|---|
| Elementary | $C/(l^2t)$ | $C/(l^2t)$ |
| Preprint | $C/t$ | $Ct/l$ |

In the last entry $D'=\Theta(l/t)$ and $\log(D'+2)=\Theta(t)$.
These are alternative choices. In particular the larger
unrestricted choice does not assert that the labels themselves
can all be returned together. For a fixed number of selections
decrease the exceptional fraction for each accordingly.

**When the number of records becomes linear.** In the preprint
regime, if $e_2(G)\le K nC/t$ for a fixed $K$, one may increase
$\mu$ to a sufficiently small constant times $t/C$. This keeps
the full-depth constraints and $|Z|\le b$ while giving
$F=O(C/l)$. Thus (4)–(5) give $\Omega(C)$ physically disjoint
records with simultaneous label deletion on every qualifying
selection, before imposing label independence. Equivalently,
failure at every fixed linear fraction requires an unbounded
ratio $t e_2(G)/(nC)$ along a sequence resisting all such
choices. This is a condition on twice-supported edges, excluding
both bare and singly supported edges from the count.

The existence of these assignments after a common probe is a
necessary condition. To force a general reduction via (2) one
still needs a return whose cost net of support loss beats the
rank price, or a way to force that inequality through successive
improvements. Neither follows from disjointness alone.

[Checks](support_price.py) test the joint price, the probe,
saturated tip collisions and safety after removing the labels.
