# Exact completion after retaining a common seed

[LocalPriceTransfer](LocalPriceTransfer.md) preassigned one endpoint
of some triangle edges. We can dispense with every designation if
we first install a small safe seed in each helper. The seed can
depend on the helper but stays fixed across **all** requests there.
The completion is reoptimized over the whole helper, including
points absent from the previously chosen completion.

The proof works even with no degree bound on helper tips. It also
charges a mixture of recipient omissions and returned points in
the same inequality. At Ramsey order we can cut off the highest
helper degrees first and still have room for the common exclusions.
This gives simultaneous switches at equality.

## 1. Finite statement

As in [LocalPriceTransfer §1](LocalPriceTransfer.md), freeze the
original forbidden cliques in a four-clique-free graph of safe
rank $C$. Take disjoint safe $R,T_1,\ldots,T_k$, $|R|=C$.
Put $X=(\bigcup_i T_i)-Q$, $R_0=R-Q$. Draw $D$ on $X$ with all
edges between distinct sources in forbidden cliques entirely in $X$.
Use the mixed payment
$$
 h=\max_{U\subseteq S\subseteq X,\ S\ {\rm safe}}
                   (c_R(U)+|S-U|-C)_+,
$$
where $c_A(U)$ is the fewest omissions from $A$ admitting $U$.
One may use an upper bound computed before $Q$. For each $i$ take
any helper $H_i\subseteq T_i-Q$. Define for safe $W\subseteq X$
$$
 r_i(W)=\max\{|J|:J\subseteq H_i-W,\ J\cup W\ {\rm safe}\}.
$$
The same price counts a requested member of the helper once.
Fix positive integers $a,b$, and let $P_0$ contain the vertices
of $D$ of degree greater than $a$. Write $f_i=C+h-|H_i|$.

There are safe seeds $W_i\subseteq X-P_0$, a common request
exclusion $P\supseteq P_0$ in $X$ and a common $Z\subseteq R_0$
satisfying
$$
 \begin{aligned}
 |W_i|&\le bf_i,& r_i(W_i)&\ge |H_i|-abf_i,\\
 |P-P_0|&\le b(a+1)\sum_i f_i,& |Z|&\le 2(ab+1)\sum_i f_i.
 \end{aligned}                                                     \tag{1}
$$
For every safe $Y\subseteq X-P$ of size at most $b$, $W_i$ and
$Y$ are disjoint and safe together, and
$$
 \boxed{\quad r_i(W_i)-r_i(W_i\cup Y)\ \ge\
 |Y|+\max_{U\subseteq Y}\big(c_{R_0-Z}(U)-|U|\big).\quad}             \tag{2}
$$
Thus the uncharged members still cost one each even when a proper
subrequest is driving the payment. The left side is the actual
loss with the seed retained. We make no assertion that the same
bound holds if one releases that seed.

## 2. One increasing score

Start with $P=P_0,Z=\varnothing$. Process the helpers in order.
For the current helper write $H,r,W$ and start with $W=\varnothing$.
After each step exclude the new seed points and their $D$-neighbours
from further requests. Thus $Y$ from the remaining domain is safe
with $W$. In fact a forbidden clique meeting two disjoint safe
sets in $X$ has a drawn edge between them. Otherwise every point
on either side would belong to the same source as every point on
the other, contradicting safety of that source.

Let $l=r(W)-r(W\cup Y)$. Then $0\le l\le a|Y|$. From an optimum
$J$ for $W$, discard $J\cap Y$ and the drawn neighbours in $J$
of points in $Y-H$. For a conflict meeting $Y$ and $W\cup J$
there must be a drawn edge across that split. It cannot go to $W$,
and an edge to $J$ must start outside $H$'s **source**. This
proves the estimate, including when $Y$ meets $H$.

While (2) fails choose such a $Y$ and a maximizing $U$. Record
$Y-U$ as ordinary returns. If $l<|Y|$, use $U=\varnothing$
instead, recording all of $Y$ as ordinary. In that case put $q=0$.
Otherwise take
$$
                    q=l+1-|Y-U|\le ab+1 .
$$
We have $c_{R_0-Z}(U)\ge q$. Use the
[small certificate lemma](LocalPriceTransfer.md#2-common-exclusions)
to put at most $2q$ fresh points into $Z$ on which $U$ already
costs $q$ omissions. In both cases put $Y$ into $W$ and exclude
its closed drawn neighbourhood.

The score
$$
           r(W)+\sum_{\rm steps}\big(q+|Y-U|\big)
$$
starts at $|H|$ and increases by at least one each step. It never
exceeds $C+h$. Indeed let $A$ be the union of the recorded $U$'s
for this helper. Its omission cost on $R$ is at least the sum of
the $q$'s by disjoint certificates. Take $S=W\cup J$ for **one**
current optimum $J$. Then $|S-A|=r(W)+\sum |Y-U|$. This is a
single admissible comparison for the original $h$.

There are at most $f_i$ steps. Equations (1) follow by summation.
Later exclusions only reduce the right side or the request domain.
There is no multiplier for colouring an interaction graph, and
no bound on the number of requests sharing a helper tip.

## 3. Joint assignments and simultaneous returns

Fix any optimum $J$ for a final seed $W$. Suppose $L\subseteq J$
is a feasible loss for $Y$, meaning $J-L$ avoids $Y$ and
$W\cup(J-L)\cup Y$ is safe. Write $B(x)=J\cap(\{x\}\cup N_D(x))$.
For any $V\subseteq Y$ the loss $L\cap\bigcup_{x\in V}B(x)$
suffices for $V$. A new conflict would have to use a restored
point, a point of $V$ and possibly a third point. If the restored
point and the request are in the same source, the third point
must be in another source. It cannot be in $W$ since $V$ avoids
its drawn neighbours, or in $J$ since that is in the helper source.
If in $V$ it sees the restored point by a drawn edge. This proves
the restriction rule.

Partition $Y$ arbitrarily into $U$ and $Y-U$. For every surviving
recipient point with a blocker on $U$, choose **any** such blocker.
Assign it to a point of $L$ in the union of $B(x)$ over the blocker.
At the same time assign each ordinary $x\in Y-U$ to a point of
$L\cap B(x)$. **All these images can be distinct.** For any
subfamily let $U'$ be the union of its blockers and $O'$ its
ordinary points. Apply the restriction rule and (2) to
$V=U'\cup O'$ with subrequest $U'$. This gives at least
$c_{R_0-Z}(U')+|O'|$ available images, proving Hall.

In particular if $|L|=|Y|$, no subrequest costs more than its
size on the surviving recipient. Any violation forces strict loss
even for the reoptimized completion.

For simultaneous switches take disjoint safe requests outside $J$
of size at most $b/2$ with feasible $|L_j|=|Y_j|$ in this same
completion. Separate them by forbidding drawn edges between requests
and common neighbours in $J$ via drawn edges. Then for **every**
subfamily the union of its losses suffices for its union of requests.
Indeed a conflict using two requests cannot use a drawn edge between
them. Two request points in the same source would need a third point
in another source, impossible in $W$, in another request or in $J$
by separation. The losses are pairwise disjoint by (2) on each
two-request union. This returns the same order simultaneously, with
no bound on total size. Equality in the reoptimized price alone
does not prescribe a single $J$ for these switches.

### How much reoptimization can cost

Write $l(Y)=r(W)-r(W\cup Y)$ and let $l_J(Y)$ be the minimum
feasible loss inside the fixed $J$. With $B(Y)=\bigcup_{x\in Y}B(x)$,
$$
 0\le l_J(Y)-l(Y)\le |B(Y)\cap N_D(W)|.                           \tag{3}
$$
Indeed write an optimum after insertion as $(J-L)\cup K$ with
$K$ outside $J$. Putting back all of $L$ outside $N_D(W)$ when
dropping $Y$ is safe. Any new conflict needs a restored helper
point and some member of $W$ outside the helper source, since
the helper itself is safe. Thus optimality before insertion gives
$|K|\le |L\cap N_D(W)|$. Dropping $K$ and applying the restriction
rule gives $l_J(Y)\le |L\cap B(Y)|$. Subtract $l(Y)=|L|-|K|$.

For separated requests outside $J$ the sets $B(Y)$ are disjoint.
Consequently **the sum of all reoptimization gaps** on such a
list is at most $|J\cap N_D(W)|\le abf_i$. For any optimum
chosen in advance, all but at most that many reoptimized tight
requests on the list switch simultaneously inside it.

The gap can be real even after a legal seed step. Use two sources
$\{s,x\}$ and $H=\{p,q,m\}$. Put triangles $spm,sqm$ and bare
edges $xp,xq$. Add five independent recipients matched privately
to these five points and also join $s$ to the mate of $x$.
The matching stays bare, so the cap is five. With no exclusions
and $a\ge3$, $s$ costs two on the recipient but loses just one
on $H$. Take this step. The unique optimum with $s$ is $J=\{p,q\}$.
The request $x$ avoids the closed drawn neighbourhood of $s$.
It loses two inside $J$ but only one by taking $\{m\}$ instead.
This is a finite control for (3), below first-failure order.

## 4. Application with the same diamond tests

Use the Ramsey-order assumptions and notation of
[LocalPriceTransfer §4](LocalPriceTransfer.md#4-the-diamond-tests-in-one-graph).
In particular $\lambda=\epsilon/1000$, $k=\lfloor C^\lambda\rfloor$,
$b=4k$, $a=\lceil C^{40\lambda}\rceil$, $E_Q\le C^{1+3\lambda}$,
$|Q|\le C^{1-\epsilon/2}$, and the mixed payment before $Q$ is at
most $C^{1-\epsilon}$. Set $A=\lceil C^{100\lambda}\rceil$.
Use $P_0$ exactly the points above degree $a$, and take $H_i$
by removing points above degree $A$ from each $T_i-Q$. The two
cutoffs serve different purposes.

The total initial helper loss from this trimming is at most
$2E_Q/A$. By [RankLoss](RankLoss.md) the original deficits are
$O(\sqrt{kC\log C})$ each. Thus
$$
 \sum f_i\le k\big(O(\sqrt{kC\log C})+C^{1-\epsilon}\big)
                   +|Q|+2E_Q/A=O(C^{1-97\lambda}).
$$
The seed construction spends $O(C^{1-56\lambda})$ additional
exclusions and leaves every $r_i(W_i)\ge C-O(C^{1-56\lambda})$.
Since $|P_0|\le 2E_Q/a$, $|Q\cup P\cup Z|\le C^{1-30\lambda}$
eventually. Hence the very same [UnrestrictedLoads](UnrestrictedLoads.md)
argument and seven-index exclusion in LocalPriceTransfer §4 apply.
For almost every recipient point all the indicated diamond requests
can use (2) and the joint assignments in **every** helper. No
artificial high-tip loss appears. In a helper outside the requested
indices all images are actual contacts from source-only conflicts.

In §3 each request has at most $ba(1+A)$ neighbours in the
separation graph on a disjoint list, since $J\subseteq H_i$.
Thus from $m$ disjoint reoptimized tight requests outside $J$
of size at most $b/2$ at least
$\lceil m/(1+ba(1+A))\rceil-|J\cap N_D(W)|$ switch in all
combinations. This bound can be vacuous. The original record
packing does not itself supply enough separated tight requests
to exceed the remaining seed cost. This is a conditional
exchange theorem, with no order gain or new Lean endpoint.

[Checks](seeded_helpers.py) test the increasing score, exact prices,
joint Hall inequalities and simultaneous returns with frozen cliques.
