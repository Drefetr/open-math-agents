# Sharing the same compulsory omission across source sets

[ExchangeProduct](ExchangeProduct.md) handles a single source at a time.
Here all sources use the **same prescribed maximum** $R$. If several
force the omission of $r\in R$, they can pay for that omission just
once. We prove a simultaneous return test and a consequence at Ramsey
order. In the dispersed case almost every $r$ requires polynomially
many other tips in $R$ and logarithmically many per typical request.
The test also allows deleting request points to clear many conflicts
together.

There are two concentration alternatives. They concern contacts into
$R$ and contacts between sources. Neither is assumed away in the
Ramsey-order statement.

## 1. The joint test

Freeze the bare edges and triangles of a four-clique-free graph of
safe rank $C$. Take disjoint safe $R,T_1,\ldots,T_k$ with $|R|=C$,
$|T_i|=C-d_i$. Write $c(Y)$ for the fewest omissions from $R$
admitting $Y$ safely, and set
$$
 h_i=\max_{Y\subseteq T_i}(c(Y)-|Y|-d_i)_+,\qquad
 D=\sum_i(h_i+d_i).
$$
A blocker of $r\in R$ on $T_i$ is a bare neighbour singleton or
a pair making a triangle with $r$. Allow any prescribed subpool
$U_i\subseteq T_i$ for choosing blockers.

For each $r$ try **any** set $I$ of at least two indices and one
blocker $B_i\subseteq U_i$ per index in $I$. Write $B=\bigcup B_i$.
Let $F_i$ consist of every point in $R$ with a blocker contained
in $B_i$. Thus $r\in F_i$. Set $F=\bigcup F_i$ and
$$
                    g=\sum_i |F_i|-|F|\ge |I|-1.
$$
In this definition sum over $I$ only. Form a list of triples
$$
 \{x,y,z\},\qquad x\in B_i,\quad y\in B_j,\quad i\ne j,\quad
 z\in R-F,\quad xyz\text{ a triangle}.
$$
Let $\tau$ be its transversal number, permitting both request points
and tips. Call $r$ profitable if **some** such test has
$\tau<|I|-1$. For one test alone the stronger threshold $\tau<g$
can be used if the extra savings are accounted for as below.

Let $P$ be the set of profitable points. For a request point $x$
write $a_x=|N(x)\cap R|$ and define
$$
             E_*=\sum_{i<j}\sum_{xy\in G[U_i,U_j]} a_x a_y .
$$
Then
$$
 \boxed{\qquad |P|\le D+\sqrt{2D E_*}.\qquad}                    \tag{1}
$$
The result is uniform in the chosen subsets and blockers, including
choices made after inspecting the graph. It requires no price bound
on mixed selections.

**Proof.** Fix one successful test per profitable point. Join tests
if a request point in one sees a request point of the other in
a different source. A given $x$ occurs in at most $a_x$ tests,
so the graph has at most $E_*$ edges.

Take an independent family of tests. In each source combine all
requests into $Y_i$ and find an actual minimum omission set $O_i$
in $R$ admitting $Y_i$. Each participating test at $r$ forces
$r\in O_i$ in every one of its sources. Hence
$$
 \left|\bigcup_i O_i\right|
 \le\sum_i |Y_i|+D-\sum_{r}(|I_r|-1).
$$
Here only the saving on the distinct principal points is counted.
In fact one can credit the full sum of multiplicities minus one
over the union of the forced incidences $(i,z)$ from all tests,
counting a repeated incidence only once.

Keep $R-\bigcup O_i$ and all the $Y_i$, then delete a minimum
transversal for each test. The result is safe. Any remaining
conflict must use different sources. An adjacent cross pair can
only occur within one test, where both ends see $r$ and so cannot
be bare. A triangle on request points using different sources
would have to lie in one test as well, since the cross edges
connect its three vertices. This is impossible inside $N(r)$.
For a triangle with tip in $R$, a forced tip was deleted and
every other such triangle was listed. These arguments also cover
coinciding requests in one source.

The resulting size is at least
$C-D+\sum_r(|I_r|-1-\tau_r)$. Thus every independent family
has size at most $D$. Random ordering gives
$|P|^2\le D(|P|+2E_*)$, proving (1). If the order would exceed
$C$ under proposed upper bounds on the $h_i$, one of the actual
$Y_i$ violates its proposed bound.

## 2. What every surviving request costs

Fix $r\notin P$ with blockers on $m\ge2$ pools. None of these
blockers can be bare. Its point could see no other neighbour of
$r$, so a two-source test would have an empty list. Fix arbitrary
blocker pairs in these pools. Every sublist of size $j\ge2$ now
needs at least $j-1$ distinct additional tips. For $j=2$ this
forces a diamond with nonadjacent tips $r,z$ and a cross edge
between the two pairs. The tips cannot be adjacent by four-clique
exclusion. Any participating $z$ sees exactly one point of each
of the two pairs on that cross edge, since otherwise it too was
forced out by the pair.

There is a stronger multiscale charge. For each $z\in R-\{r\}$
let $n_z$ count indices on which it participates in at least one
such **two-source** diamond, with $z$ outside both forced sets.
Then for $0<p\le1$,
$$
             mp-1\le\sum_z\min(1,p^2 n_z^2/2).                    \tag{2}
$$
Indeed sample the indices independently at rate $p$ and recompute
the forced union on that sample. Each surviving tip needs two of
its indicated indices, and the expected number needed is at least
$mp-1$. In particular the argument does not freeze the larger
forced union from the full list.

Divide by $p^2$ and integrate from $1/m$ to one. Each right term
is at most $\sqrt{2}\,n_z$ after integration, by extending to
$(0,\infty)$ and splitting at $\sqrt{2}/n_z$ for positive $n_z$.
Consequently
$$
           \sum_z n_z\ge (m\log m-m+1)/\sqrt{2}.                  \tag{3}
$$
For sufficiently large $m$ all but at most $\sqrt m$ indices
participate with at least $(\log m)/5$ different additional tips.
Otherwise restrict to the low-count indices and apply (3) there.
The counts cannot increase on restriction because the two-source
tests are unchanged. This holds for every choice of blockers.
The exceptional indices may depend on that choice.

### Pair tests alone miss a joint gain

Index four sources by two-bit words. Give each source a pair
$x_i,y_i$ joined by an edge with common tip $r$ in the recipient.
Join the $x$ points across the first bit cut and tip every such
edge by one recipient point $z_1$ adjacent to all four $x$ points.
Do the same on the $y$ points for the second bit and $z_2$.
Add one private pendant recipient vertex to each source vertex.
There are no further edges. The recipient is independent and
maximum, since each source point costs its private leaf. The
source union is triangle-free and the host is four-clique-free.

For the tests at $r$ each source pair is its unique blocker in
that source. Every two sources differ in some bit, so their
transversal costs at least one. Any three differ in both bits
and have disjoint witness triples on the two layers, costing
two. But all four can be cleared by the same two tips, below the
required three. This is a control for the local test. The source
deficits are large and no contradiction with the cap follows.

## 3. Missing blockers cost contacts at every scale

Here is a screen for using (1) at a prescribed maximum. For one
source $T$ use
$$
 U=\{x\in T:a_x\le A\},\qquad
 L_T=\sum_{x\in T}a_x,\qquad A\ge4 .
$$
Let $m$ points of $R$ have no blocker on $U$. With $d=C-|T|$
and one-source payment $h$, put $w=(m-4(h+d))_+$. Then
$$
             w^2\log^2 A=O\big(C(Ad+L_T)\big).                     \tag{4}
$$
A bound on the **total** number of contacts suffices, with no
maximum degree condition on the original source.

Clean the recipient once as in [TriggerMerges](TriggerMerges.md).
Two disjoint remaining blockers of a point of $T$ are reserved per
step. The owners of $l$ steps force at least $2l$ omissions, hence
$l\le h+d$. Losing at most $4(h+d)$ points leaves just stars or
empty pair lists on the recipient for each source vertex, by
four-clique-freeness. Keep the surviving missing points, say $v$
of them. For $2\le t\le A$ put $U_t=\{x\in T:a_x\le t\}$.
On those $v$ points join pairs forming triangles with a member of
$U_t$. This is triangle-free by safety of $R$ and has at most
$Ct$ edges by the star property. Its independent sets can all
accompany $U_t$, so have size at most $d+|T-U_t|$.

For completeness, a triangle-free graph of maximum degree at most
$B\ge2$ has an independent set of size at least
$|V|\log_2(B)/(12B)$. Choose a uniform independent set and expose
everything outside one closed neighbourhood. If $j$ neighbours
are unblocked, there is one choice using the centre and $2^j$
choices without it. For $j\ge(\log_2 B)/2$ the expected number
of chosen neighbours is at least $j/3$. Otherwise $B$ times the
probability of the centre is at least $B/(1+\sqrt B)$, at least
$(\log_2 B)/6$. Sum over centres, charging each selected point
at most $2B$ times.

For $v>0$ discard vertices of degree greater than $4Ct/v$,
retaining at least half. The preceding bound yields
$$
             t(d+|T-U_t|)\ \ge\ c\,v^2\log(t)/C
$$
for an absolute $c>0$. Sum over dyadic $t$ through $A$.
The deficit term costs at most $2Ad$, and a point contributes
at most $2a_x$ to the remaining sum. This proves (4). The case
$v=0$ is immediate.

## 4. A Ramsey-order alternative

At a least failing cap, let $n>M(C)$ and prescribe any maximum
$R$. Fix $0<\epsilon<1/2$, $\lambda=\epsilon/10$ and
$k=\lfloor C^\lambda\rfloor$. Take $k$ successive intrinsic
maxima outside $R$ and all earlier choices. They are originally
safe. By [RankLoss](RankLoss.md) the deficits are
$O(\sqrt{kC\log C})$, since at most $kC$ points were deleted.
Use $\eta=\min(\epsilon, (1-\lambda)/2)$.
Allowing for the logarithm, if all $h_i\le C^{1-\epsilon}$ then
$D=O(C^{1-\eta+\lambda}\sqrt{\log C})$.

Take $A=C^\lambda$. Either some payment exceeds the stated bound,
or one of the following holds.

* The average $L_{T_i}$ is greater than $C\log^{3/2} C$.
* The number of edges between distinct source sets exceeds
  $C^{1+3\lambda}$.
* For all but $o(C)$ points of $R$, there are blockers in
  $(1-o(1))k$ pools $U_i$, and **every** choice on those pools
  satisfies the simultaneous transversal test and (2)–(3).

Indeed outside the first two cases the mean missing fraction tends
to zero by (4) and Cauchy, using $Ad_i=o(C)$. Also
$E_*\le C^{1+5\lambda}$, so (1) is $o(C)$ since $\eta>6\lambda$.
Double counting the missing incidences gives the last alternative.
More generally the same conclusion holds for average
$o(C\log^2 C)$ and $D E_*=o(C^2)$.

In the last case almost every recipient point thus participates in
diamonds with at least $(1-o(1))k$ distinct other recipient tips,
and for every fixed choice almost all its request pairs each see
$\Omega(\log C)$ such tips on actual cross edges. Independently,
[ExchangeProduct](ExchangeProduct.md) applies to each low-payment
pair with any fixed exponent below $\eta$. The joint test uses
the original sets before any exchange truncation.

[Checks](shared_tips.py) test the common insertion, the transversal
and the dyadic screen. Neither concentration alternative is excluded
and the diamond requirement may hold. This is a sufficient method
to force a comparative payment, not a proof of an order gain.
