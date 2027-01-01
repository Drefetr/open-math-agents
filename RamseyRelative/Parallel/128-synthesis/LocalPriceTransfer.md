# Simultaneous returns and local omission prices

[SharedOmissionChains](SharedOmissionChains.md) adds blockers one
tip at a time. Here we compare a whole safe request with a completion
in each of the other sources. This needs a **mixed** payment test
into the same prescribed maximum. A large mixed payment is a separate
outcome even if all single-source payments are small.

After a common exclusion the comparison has **zero additive error**
on polynomial-size requests. At equality it gives simultaneous
switches in the original graph. The only extra constraints in the
completion price involve high-degree tips of triangles entirely in
the sources.

## 1. Banks and prices

Freeze the bare edges and triangles of one four-clique-free graph of
safe rank $C$. Take disjoint safe sets $R,T_1,\ldots,T_k$ with
$|R|=C$. For a common exclusion $Q$ put $R_0=R-Q$, $H_i=T_i-Q$,
$X=\bigcup H_i$. For safe $Y$ outside a safe bank $A$, write
$c_A(Y)$ for the least omissions in $A$ permitting $Y$.
Use the single payment
$$
 h=\max_{Y\subseteq S\subseteq\bigcup T_i,\ S\ {\rm safe}}
          (c_R(Y)+|S-Y|-C)_+ .
$$
This includes the old tests with $S=T_i$. We need no comparison
in the opposite direction and no bound for other recipients.

Draw a graph $D$ on $X$ using the edges between different banks of
forbidden cliques **entirely in $X$**. In particular triangles with
recipient tips cost no edges here. Fix integers $a,b\ge1$ and put
$P_0=\{x:\deg_D(x)>a\}$. Requests avoid $P_0$. The helper $H=H_i$
retains all its points.

For every triangle $txy$ with $t\in H\cap P_0$ and $x,y$ in the
same other bank outside $P_0$, designate one of $x,y$ in advance.
For example, for each $t$ one may keep an independent set of its
link free of designations by choosing the other end wherever possible.
For a safe $Y\subseteq X-P_0$ define $\sigma_H(Y)$ as the minimum
size of $L\subseteq H$ such that

* $Y\cap H\subseteq L$ and $(H-L)\cup Y$ is safe,
* $t\in L$ whenever its designated endpoint is in $Y$.

Thus $\sigma$ counts requested members of $H$ once. If there are no
designations this is the exact completion price. Always
$$
 \sigma_H(Y)\le |Y\cap H|+|N_D(Y-H)\cap(H-Y)|\le a|Y|.
$$
Indeed every mixed conflict with a retained helper point sees a
request from outside the helper. Its edge to that point is drawn.

## 2. Common exclusions

For any fixed designations there are $P_0\subseteq P\subseteq X$
and $Z\subseteq R_0$ with
$$
 |P-P_0|+|Z|\le (b+2ab+2)(1+ba^2)
                 \sum_i (2(C-|H_i|)+h)                              \tag{1}
$$
such that for **every** safe $Y\subseteq X-P$ of size at most $b$
and every helper,
$$
 \boxed{\max\{|Y|,c_{R_0-Z}(Y)\}\le \sigma_H(Y).}                  \tag{2}
$$
Only the request domain shrinks on the source side. In particular
there is no charge of $|P_0|$ inside the sum in (1).

**Small certificates.** If the recipient price is at least $q$,
it is already at least $q$ on at most $2q$ recipient points.
Project forbidden cliques in the union onto the recipient. We need
a cover of singletons and pairs. Take a minimal induced subsystem
on vertices with cover number at least $q$. Its cover number is
exactly $q$ and removing any vertex preserves the independence
number $\alpha$. Hence the maximum independent sets have empty
intersection. Their union plus intersection in cardinality is at
least $2\alpha$. Indeed if the old union and intersection are $U,I$
and a new maximum is $J$, then $I\cup(J\cap U)$ is independent
by the pair condition, so $|I-J|\le|J-U|$. Induct from one set.
Thus the subsystem has order at least $2\alpha$, or at most $2q$.

**Combining requests.** Join disjoint requests if a drawn edge
connects them or if they share a neighbour of degree at most $a$
in $D$. On requests of size at most $b$ outside $P_0$ the maximum
degree is at most $ba^2$, by counting one-step and nonreturning
two-step walks. For any independent family and any feasible losses
$L_j$ in the same helper, we can use
$$
              (H-\bigcup_j L_j)\cup\bigcup_j Y_j                 \tag{3}
$$
safely. A forbidden clique on requests from several banks is
connected by its drawn edges if entirely on requests. If it uses a
retained helper point and requests from two tests, the requests must
be in one bank, else they are joined. That bank differs from the
helper by safety. The helper tip either joins the tests as a low-degree
neighbour or is omitted by a designation. This proves (3), also for
every subfamily. The union of losses respects the designations.

**Packing proof.** Start with $P=P_0,Z=\varnothing$. While (2)
fails, choose one request and helper, put the request in $P$, and
record its optimal loss. For a size violation record no certificate.
Otherwise put into $Z$ a fresh certificate for $\sigma_H(Y)+1$
omissions from the current recipient. The process terminates since
requests are nonempty. Group by helper and violation type and colour
the preceding interaction graph greedily within each group.

In one size colour (3) gains at least one point per request over
$|H|$, so there are at most $C-|H|$ requests. In one price colour
take $S$ equal to (3) and $Y$ the union of its requests. Disjoint
certificates give $c_R(Y)\ge\sum_j(|L_j|+1)$, while
$|S-Y|\ge |H|-\sum_j|L_j|$. Thus the colour has size at most
$C-|H|+h$. There are at most $1+ba^2$ colours of each type per
helper. This proves (1).

## 3. What can actually be returned

For any optimal $L$ in (2), every $U\subseteq Y$ can use just
$$
              L(U)=L\cap ((U\cap H)\cup N_D(U-H)).
$$
Indeed a conflict restored by putting back points of $L$ uses a
restored point and a request outside $H$. Those two are adjacent in
$D$. Designations also obey this rule. Therefore $|L(U)|$ dominates
both $|U|$ and $c_{R_0-Z}(U)$.

* Hall matches all requests into the **actual loss** $L$ by identity
  or drawn contact. Separately, take every recipient point forced
  out by a blocker in $Y$, choosing any one blocker per point.
  Match those points into $L$ via their chosen blockers. For a
  subfamily use $U$ equal to the union of its blockers. Its price
  is at least the number of points in that subfamily. These are
  two matchings into the same set, with no claim of disjoint images
  between them.
* For one helper take any independent family as in (3) with
  $|Y_j|\le b/2$ and $\sigma_H(Y_j)=|Y_j|$. The optimal losses
  are **pairwise disjoint**. Otherwise the union of two would
  contradict (2) for their combined request. Thus every subfamily
  gives a simultaneous equal-size exchange on $H$, with no bound
  on the total size. For requests outside $H$ these are disjoint
  genuine replacements. From any disjoint list of such tight
  requests one can take at least a $1/(1+ba^2)$ fraction.

The designation caveat is real. In a triangle $txy$ let $H=\{t\}$
and let $x,y$ be in a second bank. Separately both singletons can
keep $t$, together they cannot. Arbitrarily many disjoint edges
$xy$ sharing just the tip $t$ make its drawn degree unbounded.
One cannot ignore all high common neighbours in (3) while using
unrestricted individual completions.

## 4. The diamond tests in one graph

At a least failing cap and order above $M(C)$ take the successive
intrinsic maxima of [UnrestrictedLoads](UnrestrictedLoads.md)
outside a prescribed maximum $R$. Fix $0<\epsilon<1/2$ and take
$$
 \lambda=\epsilon/1000,\quad k=\lfloor C^\lambda\rfloor,\quad
 b=4k,\quad a=\lceil C^{40\lambda}\rceil .
$$
Suppose $h\le C^{1-\epsilon}$ and some $|Q|\le C^{1-\epsilon/2}$
has $E_Q\le C^{1+3\lambda}$ in the convention of that paper
(including recipient triangles). Otherwise there is a mixed payment
or robust density. By [RankLoss](RankLoss.md),
$C-|H_i|\le O(\sqrt{kC\log C})+|Q|=O(C^{1-\epsilon/2})$.
We have $|P_0|\le2E_Q/a$ and (1) is
$O(C^{1-\epsilon/2+123\lambda})$. Hence $Q'=Q\cup P\cup Z$
has size at most $C^{1-30\lambda}$ for large $C$.

Apply UnrestrictedLoads §5 with its payment exponent $40\lambda$
and deletion $Q'$. For all but $O(C^{1-\lambda})$ points
$r\in R-Q'$ discard at most five indices as there. Discard at
most two more where some blocker meets $Q'$. Indeed among three
such pairs each has at most one surviving end. Two could be taken
with no surviving cross edge, by triangle freeness of $N(r)$.
That contradicts the two-index test after $Q'$.

Choose any $m\ge2$ remaining indices and any blocker pair per
index. Their union $Y$ is safe inside $N(r)$. There are at least
$m-1$ distinct surviving extra tips outside the within-pair forced
sets by the transversal test. **All** these tips, $r$, and every
other surviving forced point match simultaneously into each helper's
optimal loss via arbitrary witnessing blockers. In a helper outside
the chosen indices these contacts come from source-only forbidden
cliques, even though the demands arose from recipient triangles.
If the loss is exactly $2m$, §3 supplies the simultaneous exchange
for separated such packages. If larger, at least $2m+1$ helper
points are charged, possibly including designated tips.

This separates an actual equal-size switch from an excess completion
cost. We have not shown enough tight packages exist, eliminated the
high-tip charges, or converted the mixed payment into an order gain.
No new numerical threshold or Lean result is claimed.
See [finite checks](local_price_transfer.py).
