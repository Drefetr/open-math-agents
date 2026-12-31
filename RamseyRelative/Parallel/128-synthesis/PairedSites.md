# Two sites can pay where one site cannot

[Exterior traces](ExteriorTraces.md) left a difficulty on large nonbipartite link components. With an exterior selection fixed, some link edges are already forbidden pairs. Adding sites that enforce those edges again can pay nothing.

Here two selected sites can exclude **opposite shores of a closed star**. Every maximum completion must meet the star. We arrange the exclusions simultaneously for every independent selection of at least two sites. This leaves a separate problem only on **exact maxima**, and only for the selection of one site. The construction uses bounded degree in the link, with no restriction on component order, girth or activation. Section 4 gives a version on a specified region of an otherwise unrestricted link.

## 1. Statement at maximum order

Let $H$ be four-clique-free of safe rank at most $c$, with bare edges and triangles forbidden. Work in a single remainder $H=G-Y$ of a maximum-order first failure at cap $C$. Use cap $c=C$ and bill $E=|Y|$, or $c=s(H)<C$ and $E=M(c)-|H|$ by smaller-cap comparison. In either case order gain above $E$ at cap $c$ is impossible. Set
$$
 N=N_H(x),\quad L=H[N],\quad O=V(H)-(N\cup\{x\}),\qquad
 d=c-\max_{S\ni x}|S|.
$$
Assume $E\le Ad$, $\Delta(L)\le D$, and $d$ sufficiently large. Fix arbitrary constants $A,R>0$ and a positive integer $b$. The constants below can depend on $A,R,D,b$.

For a safe exterior $U\subseteq O$ call $B\subseteq N$ a **blocking row for $U$** if adding one site on $B$ prevents it from accompanying every safe $c$-set with exterior exactly $U$. Equivalently each such set takes an isolate or both ends of an edge of $L[B]$. Use this definition only for exteriors actually attained at size $c$.

There is a constant $\gamma>0$ such that at least one of the following holds.

1. The inclusion-maximal selections of deficit below $d/4$ have at least $\exp(\gamma d)$ distinct restrictions to $O$.
2. The family of safe **$c$-sets** whose exteriors admit fewer than $d$ pairwise disjoint blocking rows of size at most $b$ has transversal number greater than $Rd$ in $H$.

The second family consists of all completions of the specified exteriors. Thus after **every** deletion of at most $Rd$ points, one of those original maxima avoids the deletion. This is avoidance in $H$, with no assertion of intrinsic safety after the further deletion. If $s(H)<c$ the second family is empty.

In alternative 2, for each such exterior take a maximal packing of its rows of size at most $b$. Their union has size below $bd$. **Every** row of at most $b$ points outside this union admits a compatible maximum with this very exterior. Furthermore there must be more than $Rd/(D+1)$ distinct such exteriors. One closed link star per exterior meets all its maximum completions, as proved next. The theorem has no exponential lower bound on the number of exteriors in alternative 2.

## 2. Conditional rank and the cost of a star

For $U\subseteq O$ safe, let $A_U$ consist of neighbours of $x$ individually safe to add to $U$. On $A_U$ put the graph $F_U$ of link edges whose endpoints have a common neighbour in $U$. Write $a_U=\alpha(F_U)$ and $j_U=c-|U|-a_U$. The completions avoiding $x$ are exactly the independent sets of $F_U$, by [the conditional rank calculation](ExteriorTraces.md#2-the-conditional-rank-calculation). In particular $j_U\ge0$.

If a maximal selection $T$ of deficit below $d/4$ has exterior $U$, it misses $x$ and
$$
                  |A_U|\ge |T\cap N|>3d/4 .
$$
Indeed $U$ can take $x$, so $|U|\le c-d-1$. If $v\in A_U$, every maximum independent set of $F_U$ meets $N_L[v]$. More generally if a completion avoids the closed link stars of $k$ pairwise nonadjacent available centres, it has size at most $a_U-k$ on the link. Add the $k$ centres simultaneously in $F_U$.

Crucially, a single site on a whole star need not exclude its points. Instead use one site with $v$ isolated in its row and a second with **every** point of $N_L(v)$ isolated in its row. This is locally possible because $L$ is triangle-free. Whenever both sites occur, their bare contacts exclude $N_L[v]$. No condition about which edges of the star are activated is required.

## 3. Simultaneous construction

Take $m=\lceil(A+R+1)d\rceil$ sites. We use a triangle-free template $Q$ of order $m$, bounded maximum degree $D_Q$, and independence number at most $\beta d$. Here $\beta>0$ will be chosen using only $D$. Such templates exist for all large $d$. On $2m$ points take random edges with probability $K/(2m)$ for a sufficiently large fixed $K$. The probability of an independent set of size $s=\lfloor\beta d\rfloor+1$ is at most $2^{2m}\exp(-K\binom{s}{2}/(2m))=o(1)$. Expected triangles are bounded in terms of $K$ and expected degree is at most $K$. With positive probability there are fewer than $m/2$ triangles and fewer than $m/2$ points of degree above $16K$, by Markov's inequality. Remove the high degrees, one point per remaining triangle and any surplus.

Choose independent fair bits for every site and every contact in $N$. Include contact $v$ in site $i$'s row exactly if its bit there is one and its bit at every neighbour of $i$ in $Q$ is zero. Adjacent sites have disjoint rows. The output is four-clique-free, the old bare edges remain bare, template edges are bare, and no other site supplies a tip to a site contact. Thus the old part of a safe selection is safe in $H$ and its sites are independent.

**All selections of at least two sites.** For each relevant exterior $U$ greedily choose $k=\lfloor \sigma d\rfloor$ centres in $A_U$ at pairwise link distance at least five, where $\sigma=1/(2(1+D)^4)$ works by the ball bound. Choose $\beta=\sigma/8$ before constructing $Q$. For any two nonadjacent sites, in a specified order, the star exclusion of Section 2 has probability at least $\rho>0$ at each centre, depending only on $D,D_Q$. Require the first site to take just the centre on the radius-two ball and the second just the open neighbours there. Set all competing bits on that ball to zero. The prescriptions agree even for common template neighbours. These trials are independent across the chosen centres.

For a fixed pair the probability of fewer than $\rho k/2$ successful stars is at most $\exp(-\rho k/8)$. Thus all pairs and all relevant exteriors simultaneously have at least this many successes with probability tending to one, if their exterior count is below $\exp(\gamma d)$ and $\gamma$ is sufficiently small. This covers every independent site selection of size between two and $\rho k/2$.

For a larger independent site selection $I$, greedily take a subset at mutual template distance at least three of size at least $|I|/(1+D_Q)^2$, and pair its points, dropping at most one. At any centre these pair trials use disjoint bits. The chance that all pairs fail there is at most $\exp(-\Omega(d))$, uniformly for $|I|>\rho k/2$. Different centres use disjoint bits too. The chance of missing at least half the centres is at most $2^k\exp(-\Omega(dk))$. This pays for the union bound over all $2^m$ choices and all the exterior patterns. At least $k/2>\beta d$ stars are excluded in this case. The two size ranges avoid requiring $\beta$ to be smaller than a probability that itself depends on $D_Q$.

Now suppose a safe output with old part $S$ and $|I|\ge2$ exceeds $c$. Its old deficit is below $\beta d$, so extend $S$ to a maximal $T$ in $H$ and use $U=T\cap O$. The link part of $S$ is contained in the completion from $T$, hence independent in $F_U$ even if $S$ omitted exterior tips. It avoids at least $|I|$ closed stars. Consequently
$$
                   |S|+|I|\le |U|+a_U\le c .
$$
This contradiction handles all such outputs, with no use of blocking rows so far.

**One site.** Only an old $c$-set can now cause excess. If its exterior admits $d$ disjoint blocking rows of size at most $b$, greedily keep at least $d/[b(1+D)^2]$ of them with disjoint closed neighbourhoods in $L$. Indeed a chosen row removes at most $b(1+D)^2$ disjoint candidates. For a fixed site, each retained row has a constant positive probability of being included in full with its external link neighbours absent from that site. Prescribe the corresponding bits at that site and its template neighbours. Every isolate of the blocking row remains isolated, and every internal edge is preserved. The trials are independent and failure of all of them has probability $\exp(-\Omega(d))$. Union bound over sites and exteriors, decreasing $\gamma$ if necessary. This holds simultaneously with the pair construction.

Every excess left now uses just one site and a $c$-set in alternative 2. If those sets have a transversal of size at most $Rd$, delete it from the installed graph. Induced deletion cannot create new safe sets. This gains at least $m-Rd>E$, proving the theorem.

## 4. A useful strengthening of the obstruction

The scale $d$ in the row packing test can be replaced by **any** fixed $\epsilon d$ with $\epsilon>0$, reducing $\gamma$ accordingly. For an exterior in the second family let $Z_U$ be the union of a maximal such packing, so $|Z_U|\le b\epsilon d$. Every $v\in A_U-Z_U$ can be omitted by some maximum completion, by using the singleton row. It must therefore have an activated neighbour in $F_U$. For bounded link degree this already forces linearly many disjoint activated edges outside $Z_U$ if $b\epsilon$ is small enough. At the same time every maximum completion needs at least $d+1$ deletions to allow insertion of $x$. Thus the local obstruction occurs on actual maxima and persists against every small row outside a small exceptional set.

**A bounded-degree region is enough.** Choose one fixed $W\subseteq N$ with $\Delta(L[W])\le D$. For each relevant exterior $U$ require at least $\delta d$ points $v\in W\cap A_U$ with
$$
                         N_{F_U}(v)\subseteq W
$$
for fixed $\delta>0$. Use only blocking rows contained in $W$ in the definition of alternative 2. The same theorem holds with $\gamma$ now also depending on $\delta$. Indeed use bits only on $W$ and take disjoint radius-two balls in $L[W]$ at $\lfloor\delta d/(2(1+D)^4)\rfloor$ of these points. Excluding the restricted closed star suffices because it contains the entire conditional closed neighbourhood in $F_U$. Centres nonadjacent in $L[W]$ are still independent in $F_U$. All trial isolation conditions need only be checked in $W$ since rows never leave it. This applies even when the eligible centres vary with the exterior. One restricted star still meets every maximum completion of its exterior.

In particular one can take $W$ to be all points of link degree at most $D$. If the eligibility condition fails for some exterior, at least $3d/4-\delta d$ available points either have link degree above $D$ or have an **activated** edge to such a point. The latter edges have actual tips in this same exterior. This alternative alone gives no recovery.

**Reserved rows.** Another sufficient condition replaces small rows altogether. Reserve one blocking row per template colour that works against every old $c$-set, with different colours using disjoint rows. These may be arbitrarily large. Give every site its colour's reserved row. Run the pair construction on contacts at link distance at least two from their union, provided each relevant exterior still supplies at least $\sigma' d$ centres with disjoint radius-two balls wholly inside this region. The proof uses $\beta<\sigma'/4$ and requires the rows for a colouring of the resulting template. Isolation is then preserved on both parts. This version needs no final payment.

## 5. The obstruction to bounded rows is real

Use a connected graph $D_0$ of $r$ disjoint odd cycles of common length $l\ge5$ joined successively by single bridges. Replace each vertex $i$ by a vertical pair $(i,0),(i,1)$ with its vertical edge. For each base edge join equal bits at its ends. This triangle-free graph is the link $L$ of $x$. Give each vertical edge $r+1$ private tips adjacent only to its ends. There are no further edges. Write $n=rl$.

Without $x$ take all tips and one endpoint of each vertical pair. Taking both ends loses the whole tip group. Thus $c=n(r+2)$ and all maxima avoiding $x$ have exactly this form. With $x$ present one can take all tips and an independent subset of $L$. Its maximum size on the link is $n-r$, since the selected base vertices must induce a bipartite graph, and removing one vertex per cycle suffices. Thus $d=r-1$. For $r\ge2$ every maximal selection of deficit below $d/4$ has the **same exterior**, all tips. Omitting one tip in a maximal set requires both endpoints, costing $r$ in rank. The conditional graph is a perfect matching with cover number $n$, and enforcing the remaining link edges loses a further $r$ points. The same connected nonbipartite component carries both losses.

For a row $B\subseteq N$ let $J$ be the base vertices with both vertical endpoints in $B$. Some old maximum can accompany the site exactly when $D_0[J]$ is bipartite. Necessity holds because one bit at each such pair must be chosen and equal adjacent bits would form a triangle at the site. Conversely use a proper bit assignment there and take the outside endpoint at every partially covered pair. Each selected point inside the row has its vertical mate in the row, so is not isolated. Consequently the smallest blocking row has size $2l$, unbounded even with link degree at most five.

Nevertheless this **entire family permits arbitrary fixed linear gains** for large $r$, uniformly in $l$. Use the reserved-row version. Take $\sigma'$ a sufficiently small absolute constant for link degree five and colour the bounded-degree template greedily. Reserve all vertical endpoints of a different whole odd cycle for each colour. Only a bounded number of cycles and their immediate neighbours need be avoided. The remaining cycles contain $\Omega(r)$ centres with disjoint radius-two balls away from all reserved rows, available for the unique exterior. The theorem installs more than $Ad$ sites. This control is below Ramsey order and even admits a cheap payment through a common exterior point. The reserved-row construction illustrates recovery with that exterior left intact.

[Checks](paired_sites.py) verify the local activation model, arbitrary partial row choices on a small control, and simultaneous star exclusion. The outstanding case includes high-degree links, exponential exterior diversity, and hard families of maxima that do not admit a common affordable payment or the reserved rows.
