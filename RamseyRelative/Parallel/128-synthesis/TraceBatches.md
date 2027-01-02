# Recovering sites from densely connected traces

For any fixed $\delta\in(0,1)$ we can install $\lfloor u^{2-\delta}\rfloor$ sites under a **linear** external degree bound for disjoint traces. All internal edges of individual traces are free. In fact the theorem uses only an average over each trace, allows overlaps and has no bound on the number of traces. It supplies an alternative to [SitePruning](SitePruning.md) when the desired order is polynomially below the Ramsey scale.

## 1. A finite criterion

Let $H$ be four-clique-free at safe cap $c$, with safety excluding bare edges and triangles. Use indexed sets $A_i$ of size $u$ inducing triangle-free graphs. Let $F$ be a triangle-free graph on $m$ sites, with independence $s$ and maximum degree $g\le s$. Suppose for every safe $T$ of deficit $d=c-|T|<s$,
$$
                      |A_i-T|\le d+h\quad\text{for some }i,                 \tag{1}
$$
where $h\ge0$ is integral. It suffices to check maximal selections by extending $T$ and charging the added points against its deficit.

Count ordered adjacent pairs from $A_i$ to $A_k$ by $e_{ik}$. Define
$$
 W_i=\sum_{k\ne i} e_{ik}+g\sum_k |A_i\cap A_k|.
$$
The second sum includes $k=i$. Take $t\ge1$, $L=t(t+1)/2\le u$, $s+h\le u$, and $b_j=j+h-1$. A sufficient condition for installing all sites with bare contacts at cap $c$ is
$$
 \boxed{\displaystyle
 \frac{4L^2}{u^2}\max_i W_i+
 \sum_{j=1}^s {m-1\choose j-1}{u\choose b_j}
       \left[2{L\choose t}(b_j/u)^t\right]^j\le\frac14 .}                  \tag{2}
$$
An empty family needs only the disjoint site graph under (1).

Independently for every pair $(v,i)$ of a site and a trace, sample a uniform $L$-subset of $A_i$ and choose any deterministic independent $t$-subset of the sample. Such a subset exists by induction. A vertex of degree at least $t$ has independent neighbours. Otherwise removing its closed neighbourhood leaves at least $L-t$ points to find $t-1$ more. Each point occurs with probability at most $L/u$, and the probability the entire choice lies in a prescribed $b$-subset is at most $\binom Lt(b/u)^t$ by sampling without replacement and taking a union over positions.

Avoid the following events.

* At one site two distinct traces supply an adjacent pair. For each pair of variables the probability is at most $e_{ik}(L/u)^2$.
* On adjacent sites the two indicated choices share a point. The probability is at most $|A_i\cap A_k|(L/u)^2$.
* On a fixed independent set of $j$ sites all choices for one trace lie in a particular $b_j$-subset. The probability is at most $[\binom Lt(b_j/u)^t]^j$.

Give each event weight its probability bound times $2^l$ for $l$ variables read, ignoring impossible events. By (2) the sum at each variable is at most $1/4$. The product of one minus the weights over the neighbours of an event is therefore at least $(3/4)^l$, grouping by shared variables and allowing repeated factors. This proves simultaneous avoidance by the local lemma. Explicitly, induct on the number of other events conditioned absent to bound each conditional probability by its weight. In the numerator drop the neighbouring conditions and use independence from all nonneighbours jointly. In the denominator expose the dropped conditions successively, using the induction bound. The resulting positive avoidance probabilities justify every conditioning.

Join each site to the union of its choices. No triangle uses a new edge by the first two tests and independence within each choice. Thus the host retains exactly its supports. Every independent $j$-set of sites hits at least $j+h$ points of **every** trace by the last test. Over a compatible $T$ all these points must be absent, so (1) gives $j\le d$ whenever $d<s$. Larger deficits pay automatically.

## 2. A linear range and the obstruction to recovery

Fix $\delta\in(0,1)$ and fixed $h$. For large $u$ and $m=\lfloor u^{2-\delta}\rfloor$, take $F$ with $s=O(\sqrt{m\log m})\le u^{1-\delta/3}$ by [Ramsey growth](RankLoss.md). Take $t$ constant with $\delta t/3>h+6$. Since $b_j\le(h+1)u^{1-\delta/3}$ and $b_j\le(h+1)j$, the sum in (2) is bounded by
$$
 \sum_{j\ge1}\left[2\binom Lt(h+1)^t u^{3+h-\delta t/3}\right]^j=o(1).
$$
Thus $\max_i W_i\le\epsilon u^2$ suffices for a fixed $\epsilon>0$ depending only on $\delta,h$. With disjoint traces, this allows average degree into the other traces up to $\epsilon u/2$ on each trace. Even the average bound is needed only on chosen representatives. The conclusion is uniform in the list length.

**First failure.** At the least failing cap $C$, take order $N=L(C)>M(C)$ maximal and minimize marks there. Use any four-clique-free $H$ of order $N-p$, with fewer marks and cap $c\le C$. Its bare site allowance is at most $E=p-1$ for $c=C$, or $E=M(c)-N+p$ for $c<C$, by mark minimality or smaller-cap comparison. After deleting $k$ points use $E+k$ as an upper bound. Fix $P\ge1$ with $E+2P<m$.

For every maximal safe selection of deficit below $s$ take its trace on one common region, assuming these traces have size at least $2u$. The whole host works for $c\ge 2u+s$. Pack the traces maximally at pairwise symmetric difference greater than $h$. From each packed trace choose **any** $2u$ points $B_i$. For $x$ put $f(x)=|\{i:x\in B_i\}|$.

After any preliminary deletion of at most $P$ vertices there is a sequence of $P$ more distinct points $x$ with the following property at the moment each is removed. Discard lists with fewer than $u$ surviving members and select any $u$ survivors $A_i$ per remaining list. Some live $i$ and $x\in A_i$ satisfy
$$
              \sum_{k\ne i}|N_H(x)\cap A_k|+g\,|\{k:x\in A_k\}|>
                     \epsilon u.                                         \tag{3}
$$
The choices of survivors can change arbitrarily between steps. Indeed every intrinsically safe remaining $T$ of deficit below $s$ extends in the original host to a maximal safe selection by adding at most $d$ points. The packing supplies $B_i$ missing at most $d+h$ points from $T$ in the sense $|B_i-T|\le d+h$. This list stays live since $s+h\le u$. Hence (1) holds. Failure of recovery forces some $W_i>\epsilon u^2$, and averaging gives (3). The order bill stays strictly below $m$ throughout.

In particular for disjoint representatives the procedure records **$\Omega(Pu)$ distinct physical edges between different lists**, since $g=o(u)$ and an edge cannot be recorded after either endpoint is deleted. This is a factor of order $u^2/P$ over the previous $P^2/u$ edge count in the common range, without its maximum-degree guarantee. For multiplicity at most $D$ with $gD\le\epsilon u/2$ the count is at least $\epsilon Pu/(2D)$. In general the same sequence satisfies
$$
       \sum_{x\ {\rm removed}} g f(x)
         +\sum_{xy\ {\rm recorded}} f(y)>\epsilon Pu,
$$
orienting each distinct recorded edge from the point currently removed to a surviving neighbour in another list. Only the $P$ further removals are counted. This explicitly separates repeated ownership from physical cross contacts.

## 3. Scope and separation

For two shores of $K_{u,u}$ at cap $u$ the two disjoint traces cover all shallow selections with $h=0$. No independent contact set hits both maxima, so not even one bare site is possible. This gives a linear upper obstruction to universal degree guarantees. It is below first-failure order.

For a separation in the other direction use the [path switch host](SitePruning.md#3-separation-on-an-actual-host) with the following triangle-free base $B$. For a sufficiently small fixed $\beta>0$ it has $n'\sim n=u^4$ vertices, maximum degree at most $2\beta u$, and every subset of size $k\ge K n\log u/u$ spans at least $\beta u k^2/(8n)$ edges, with $K$ a sufficiently large fixed constant.

To see existence start with independent edge probability $\beta u/n$. The degree bound holds with high probability by the binomial upper tail and a union over $n$ vertices. On a fixed $k$-set the edge mean is at least $\beta u k^2/(4n)$, so the lower tail failure probability is at most $\exp(-\beta u k^2/(32n))$. Sum against $(en/k)^k$ for $K>100/\beta$. Expected triangle count is $O(u^3)$, so with high probability deleting one vertex per triangle costs $o(n)$ by Markov. All the surviving subset estimates persist.

The labels are $u$ disjoint copies of $B$, with one column per base vertex. They are disjoint $u$-sets satisfying (1) with $h=0$ in the actual host. Taking $2\beta<\epsilon/2$ proves recovery of $m$ sites. However any choice of $v$ labels per column with $v\ge 2K n\log u/n'$ selects at least $n'v/u$ labels in one copy. Its induced average degree is at least $\beta n'v/(4n)$. Thus for growing $u$ the maximum-degree hypothesis of SitePruning, which requires $O(v/\log v)$, fails for all such choices. Thinning to $O(\log u)$ points per column loses the polynomial scale in that test.

More strongly any single independent label pool meets some column in $O(\log u)$ points since $\alpha(B)\le K n\log u/u$. Dropping those points from the corresponding maximum permits every independent site set using only this pool. Hence at most $O(\log^2 u)$ sites can be installed through that pool by the elementary triangle-free degree and greedy bounds. The separation concerns the designated labels on a control below extremal order.

The remaining problem is to rule out (3) or turn its contacts into a different recovery in an actual first failure. [Finite checks](trace_batches.py) cover the sampling bound, simultaneous contacts, deletion charges and the finite criterion.
