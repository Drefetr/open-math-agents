# Independent sets for mixed conflicts in a four-clique-free graph

**Follow-up.** [Moving restorations](MovingBases.md) give a common sample with fixed disjoint blocker pools and a separate safe restoration for each cut.

This eliminates the sparse triangle remainder of [ConditionalCopies](ConditionalCopies.md). The argument is self-contained. In particular it does not use the external independence estimate of TwoScales. Section 4 applies the result to conditional recovery at maximum order.

## 1. A uniform lower bound on every conflict cover

Let $G$ be a four-clique-free graph of intrinsic safe rank at most $C$. Inside any $X$ of size $N\ge C^{1+\epsilon}$, for fixed $\epsilon>0$, take **any** set $E$ of host edges covering all original bare edges there (each such edge itself belongs to $E$). Let $T$ contain the original triangles in $X$ having no side in $E$. Write $d=N/C$ and $g=\log C/\log\log C$. For sufficiently large $C$,
$$
 \boxed{\qquad \frac{|E|}{Nd}+\frac{|T|}{Nd^2}\ \ge\ c_\epsilon g.\qquad}       \tag{1}
$$
All witnesses of bareness are evaluated in $G$. In particular, deleting $O(Nd)$ edges including the bare ones must leave $\Omega_\epsilon(Nd^2g)$ triangles. A set avoiding the two lists is safe in $G$, even when the induced graph on $X$ has additional bare edges.

We prove the more general assertion for lists of pairs and triples which are cliques of a common four-clique-free host. No completeness assumption on the lists is needed. If every set avoiding both lists has size at most $C$, (1) holds. Duplicate constraints may be dropped. The only role of the graph in the probabilistic proof is that each neighbourhood is triangle-free.

## 2. Growing a feasible set

Use positive weights on the remaining vertices, initially one. Zero weights mean discarded vertices. Keep a chosen set, initially empty, so adjoining any set avoiding the current constraints to it is feasible in the initial problem. Write
$$
 W=\sum_x w_x,\quad F=\sum_x w_x\log w_x,\quad
 P=\sum_{xy\in E}w_xw_y/d+\sum_{xyz\in T}w_xw_yw_z/d^2 .
$$
Here $E,T$ now denote the current lists. Weights stay at least one on their support. Before a step, if the sum of third-vertex weights on triples at a pair exceeds $d$, replace all those triples by that forbidden pair. This preserves the invariant and does not increase $P$. Repeat until every such sum is at most $d$. Drop all triples containing any forbidden pair.

For pivot $v$ let $A$ be its current pair neighbours, $a=\sum_{x\in A}w_x$ and $b=\sum_{vxy\in T}w_xw_y/d^2$. Use a pivot with
$$
                w_v\le\sqrt d,\qquad a/d+b\le k=\lceil16(1+P/N)\rceil.
$$
Whenever $W\ge N/2$ and $F\le N\log d/16$ such a pivot exists. The mass above $\sqrt d$ is at most $N/8$. The sum of $w_v(a/d+b)$ over all pivots is at most $3P$, so the mass violating the second condition is less than $N/4$.

Partition $A$ using the **host graph**. While a vertex in the remaining part has neighbour mass greater than $d$ there, remove its neighbourhood in that part as one class. Each such class is independent, since $A$ lies inside the host neighbourhood of $v$ and is triangle-free. There are $m\le k$ classes. The leftover part $B$ has maximum weighted degree at most $d$.

Remove the pivot in all outcomes. Use the following probabilities.

* With probability $1/2$ choose $v$, discard $A$ and turn every surviving opposite pair of a triple through $v$ into a forbidden pair.
* Otherwise skip $v$. With unconditional probability $1/4$ keep just $B$ in $A$ and multiply its weights by four. With unconditional probability $1/(4m)$ per removed class keep just that class in $A$ and multiply its weights by $4m$. When $m=0$ spend the unused quarter on discarding all of $A$.

Nothing outside $A\cup\{v\}$ changes weight. Constraints on discarded points are dropped, with the indicated conversion when choosing $v$. This proves the feasibility invariant by induction. In particular the selected vertices themselves are feasible.

**Conditional estimates.** Every weight other than the pivot's is preserved in expectation. Thus the expected change in $W$ is $-w_v$, and
$$
 \mathbb E[\Delta F]\le a\log(4k),\qquad
 \mathbb E[\Delta P]\le 3a+bd\le 4kd.                                  \tag{2}
$$
For entropy, a multiplier $1/q$ used with probability $q$ and zero otherwise costs $w\log(1/q)$ in expectation. For the second estimate drop the pivot terms and charge the new pairs by at most $bd$. Every old constraint meets $A$ in at most two vertices, since three would give a four-clique with $v$. Products meeting it once preserve their expectation. For two vertices inside, a positive increase is possible only for a host edge inside $B$. Its product increases in expectation by three times the old product. Each such edge $xy$ charges at most $3w_xw_y(1/d+d/d^2)$ counting both lists, by the pair conversion. The sum of $w_xw_y$ over these edges is at most $ad/2$. This proves (2). Further pair conversions only lower the cost.

## 3. Stopping and scale

Here are details ensuring that large random weights do not exhaust the vertex supply. It suffices to exclude sequences with
$$
 R=1+P_0/N=o(g).
$$
Indeed failure of a uniform positive constant in (1) supplies such a sequence, and initial conversions only reduce the cost. Attempt $s=\lceil8N/d\rceil$ steps. Freeze the whole process if
$$
 W<N/2,\qquad F>N\log d/16,\qquad\text{or}\qquad P>MN,
 \quad M=100e^{612}R .
$$
These are separate stopping conditions. Use the state after any conversions. Write $K=\lceil16(1+M)\rceil$. Before stopping, $k\le K$.

By (2), the conditional expected next $N+P$ is at most $(1+68d/N)(N+P)$. This also holds after freezing. Since $s\le9N/d$, the expected final $N+P$ is at most $e^{612}RN$. The probability of stopping for cost is at most $1/100$. The expected final $F$ is at most $9NK\log(4K)$, so the probability of stopping for entropy is $o(1)$ by $K=O(R)$, $R\log(2R)=o(\log C)$ and $\log d\ge\epsilon\log C$.

For the mass, add back the sum of weights of removed pivots at the times of their removal, including skipped pivots. The result is a martingale starting at $N$. Each increment has absolute value at most $5K^2d$, since $A$ has mass at most $Kd$ and the largest multiplier is $4K$. The final variance is at most $25sK^4d^2$ by orthogonality of increments. The total added back is at most $s\sqrt d=o(N)$. Stopping for low mass thus has probability $O(K^4d/N)=o(1)$, since $N/d=C$. All stopping estimates use the frozen final state.

With probability at least $0.9$ for large $C$ the full run is available. The expected number chosen is half the expected number of attempted active steps, by conditioning **before** each coin, and therefore exceeds $N/d=C$. This contradicts the rank bound. No independence of the stopping time and the coins is assumed.

**Checks on the scale.** Taking all edges as pairs gives $|E(G[X])|\ge c_\epsilon N^2 g/C$. In particular for $X=V(G)$ at $n\ge C^{1+\epsilon}$ the degree bound $C$ gives $n=O_\epsilon(C^2/g)$ without an external independence theorem. In the other direction, in a region of order $\Theta(C^2/\log C)$ after paying $O(Nd)$ pairs, (1) gives $\Omega(NC^2/(\log C\log\log C))$ surviving triangles. This is a statement about the full region after paying those pairs, not about every expanding subgraph of it.

## 4. One sample with simultaneous conditional witnesses

Fix $A_0>0$ and a region $W_0$ of size $N_0\ge C^{1+\epsilon}$ in the original graph. A uniform sample $I$ of $m=\lceil Cg^{A_0}\rceil$ points in this region satisfies, with probability tending to one,
$$
           \max_{S\ {\rm safe\ in}\ G}|S\cap I|
                   =O_{\epsilon,A_0}(C\log g/\sqrt g).                 \tag{3}
$$
We give the parameters of the [pair and triangle record procedure](ConditionalCopies.md#4-triangle-witnesses-or-a-sparse-triangle-remainder).

Start a phase on $X$ of size $n_0$, with empty auxiliary graph, and put $D=\lceil\kappa n_0\sqrt g/C\rceil$ for sufficiently small fixed $\kappa>0$. Until the region falls to at most half size, the procedure has either a bare degree at least $D$ or a collection of at least $2n_0D^2$ triangles of pair multiplicity at most $D$. Indeed otherwise take a maximal such bounded-multiplicity collection. Use as $E$ all saturated pairs and bare edges. There are at most $7n_0D$ of them. Every uncovered triangle is in the collection, giving fewer than $2n_0D^2$ triples. For current size $N>n_0/2$, the left side of (1) is at most
$$
              28DC/n_0+16D^2 C^2/n_0^2,
$$
contradicting (1) with exponent $\epsilon/2$ for small enough $\kappa$ and large $C$. The sizes used below exceed $C^{1+\epsilon/2}$ whenever the procedure needs this test.

Record choices for a safe subset of the sample as in ConditionalCopies. An auxiliary pair excludes its two ends together because a recorded point completes a triangle. On reaching half size reset the auxiliary graph and start another phase. Forgetting constraints is harmless for encoding. Stop at size at most $\delta N_0$ with $\delta=g^{-(A_0+2)}$. Each phase records at most $3n_0/D$ points and there are $O_{A_0}(\log g)$ phases. With fixed tie-breaking the union of the records determines the final region by replay. Thus the record size is bounded by $r=\lceil K_0 C\log g/\sqrt g\rceil$ for a fixed sufficiently large $K_0$.

For $q=\lceil(2A_0+6)r\rceil$, the probability that a safe subset of the sample has size at least $r+q$ is at most
$$
           \left(\sum_{i\le r}\binom mi\right)\binom mq(2\delta)^q .
$$
This is the record inclusion and conditional sampling bound from ConditionalCopies. The log of the first factor is at most $(A_0+1)r\log g$ for large $C$, and $\binom mq(2\delta)^q\le g^{-q}$ since $2e m\delta/q\le1/g$. This proves (3).

At order $L(C)$ take $l=\lfloor g^{A_0}/10\rfloor$. For every safe seed $P$ of size at most $l$ and every further avoided set of at most $lC$ points disjoint from it, the **same** sample forces $l$ safe selections $P\cup U_i$ avoiding those points, with pairwise disjoint $U_i$, satisfying
$$
 |P|+C-|P\cup U_i|<|I\cap U_i|\le O_{\epsilon,A_0}(C\log g/\sqrt g).
$$
Indeed clearing the seed and its external neighbourhood costs at most $l(C+1)$. Clearing earlier petals and avoided points still leaves more sample labels than the entire bill. Apply [the conditional copy test](ConditionalCopies.md#2-repeated-use-with-a-common-sample) with unit requests. Failure produces a larger graph by actual positive blow-up at unchanged cap. The statement is simultaneous in the choice of seed and avoidance, with the petals chosen afresh for each. It works in either expanding alternative, and even in smaller polynomial-size regions with the indicated exponent.

The remaining issue is to turn those simultaneous requests into a profitable recovery. Equation (3) does not provide disjoint assigned blockers for a sample larger than the base. No comparison theorem or new finite cap follows here. [Checks](mixed_conflicts.py) exercise the weight transitions, feasibility and replay calculations on finite inputs.
