# Keeping only contacts that pay for the bank

[BankWiring](BankWiring.md) left every old edge of the exterior in place. This can prevent **every** useful bare placement, even after additional vertex payments. We give a different sufficient test. A site may have several possible subsets of its old contacts. Each subset certifies a return in every required case, but the point returned can change with the case. A local load test resolves the choices simultaneously. We also price deleting sites when this test fails.

## 1. A conditional certificate before placing any edges

In a four-clique-free graph $G$ at safe cap $C$, open pivots $W$ and pay a further disjoint deletion $Y$. Write $H=G-(W\cup Y)$, let $U$ be the bank of representatives in $H$ and $B=V(H)-U$. The target is $c=C-j$ for $1\le j\le C$. Safety excludes triangles and edges without common neighbours. For the comparison below freeze those constraints in $H$, **not** in $H[B]$. A known tip in $U$ is allowed in the comparison.

Choose any triangle-free graph $Q$ on $U$. Erase all old edges on $U$ and install $Q$. At $u$ keep only a row $D_u\subseteq N_H(u)\cap B$ of old exterior contacts. Call a row passing at $S\subseteq B$ if $S$ contains neither an isolated vertex of $H[D_u]$ nor both ends of an edge of $H[D_u]$.

Require disjoint rows across edges of $Q$. Then every template edge is bare. A new four-clique using just one site would have required a triangle inside its old neighbourhood, impossible. A bare edge of $H[B]$ **as measured in $H$** cannot acquire support. Thus the exterior part of any safe output selection is frozen-safe, even if deleting contacts made more edges bare. Each selected site passes. This permits full link edges inside rows, including when their only support was the site itself.

Cover the frozen-safe selections of $B$ by cases $\mathcal S_i$, which may overlap. For each case supply:

* a region $P_i\subseteq B$ containing its selections, of frozen rank at most $c-d_i$, with $d_i\ge0$;
* an exemption set $E_i\subseteq U$ with $\alpha(Q[E_i])\le d_i$;
* for each $u\notin E_i$ a set $A_{iu}\subseteq P_i$ of possible returns. For every independent $J\subseteq U-E_i$ require
$$
                  \left|\bigcup_{u\in J} A_{iu}\right|\ge |J|.          \tag{1}
$$

A particularly simple way to supply the return sets is to use points in $P_i$ occurring in **no frozen forbidden clique contained in $P_i$**. For every nonexempt site require $A_{iu}$ to consist of points which must be absent whenever the site passes in this case. An isolated point of the site row is one such exclusion. A point also works when its row neighbour is forced present in the case. The sets $A_{iu}$ may depend on the proposed row. In that event impose (1) for all simultaneous proposals, or use fixed subsets. Sets of size one with different points for different sites automatically suffice.

More generally, allow $A_{iu}$ to depend on $S$ as well. Require (1) only for passing sites at $S$, with all candidate points absent, and require the union of the candidates for those passing sites to be jointly insertible into $S$ under the frozen tests. This version can use points on forbidden cliques and can be checked on the actual choices. A sufficient local rule for joint insertion is that all candidates come from a common set $A_i(S)$ jointly insertible into $S$.

**Proof of the cap bound.** For an output selection with exterior part $S$ take any covering case and let $I$ be its sites. By Hall's theorem $I-E_i$ injects into distinct available points of $P_i$ through the return sets. Returning them in the comparison gives
$$
                |S|+|I-E_i|\le c-d_i,\qquad |I\cap E_i|\le d_i.
$$
So the output has cap at most $c$. This also works after omitting any sites. The sets inserted here pay for the selected sites, and need not be safe with those sites. All site contacts must be fixed before seeing $S$.

At a least failure, with $n>M(C)$ and $M$ the triangle-free Ramsey order, this is a contradiction whenever
$$
                  |W|+|Y|+\#\{\text{omitted sites}\}<n-M(c).          \tag{2}
$$
A coarse case with rank at most $c-\alpha(Q)$ can exempt every site. At rank $c$ there are no exemptions. In particular this test can pay at zero slack on the bank-deleted exterior.

### A restriction on the nominal flexibility

In the simple rule the eligible points are genuinely free in the region. For a site $u$ and a fixed region a point in $A_{iu}$ need not be in its row when its absence follows separately from the case. Conversely if several sites can request the same free point, checking individual absence is insufficient. Condition (1) is the joint test. For example, if every site requests a single fixed point in the case, the fibres of that request map must be cliques of $Q$. A common request can thus serve at most two sites, which must be adjacent. If the common point must be in both rows this is itself prohibited by disjointness.

## 2. Choosing the contacts jointly

Use nonempty finite menus of rows at each site already certified for §1. Choose independent random proposals, with arbitrary distributions per site. For $uv\in E(Q)$ write
$$
     p_{uv}=\Pr(D_u\cap D_v\ne\varnothing),\qquad
     \lambda=\max_u\sum_{v\in N_Q(u)} p_{uv}.
$$
Then:

1. If $\lambda\le 1/8$, no site need be omitted.
2. For any $Z\subseteq U$ and orientation of $Q-Z$, a sufficient bound on omitted sites is
$$
 |Z|+\left\lfloor\sum_{u\notin Z}
   \mathbb E_{D_u}\left[1-\prod_{u\to v}
            (1-\Pr_{D_v}(D_v\cap D_u\ne\varnothing))\right]\right\rfloor .       \tag{3}
$$
One can instead omit $Z$ and apply the first test on the rest.

For the first assertion the bad events share variables only on incident edges. Give an event of probability $p$ weight $2p$. Neighbour weights sum to at most $4\lambda\le1/2$, so the product of their complementary weights is at least $1/2$. The elementary local lemma applies: induct on the size of a conditioning list of absent events. Drop neighbours in the numerator using independence from the remaining events, and bound the conditional probability of avoiding the dropped neighbours below by the product using shorter lists. This bounds each conditional bad probability by its weight and gives positive probability of no collisions. For (3) omit the tail of each colliding edge. Conditioning on its row makes misses at the different heads independent. The sum is exactly the expected number of distinct additional omissions. Take an outcome at or below the mean.

The simpler bound $p_{uv}\le\sum_{x\in B}\Pr(x\in D_u)\Pr(x\in D_v)$ also suffices in the first assertion. These prices ignore all unused portions of original neighbourhoods. Neither requires placing the template away from every distance-two pair of the original graph.

## 3. A fractional test before choosing the placement

There is a stronger option for singleton rows. Use a fixed $m$-vertex template $Q$, $m=|U|$, but choose its placement **after** resolving the contacts. Let $s=\alpha(Q)$. In each case of §1 fix any set $F_i\subseteq P_i$ of free points, meaning points lying in no forbidden clique contained in $P_i$ under the frozen tests. Only cases with $0\le d_i<s$ matter.

Choose a fractional matching from $U$ to $B$ using old contacts only, saturating $U$. Let $z_x\le1$ be the load at $x\in B$. Write $i_k$ for the number of independent $k$-sets in $Q$ and $e_k$ for the elementary symmetric polynomial of degree $k$. The following number of omitted sites suffices:
$$
 \left\lfloor
   \sum_{i:d_i<s}
    \frac{i_{d_i+1}}{\binom m{d_i+1}}\,
      e_{d_i+1}\big((z_x)_{x\in B-F_i}\big)
 \right\rfloor .                                                   \tag{4}
$$
In particular a sum below one costs nothing. All terms share the same fractional matching. One may use the coarser $(\sum_{x\notin F_i}z_x)^k/k!$ for $e_k$. Unlike a prescribed assignment of exemptions, a case needs control only of independent sets of its own critical size. At any least failure with $n-M(c)>|W|+|Y|$, every fractional matching must have sum at least $n-M(c)-|W|-|Y|$.

**Rounding.** In the bipartite support of strictly fractional entries, move alternately up and down along an even cycle to the first boundary in either direction. Randomize between the two ends to preserve the mean. If the support has no cycle take a path between two leaves of a nontrivial tree. The leaves are on the $B$ side since all $U$ degrees in the fractional matching sum to one. Their loads are strictly fractional. The same move preserves all internal loads, and the two end loads change oppositely. No other loads change. In both moves at least one entry becomes integral. On each path the product of the loads on any fixed point subset is concave along the move: at most two factors vary, and when both vary the quadratic coefficient is nonpositive. Thus the expected product never increases. At the integral end this proves that the chance all points of a given subset are used is at most the product of their original loads.

Install the resulting distinct singleton contacts and independently permute the template uniformly. In case $i$ exempt the sites whose contacts are outside $F_i$. For $k=d_i+1$ each $k$-subset of occupied outside points corresponds to $k$ distinct sites. Its chance, conditional on occupation and the matching, of becoming independent is $i_k/\binom mk$. Hence (4) before rounding down bounds the expected number of offending independent sets across the cases. Delete one site per such set, sharing deletions whenever possible. Every surviving case has exemption independence at most $d_i$. Each remaining nonexempt site returns its distinct free point, so §1 applies. The argument also derandomizes by never increasing the polynomial sum during matching rounding and then using conditional expectation for the permutation.

**Exact singleton version.** Here one can take just the inclusion-maximal intrinsically safe sets $P_i$ of $H[B]$, with $F_i=P_i$, $d_i=c-|P_i|$, assuming all $d_i\ge0$. Use intrinsic tests on $H[B]$ throughout this version: singleton rows restore no supports there. For a fixed injective assignment and placement the output cap is exactly
$$
       \max_i \big(|P_i|+\alpha(Q[E_i])\big),\qquad
       E_i=\{u:\text{the contact of }u\text{ lies outside }P_i\}.
$$
Indeed any exterior selection extends to such a $P_i$ in the base, and every selected nonexempt site costs a different point of $P_i$. Conversely all of $P_i$ and an independent subset of its exempt sites coexist. This specializes [RowRank](RowRank.md) to injective contacts. Formula (4) can be used on these cases as well. It gives a sufficient simultaneous rounding bound, not an equivalence for fractional assignments.

## 4. A separation even after paying for common neighbours

Use $p$ cycles of length $10h$, $h\ge2$, with a pivot per cycle. On each cycle let $U_i$ consist of positions $0,5,\ldots,10h-5$, and let $V_i=U_i+2$. Use $U,V$ for the respective unions. Join each pivot to all of its $U_i$. Let $Q$ be any triangle-free graph of order $2hp$ and independence $s<p/2$. For instance take $p=h^2$ for large $h$ and truncate a Ramsey extremizer as in [BankWiring §3](BankWiring.md#3-full-row-clashes-and-a-tight-exterior-after-deleting-the-bank). Add $hp-p+s$ independent extra points each seeing every pivot and all of $V$.

Join **every** even member of $U$ to every odd member of $V$ and every odd member of $U$ to every even member of $V$. There are no other edges. The resulting graph is triangle-free: the added cycle-to-cycle edges respect parity, the representatives are independent and the neighbours of an extra point are independent. The two parity selections of all cycle points attain the cap $C=5hp$. Indeed with no extra point a cycle gives at most $5h$ points, and selecting its pivot limits it to $4h$ plus the pivot. With any extra point the pivots and $V$ are absent, leaving at most $4hp$ cycle points. This gives at most $C-p+s$.

**Failure of retaining old contacts.** After opening all pivots, even allow fewer than $p-2s$ further vertex deletions anywhere. Two surviving representatives of the same parity have $hp$ common neighbours before these further deletions, so they cannot receive a bare edge. Any installation of bare edges on the surviving bank leaves the two residual parity selections independent. To get both down to $C-p+s$ would require at least $2(p-s)$ deleted cycle points. Thus no such installation works. In fact the same argument excludes arbitrary edges added within the bank under this payment: same-parity edges have a surviving common tip, and a triangle on three same-parity representatives would give a four-clique with such a tip. Consequently each residual parity set is safe even with supported additions in a four-clique-free output. The argument assumes that outside the vertex deletion all old contacts are retained.

**A working installation.** Keep at site $u$ only the contact to its cycle successor $u+1$. All rows are disjoint. Install $Q$ in any order. Set $c=C-p+s$. The following two cases prove the cap bound.

* Without an extra point the region outside $U$ consists of the cycles minus $U$, of rank $4hp\le c-s$. Exempt all sites.
* With an extra point, $V$ is absent. Use the region comprising the extra points and the cycles minus $U\cup V$. Its rank is exactly $c$, since deleting positions $0,2$ in every five leaves one isolate and one edge. Each successor $u+1$ is precisely such an isolate, forbidden to the exterior when its site is selected. Take it as the private return. No exemption is needed.

Thus the exact output cap is $c$, attained outside the bank. The order cost is only $p$. Even deleting the entire bank would leave no slack for a disjoint replacement at this target. Deletion alone anywhere costs at least $2(p-s)>p$ by the two parity maxima. This is a comparison at a common drop on a control below first-failure order. The full menus at an actual least failure remain unproved.

[Checks](bank_trimming.py) exercise the conditional returns, the two collision prices and the dense common-neighbour control.
