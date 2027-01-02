# Wiring the recorded blocker points at unchanged exterior order

[ReservedTips](ReservedTips.md) gives repeated blockers on disjoint exterior points. We can use one point of each blocker as a site **already in the graph**. This gives a direct smaller-cap test, including when some selections avoid the entire bank. The distinction matters because a uniform estimate by the independence number of the template alone can be dominated by deleting the bank.

## 1. One output and its residual price

Use a four-clique-free graph $G$ of safe cap $C$. Safety excludes triangles and bare edges. Remove independent pivots $W$ of size $p$ and a disjoint payment $Y$, giving $H$. For a pivot its blockers are originally bare neighbours and pairs completing original triangles at it. We can ignore any blocker not contained in an intrinsically safe set of $H$.

Take a bank of blockers and designate a point per blocker. Write $U$ for the set of designated points. For example use one pivot per group in ReservedTips, and all the records from its successful rounds. Bare singletons and the opposite pairs are intrinsically safe in $G-W$ by their own supports. One can take singleton groups to use all the records. The construction below also permits extra representatives or shared designations.

Install a triangle-free graph $Q$ on $U$ with all its edges new and bare. Denote the result by $F$. The exact placement conditions are

* each template edge has endpoints at distance at least three in $H$,
* endpoints of every two-edge template path are nonadjacent in $H$.

These exclude new triangles with one and two new edges, respectively. Consequently the old supports in $H$ stay fixed and $F$ is four-clique-free. Write $s=\alpha(Q)$.

For each intrinsically safe $T$ of $H$ independent on the installed edges put $I=T\cap U$. Let $\tau(T-I)$ be the cover number of all original blocker records in $T-I$, where a record consists of its pivot and its one or two exterior points. The cover may use pivots or exterior points. None of the recorded bank blockers is left in these lists. Then
$$
        C-|T|\ \ge\ p-|I|-\tau(T-I).                               \tag{1}
$$
Indeed discard $I$ and the exterior cover points, and return all uncovered pivots. The remaining exterior was originally safe and independence eliminates every two-pivot conflict. As in [SharedBlockers](SharedBlockers.md), this cover price is a minimum bipartite matching number over projections of each record to its pivot and one exterior point. In particular $\tau$ counts shared contacts jointly.

For a target $1\le j\le C$, it suffices to check only $|T|>C-j$. A sufficient reduction test is that on every such $T$,
$$
               |I|+\tau(T-I)\le p-j.                               \tag{2}
$$
At a least failure, $p+|Y|<n-M(C-j)$ forces one actual selection violating (2). More precisely it forces $|I|\le s$ and $\tau(T-I)\ge p-j+1-|I|$. If $p-j+1>s$, a maximal disjoint family of remaining records has size at least $(p-j+1-s)/3$, since its union covers all remaining records. These are **new blockers avoiding every representative**, on the same selection. The opposite edges of triangular blockers have surviving tips in $H$, which need not be distinct.

### The exact test when the residual price is too large

Keep the same installation. For each $S$ outside $U$ safe with supports frozen in $H$, take all individually insertible $v\in U$ in $H$ against $S$. Among them let $k_Q(S)$ be the largest size of a set avoiding the following constraints:

* template edges, old bare pairs and old pairs tipped by $S$,
* old triangles entirely inside the set.

Then
$$
            s(F)=\max_S\{|S|+k_Q(S)\}.                              \tag{3}
$$
Here $s(F)$ denotes intrinsic safe rank. This follows by splitting the forbidden sets by the number of points in $U$. Use $H$, **including** the points of $U$, for all old support tests. One need only inspect $|S|>C-j-s$ to decide the upper bound $C-j$. For example it suffices there that the available template subgraph have independence at most $C-j-|S|$. The placement is fixed throughout.

If instead one proves $s(H-U)\le C-j-s$, deleting $U$ and putting back a disjoint copy of $Q$ already pays. Likewise a uniform bound $\tau(S)\le p-j-s$ on all intrinsic selections of $H-U$ gives that deletion by the exchange argument. The useful range of (3) is where availability depends on $S$. Section 3 gives an exact separation.

## 2. Placing a sparse Ramsey graph on the actual records

Put $m=|U|$, let $D_1$ be the maximum degree of $H[U]$, and $D_2$ the maximum number of other representatives at distance at most two in $H$ from a representative. For a template of maximum degree $g$ a sufficient condition for placement is
$$
                    m> 2gD_2+2g(g-1)D_1+g^2 .                     \tag{4}
$$
Minimize the total number of violations of the two types, counting a length-two endpoint pair once. At a violating endpoint $v$ swap its image with that of $w$. Exclude the at most $g^2$ positions at positive template distance at most two from $v$. A new first-type violation at $v$ or $w$ excludes at most $2gD_2$ positions by counting neighbours of $v$ or neighbours of preimages of points close to the old image of $v$. For the second type the same two counts on the graph of two-step pairs cost at most $2g(g-1)D_1$. These lists include the unchanged choice $w=v$ due to the original violation. A remaining swap strictly improves the placement. This argument also gives an algorithm.

If $D_1=0$, discard the second type entirely and replace (4) by $m>2gD_2+g$. This is useful even when every pair of full pivot rows would clash.

For singleton groups in ReservedTips, $p=\Theta(C/\log C)$ and $m=\Theta(C^{5/4}/\log^6 C)$ by taking one point per certificate. Write $r=m/p$, which tends to infinity. For any fixed $\epsilon>0$ we can take $s\le\epsilon p$ with $g=O_\epsilon(r\log r)$. Indeed take disjoint copies of a triangle-free Ramsey extremizer at independence $t=\lceil K r\log r\rceil$ and truncate the last copy. By [Ramsey growth](RankLoss.md) independence is at most $t(m/M(t)+1)\le\epsilon p$ for large enough fixed $K$ and sufficiently large $C$, since $t=o(p)$. The degree is at most $t$. Thus
$$
             D_2=o(p/\log r),\qquad D_1=o(p/(r\log^2 r))
$$
suffice. At $j=\lfloor p/2\rfloor$, $\epsilon=1/8$ and $Y=\varnothing$, the actual order then forces at least $p/8$ disjoint fresh records by (1). This is a dichotomy for the chosen representatives. We have no universal bound on $D_1,D_2$, and the bank alone need not exhaust the blockers.

## 3. Full row clashes and a tight exterior after deleting the bank

Here is a family where the exact conditional test works, deleting the bank leaves no independent repayment capacity at the target, and deleting just as many vertices anywhere cannot achieve the drop.

Take $h$ large, $p=h^2$ pivots indexed by ordered pairs $(i,j)$ in $[h]^2$. Give each pivot a private cycle of length $10h$ with positions starting at zero. In each cycle take
$$
          U_i^*=\{0,5,10,\ldots,10h-5\},\qquad V_i^*=U_i^*+2
$$
using the cycle's own index for the subscript. Write $U,V$ for the respective unions. Join each pivot to its entire $U_i^*$. These are bare blockers with disjoint representatives. Put $m=2hp$. Choose a triangle-free Ramsey graph $Q$ on $m$ points with independence $s=O(\sqrt{m\log m})=o(p)$ by truncating a Ramsey extremizer. Add $hp-p+s$ mutually nonadjacent extra vertices, each seeing all pivots and all of $V$, with no other neighbours.

Create the following obstructions to joining full rows. For each unordered pair of row indices $\{i,k\}$, allowing $i=k$, choose a distinct odd vertex of $V$ as a common neighbour. There are $hp$ such vertices. Join it to position $10(k-1)$ in every cycle $(i,j)$ and position $10(i-1)$ in every cycle $(k,j)$. Each positive representative (position divisible by ten) belongs to just one such list. These additions run from odd to even cycle positions. The resulting graph is triangle-free: cycle edges and these additions respect parity, pivots see independent representatives, and the neighbours of any extra vertex are independent.

The original cap is $C=5hp$. Both parity classes of the cycles attain it. With no extra vertex selected, using a pivot makes its cycle contribute at most $4h$ positions since removing its representatives leaves $2h$ paths on four vertices. Even counting the pivot this costs at least one point against $5h$ for $h\ge2$. With an extra vertex selected the pivots and $V$ are forbidden, leaving at most $4hp$ positions, hence total at most $C-p+s$. Each bank contact is witnessed in a parity maximum. This control needs no assertion of many disjoint maxima.

Open the pivots only. Every two whole rows have a common-neighbour clash, yet $D_1=0$, $D_2\le 2h-1$: cycle neighbours do not see two representatives and a designated odd point was originally adjacent to none. As $g\le s$, the sharpened placement test holds for large $h$. Install $Q$ at no further loss. A selection without extra vertices uses at most $s$ representatives. Each cycle missing all representatives loses at least one against $5h$, so its total on all cycles is at most $C-p+s$. With extra vertices the old bound survives. Equality is attained even **outside** $U$: take all extra vertices and a maximum independent selection on each cycle minus $U\cup V$. The alternating gaps of lengths two and three leave $2h$ singletons and $2h$ edges per cycle. Thus the output and the bank-deleted exterior both have cap exactly $C-p+s$.

The drop $p-s$ costs $p$ vertices. Since the two original parity maxima are disjoint, deletion alone at this drop costs at least $2(p-s)>p$. After deleting the bank in addition to the pivots, the exterior at the target cannot accept even one disjoint new vertex. The upper bound by simply adding $s$ to its rank fails. This is a separation at the same cap target on a control below first-failure order. It does not exclude other reductions at smaller drops.

[Finite checks](bank_wiring.py) test simultaneous placement, the exact conditional rank and the control's two branches. The general comparison remains open.
