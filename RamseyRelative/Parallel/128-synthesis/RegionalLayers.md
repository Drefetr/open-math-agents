# Common regional traces on disjoint bases

The minimum-depth estimate from [PoolOrder](PoolOrder.md) puts the inexpensive branch of [ConditionalDepth](ConditionalDepth.md) at the square-root scale. There is a simultaneous strengthening. One can prescribe a positive-density region and get the **same exponential collection of traces on the same labels** on many disjoint bases. Each layer has a fixed depth across that entire collection. The layers give redundancy against further exclusions with frozen conflicts.

## 1. Statement

Use a four-clique-free graph $G$ of maximum order $n=L(C)$ at safe cap $C$. Safety excludes triangles and edges without triangle support. Delete $Y$, freeze conflicts in $H=G-Y$, prescribe a safe seed $X$ of $H$ and a set $D\subseteq V(H)-X$ charged for reuse. Write
$$
       F=V(H)-(D\cup X),\qquad t(S)=C-|S\cap F|.
$$
Fix $\eta>0$, $0<\epsilon<1/3$, and any $W\subseteq V(G)$ with $|W|\ge\eta n$. For an integer $h\ge1$ set
$$
 K=|Y|+|D|+(C+1)|X|+2hC,\qquad
 j=\lceil L_0\sqrt{K\log(K+2)}\rceil
$$
with a sufficiently large absolute constant $L_0$. Suppose $hj\le C^{1-\epsilon}$. For large $C$ there exist

* $h$ disjoint bases $B_i\subseteq F$, each of size at least $C-j$ and safe together with $X$,
* a common independent label set $I\subseteq W\cap F$ outside all bases, of size $\Omega_\eta(C/(h\log^2 C))$,
* a family $\mathcal A$ of $\exp(\Omega_{\eta,\epsilon}(j))$ subsets of $I$, all of size $s=\Theta_\eta(j/\log C)$ and with pairwise symmetric differences at least $s$,
* fixed integers $0\le t_i\le2j$, and for every $A\in\mathcal A$ inclusion-maximal safe selections $S_i(A)$ of $H$ through $X$ satisfying
$$
         S_i(A)\cap I=A,\qquad t(S_i(A))=t_i.
$$

More precisely, there are nonempty disjoint sets $P_{iu}\subseteq B_i$ for all pairs $(i,u)$, $u\in I$, such that
$$
     S_i(A)\cap B_i=B_i-\bigcup_{u\in A}P_{iu},
     \qquad \sum_{u\in A}|P_{iu}|\le j.
$$
At least $\Omega_{\eta,\epsilon}(j/\log C)$ labels are shattered by the common trace family. All the bounds concern one graph and one choice of the initial data. Depth can vary **between** layers.

When the initial bill is $C(\log C)^{O(1)}$, one may take any polylogarithmic $h$ at $j=C^{1/2+o(1)}$, or $h=\lfloor C^\gamma\rfloor$ for any fixed $0<\gamma<1/3$ at $j=C^{(1+\gamma)/2+o(1)}$ with suitable $\epsilon$. Thus even the square-root regime allows growing redundancy and arbitrary prescribed positive-density localization of the label differences.

## 2. The bases and a common list

Use [the Ramsey lower bound](https://arxiv.org/abs/1302.6279) in the forms $n\ge M(C)=\Omega(C^2/\log C)$ and $M(j)>K$ for the triangle-free order function. Every degree is at most $C$ since a neighbourhood is safe. At each of $2h$ steps exclude $D,X,N_H(X)$ and the previously chosen bases. The remaining induced graph has lost at most $K$ points from $G$. If its intrinsic safe rank were at most $C-j$, disjoint union with a triangle-free extremizer of cap $j$ would beat maximum order. An intrinsic selection remains safe with conflicts frozen in $H$ and may take $X$.

Choose a largest base safe with $X$ among the still available points. Its size is between $C-j$ and $C$. Every remaining eligible label outside the eventual union has a blocker in **each** base, since it was available when that base was chosen. These are bare neighbours or pairs in the base forming a triangle with the label. No blocker needs the seed, by exclusion of its neighbours.

The exclusions cost at most $K=o(n)$. Across the bases there are at most $2hC^2$ incidences with remaining labels. Consequently $\Omega_\eta(n)$ candidates in $W$ have at most $hL$ total base neighbours for $L=c_\eta\log C$ with $c_\eta$ large. Greedily choose labels independent with disjoint neighbourhoods on the entire union of bases. Each step excludes at most $1+C+hLC$ candidates. This gives the claimed size of $I$.

Let $P_{iu}$ be a smallest transversal of the blockers at $u$ in base $i$, with $m_{iu}=|P_{iu}|$. Every column has sum at most $hL$. Keep $h$ layers with mean at most $L$ over $u\in I$, possible by averaging. Relabel these layers. The costs on a single label can vary widely between bases.

## 3. Paying all layers at once

Take $s=\lfloor j/(4L)\rfloor$ and choose a uniform $s$-subset $A$ of the list of length $N=|I|$. For a retained layer put $z_u=m_{iu}/(hL)\in[0,1]$. The mean of $z_u$ is at most $1/h$. Then
$$
 \mathbb E\exp\left(\sum_{u\in A}z_u\right)
 \le \left(N^{-1}\sum_u e^{z_u}\right)^s
 \le \exp((e-1)s/h).
$$
The first inequality follows by averaging two coordinates of the nonnegative list $e^{z_u}$ at a time, which increases the elementary symmetric mean until equalization. The second uses the chord on $[0,1]$. Failure of a layer's budget requires the sum of $z_u$ to exceed $4s/h$. The union bound costs at most $h\exp(-(5-e)s/h)=o(1)$ since $j^2\ge 2hC$ and $hj\le C^{1-\epsilon}$. Thus at least half the subsets pay all layers.

For each paying $A$ start with
$$
         X\cup A\cup\left(B_i-\bigcup_{u\in A}P_{iu}\right)
$$
and extend maximally in $H$. This start is safe by independence and the transversal condition. Each removed base point has a blocker meeting its own transversal just there, with the other points retained by disjointness. Every unused label retains a whole blocker. Hence the two exact traces persist under **any** maximal extension. The fresh size is at least $C-2j$.

Choose extensions once, then keep a largest class of the vector of $h$ depths. This costs at most $(2j+1)^h$. Greedily packing for symmetric difference at least $s$ leaves at least
$$
       \frac{(N/s)^{s/2}}{2^{s+1}(2j+1)^h}
$$
patterns, since a uniform set meets any fixed one in at least half its size with probability at most $2^s(s/N)^{s/2}$. Now $N/s=\Omega_\eta(C/(hj\log C))$ and $h\log C=o(j)$, giving the exponential bound. The shattering assertion follows by the subset counting argument in [ConditionalDepth, Section 3](ConditionalDepth.md#3-inverting-the-test), since $N\le C(C+1)$ by greedy independence.

## 4. What survives a common exclusion

For **any** further $Z\subseteq F$ of size below $h$, one retained base misses $Z$ entirely. In that same layer all patterns avoiding $Z$ have their displayed starting sets intact, with all their private blockers and unused-label blockers. If $Z$ avoids $I$, the entire collection works. The starts outside $X\cup A$ for a given pattern are disjoint across layers. The maximal extensions may overlap, but any two in different layers have at most $4j$ common fresh points, since each has at most $2j$ fresh points outside its own base.

Here one can extend again with $Z$ forbidden and conflicts frozen in $H$. Exact traces and depth at most $2j$ persist. A fixed depth after this change requires another pigeonhole step. Intrinsic deletion can expose new bare edges and is not asserted to preserve these starts.

The construction guarantees separation of order $j/\log C$ in the specified region at a common depth per layer. It does not guarantee a regional count exceeding the depth, or linear-in-$j$ regional separation. Those distinctions matter for [the common price](PackedPrices.md). An exchange that pays logarithmically many omissions per new label is consistent with that price. [Checks](regional_layers.py) exercise the simultaneous traces, exclusions and depth filtering.

## 5. Exclusions meeting every layer

A stronger version retains exponential diversity even after every base is hit. Allow $|Z-I|\le hj/2$ and $|Z\cap I|\le j$, still with $Z\subseteq F$. At least half the layers lose at most $j$ base points each. In **each** such layer discard labels in $Z$ and any label with a base neighbour in $Z$. There are at most $2j$ discarded coordinates per layer by disjointness.

For one original pattern $A$, in each surviving layer use its restriction to that layer's remaining coordinates. Insert just these labels into $B_i-Z$, removing just their transversals. Extend maximally subject to avoiding $Z$ with frozen conflicts. Depth is at most $3j$, and the label restriction is exact since no retained label has a disturbed neighbourhood. These restrictions may differ across layers but arise from the same index $A$.

Pigeonhole the new depth vector at cost at most $(3j+1)^h$. For fixed $A$ and any one layer, the number of original indices whose restrictions are at distance below $\rho s$ from its restriction is at most
$$
 \left(\sum_{d\le s}\binom{2j}{d}\right)
 \left(\sum_{d\le \rho s}\binom Nd\right).
$$
Indeed specify the discarded coordinates selected and the differences on the retained ones. The log of the first factor is $O(s\log(j/s))=o(j)$ and the second costs $O(\rho j)$ for any fixed small $\rho>0$ since $N\le C(C+1)$. Choose $\rho$ sufficiently small relative to the exponential rate in Section 3. Even summing over all layers, greedy packing leaves $\exp(\Omega(j))$ common indices with regional distance at least $\rho s$ in **every** surviving layer. This restoration uses the original list and bases without resampling. It has the same frozen-witness limitation as Section 4.
