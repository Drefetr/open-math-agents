# Layer signing and separator prices

**Result.** A repair that erases the marked edges between layers leaves only original bare edges to carry the separator price. At the singleton threshold these edges must connect every nontrivial split of the surviving layers. Independently, even before finding a repair, one simultaneous choice of maxima off separated layers forces a lower bound on the blockers and signing costs inside them. The two tests use different pins.

Work in one minimum-marked first failure $G$ of order $M(C)+1$. Here $M(a)=R(3,a+1)-1$, $M(0)=0$, and $\Delta_j(C)=M(C)-M(C-j)$. Use the [inherited order bounds](CrossingErasures.md#6-rigidity-at-partition-gap-one), including $C\ge13$. Original safety excludes bare edges and triangles of $G$. Unless specified as intrinsic, all ranks and witnesses refer to $G$. An induced subgraph on a region of original rank $a<C$ has intrinsic rank at most $a$, hence order at most $M(a)$.

## 1. A common omission problem

Fix any $r$. Remove its original bare neighbours $B$, put $b=|B|$ and $k=\Delta_1(C)-b$. Freeze distance layers $L_0=\{r\},L_1,\ldots,L_h$ in $G-B$ **before** further omissions $X$ outside $r$. Keep unreachable components unchanged except for omissions. No triangle can meet three layers.

Keep every original bare edge. Erase all remaining **marked** edges between layers, including those at $r$. Inside each surviving layer impose the [signing rule](InductiveReturns.md#2-exact-signing-and-a-structural-obstruction) on each triangle, allowing all zero or both signs. Pin an internal edge negative whenever it has a surviving tip in either adjacent layer. A negative edge is retained bare, a positive edge erased, a zero edge retained. Edges in no surviving triangle can be retained.

This is exact for the prescribed crossing erasures. Each crossing triangle loses two edges and its internal edge must be bare. Every internal triangle survives or contains a retained bare edge. Thus intrinsic safety implies original safety. The first layer is triangle-free by $K_4$-freeness and its edges can all be negative. Only layers $i\ge2$ can fail.

For each such $i$ form a family $\mathcal H_i$ of vertex supports. Take any minimal insoluble subsystem of internal triangle rows and pin requirements. For each required pin choose one actual adjacent-layer tip, using every possible choice in forming the family. Record the row vertices and chosen tips. Pins unused by the rows can be discarded. Then the minimum cost of $X$ is
$$
 H=\tau\left(\bigcup_i\mathcal H_i\right)\ge k.                         \tag{1}
$$
Indeed a missed record persists, and a residual failure supplies a missed record. Here $\tau$ denotes minimum hitting size. The inequality follows by [singleton isolation](TipRelease.md#the-last-retained-vertex), since $r$ is isolated. In particular a tip shared by many pins or used also as a row vertex costs just one. Writing $h_i=\tau(\mathcal H_i)$ gives
$$
 \max_{a=0,1,2}\sum_{i\equiv a\bmod3} h_i\ \le H\le\sum_i h_i.
$$
The bands of width three in each residue class are disjoint. For $k>0$ some such class therefore has total local cost at least $\lceil k/3\rceil$. This does not assert a packing of that many disjoint cores.

There is also a minimum-markedness test when $k\le0$. Run the same construction with no omissions on the **whole** graph, using distances in the marked-edge graph and leaving bare edges untouched even if they skip layers. All triangles still lie in at most two consecutive layers. For any root incident to a mark, success strictly reduces marks at equal order and cannot increase rank. Thus a later layer must fail in this version too. The root need not be isolated here.

## 2. What must cross a repaired cut

Take any successful $X$, write $s=|X|-k\ge0$, and remove the isolate $r$ from the certificate to get $F$. Its intrinsic rank is at most $C-1$ because $r$ can always be restored. Its order is exactly $M(C-1)-s$.

Partition $F$ into unions of surviving layers, assigning each unreachable component whole. Cover the original bare edges between parts by $D$. These are all the remaining crossing edges. In $F-D$ let the nonempty parts have orders $n_i$, intrinsic ranks $a_i$ and slacks $\sigma_i=M(a_i)-n_i\ge0$. Intrinsic rank cannot increase under induced restriction. With no crossing edges the ranks add, so $A=\sum_i a_i\le C-1$ and
$$
 s+|D|=M(C-1)-\sum_i M(a_i)+\sum_i\sigma_i.                         \tag{2}
$$
If a largest rank $a_*$ is at least three, merging the others into it gives the lower bound
$$
 M(C-1)-M(A)+\sum_{i\ne *}(a_i+1)+\sum_i\sigma_i .
$$
Otherwise the residual order is at most $5A/2$. For a fixed partition before omissions the minimum combined cost $|X|+|D|$ is exactly the transversal number in (1) with the original bare crossing pairs added. A joint cover can itself serve as $X$, since additional omissions preserve the signing.

For a split into $P,Q$ of orders $p,q$ before $D$, let $\nu$ be the maximum matching of surviving original bare edges across it. A minimum vertex cover costs $\nu$ by bipartite matching duality. Allocating the residual ranks a total allowance $C-1$ gives
$$
 \nu\ge\min_{0\le a\le C-1}
 \left([p-M(a)]_+ + [q-M(C-1-a)]_+\right).                           \tag{3}
$$
At $s=0$ any split with both sides nonempty needs a bare crossing. Otherwise the positive allowances merge with a bonus of at least two.

For a cut between $L_j,L_{j+1}$ put all unreachable components on the far side. A minimum cover touches only these two layers. Let $\alpha,\beta$ be the least ranks whose $M$ values accommodate the respective surviving orders strictly before $L_j$ and strictly beyond $L_{j+1}$, counting unreachable vertices on the far side. If both interiors are nonempty, then
$$
 s+\nu\ge \min(\alpha,\beta)+1.                                       \tag{4}
$$
Indeed the two residual allowances in (3) can be chosen at least $\alpha,\beta$ respectively. Merge them at total $C-1$ and use (2) or the residual order bound. In particular a seam with no bare edge forces either that much excess spending or the loss of a whole interior. Arbitrarily many marked crossings cannot pay (4).

### A bound that can be evaluated before choosing omissions

Fix a grouping of the original nonroot layers and unreachable components, of orders $p_i$ after removing $B$. Let $\mathcal E$ consist of all original bare crossing pairs of this grouping. Define
$$
 \Phi=\min_{\substack{a_i\ge0\text{ integers}\\\sum a_i=C-1}}
                 \sum_i[p_i-M(a_i)]_+ .
$$
For a nonempty grouping,
$$
 \tau\left(\mathcal E\cup\bigcup_i\mathcal H_i\right)\ge\Phi\ge k .
$$
Indeed after a joint cover the intrinsic ranks admit such an allocation, allowing empty groups. The second inequality uses $\sum p_i=M(C-1)+k$ and superadditivity. This minimizes over all ways the omissions could consume even a whole side.

More locally, take **any** cover $D$ of $\mathcal E$, then remove every record touching $D$. For the remaining records let $c_i(D)$ be the matching number of the graph of their pinned edges in layer $i$. If records with different chosen pins have the same vertex support, keep all their pin lists. Then
$$
 \Phi-|D|\ \le\ \tau\left(\{U\in\bigcup_i\mathcal H_i:U\cap D=\varnothing\}\right)
 \ \le\ 2\sum_i c_i(D).
$$
For the upper bound delete the endpoints of a maximal matching in each such graph. Every record has a pin since the all-zero assignment solves the unpinned rows. Alternatively one can hit the surviving lists of chosen tips, counted globally. Thus a cheap bare cover forces a matching of at least $\lceil(\Phi-|D|)/2\rceil$ disjoint internal pin edges belonging to still intact failures. Their tips need not be distinct. Taking a maximal disjoint family of the actual pin triangles instead gives at least $\lceil(\Phi-|D|)/3\rceil$ vertex-disjoint triangles, since their vertices hit every surviving record. These triangles can belong to overlapping cores. Neither bound requires finding a threshold repair first.

## 3. Prices before finding a repair

Choose any nonempty nonconsecutive set $J$ of indices at least two. Partition the complement of their layers in $G-B$ into blocks $P_j$ with no edges between blocks, for instance the intervening intervals and unreachable components. Choose an original safe maximum in each block of rank $t_j$. Their union $T$ is safe, with $1\le t=\sum_j t_j\le C$.

For each $i\in J$ let $B_i$ consist of points of $L_i$ that cannot individually join $T$. On $L_i-B_i$ let $\kappa_i$ be the minimum further internal omissions for a signing with pins supplied **only by $T$**. Keep original bare edges throughout. Let $d_i$ be the maximum number of points of $L_i$ that can jointly join $T$. Then
$$
 \sum_i d_i\le C-t,\qquad |L_i|-|B_i|-\kappa_i\le M(d_i).               \tag{5}
$$
The first inequality holds because distinct tested layers have no mutual edges, so their maximizing extensions of this same $T$ combine. For the second, every intrinsically safe set of the local certificate joins $T$ by the [return criterion](InductiveReturns.md#1-unrestricted-returns). Apply the smaller-cap comparison at $d_i<C$.

Put $\sigma_j=M(t_j)-|P_j|$. These are nonnegative even for $t_j=C$ if the block is proper in $G$, as it is for nonempty $J$ of existing layers. Summing (5) gives
$$
 b+\sum_{i\in J}(|B_i|+\kappa_i)
 \ge M(C)+1-\sum_j M(t_j)-\sum_i M(d_i)+\sum_j\sigma_j.                \tag{6}
$$
This holds for **every** simultaneous choice. Here $T$ is fixed and cannot be charged as deletions. The costs $\kappa_i$ need not equal the costs in (1).

In particular take $J=\{2\}$ when $L_2$ exists. Put $\ell=|L_1|$ and let $f$ be the rank beyond $L_2$, including unreachable vertices. The prefix has rank $\ell$. The whole first layer is safe, and taking $r$ excludes at least one of its vertices since a marked neighbour has a partner there. Take $T=L_1$ together with any far maximum. Order counting gives
$$
 |B_2|+\kappa_2\ge |L_2|-M(C-\ell-f)
 \ge \Delta_\ell(C)-b-\ell + M(C-\ell)-M(f)-M(C-\ell-f).              \tag{7}
$$
The last three terms form a nonnegative merge bonus. For $\ell\le C/2$ the first three already give at least $M(\ell)+1-b$. Thus if actual blockers fall short, the difference must be paid inside the available second layer, even with all unselected far tips switched off. A large blocker set can instead absorb the entire bound.

## 4. Why the crossing signs matter

Take any number $m\ge1$ of copies sharing only $r$. Each copy has a second-layer triangle $abc$. For each cyclic edge $uv$ of that triangle add fresh first-layer points $w,t$ and edges
$$
 rw,rt,wt,wu,wv,tu .
$$
The triangles are exactly $abc$ and the triples $rwt,wtu,wuv$ for each edge. There is no four-clique. Every edge is marked. All three edges of $abc$ are pinned by distinct first-layer tips in the prescribed construction. One omission per copy is necessary and deleting $a$ in each suffices. Thus $H=m$.

Yet give $rw,rt,tu$ positive signs, $wt$ negative and all remaining edges zero. Every triangle passes and $r$ is isolated with no omissions. This family cannot be minimum-marked. It separates the layer cost from unrestricted isolation by an unbounded amount even with triangle rows linked through shared edges.

One can check unrestricted isolation along the same layers. A state specifies the omitted subset and internal labels of one layer, satisfying its internal rows. Fix the root present and require all edges at it erased. Between successive states apply the [crossing 2-SAT test](TipRelease.md#4-check-all-new-triangles-together) with original bare edges retained. Each mixed triangle belongs to exactly one transition, and crossing variables of different transitions are disjoint. Hence minimum path cost with each omitted subset charged once is the exact isolation cost after $B$. This may require exponentially many states. The bare-only cut bounds apply to the prescribed erasures, since other transitions can retain marked crossings.

The unresolved case must resist unrestricted isolation as well as (1), meet (2)-(4) for every prescribed repair, and pay (5)-(7) for all actual off-layer maxima. No argument here forces a low-cost repair or bounds the blockers from above in every first failure.

[Finite checks](layer_prices.py) test the local reduction and the separation family. The order inequalities are paper proofs.
