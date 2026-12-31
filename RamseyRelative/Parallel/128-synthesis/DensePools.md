# Dense path systems on independent pools

**Main result.** In a hypothetical first failure, take any independent set of $p$ labels. Even with arbitrary shared neighbours, a maximal packing of the short paths specified below has at least
$$
             \frac{M(\lfloor p/2\rfloor)-2\lfloor p/2\rfloor}
                  {3+2C/p}                                          \tag{1}
$$
members with distinct unordered endpoint pairs. All interiors are disjoint. For a triangle certificate we reserve the whole triangle, even the point not used on the path.

In particular any independent set of size at least $\eta C$ supplies $\Omega_\eta(n)$ distinct pairs routed at once. Such sets exist inside **every fixed positive fraction of the graph**, with $\eta$ depending on that fraction. For the linear bound the internal points may be outside that fraction. A separate argument gives a polynomial-size complete subdivision wholly inside it. Section 5 specifies the external asymptotic inputs. The finite bounds are symbolic.

## 1. Certificates and a maximal packing

Let $H$ be four-clique-free of safe rank at most $C$. A safe set avoids triangles and bare edges, i.e. edges with no triangle. Write $L(C)$ for maximum possible order and $M(C)=R(3,C+1)-1$. In the first-failure bounds assume $C$ least with $L(C)>M(C)$ and $n=|H|=M(C)+e$, $e\ge1$. This includes maximum order without specifying $e$. The same-cap bounds use $k=L(C)-n$.

Fix any independent $I$ of size $p\ge2$, writing $J_i=N_H(i)$ for $i\in I$. Use the actual [neighbourhood obstructions](SafeNeighbourhood.md). A certificate has a label pair and a support outside $I$.

* For $x\in J_i\cap J_j$ use the pair $ij$ and support $\{x\}$.
* For an edge $xy$ with $x\in J_i,y\in J_j$, $i\ne j$, use pair $ij$ and support $\{x,y\}$ whenever at least one of $ix,xy,yj$ is bare.
* For each triangle outside $I$ and **each assignment** of its vertices to incident labels, choose any two vertices with distinct assigned labels. Use their assigned pair and the whole triangle as support. A single label cannot see the triangle. Fix the choices before packing.

These give two- or three-step paths. Pack with disjoint supports, using any one unordered label pair at most $b$ times, $b\ge1$. Take any inclusion-maximal packing, with size $m$ and union of supports $D$, so $|D|\le3m$. Let $F$ on $I$ consist of the pairs used exactly $b$ times. Write $s=|E(F)|\le m/b$ and $W_i=J_i-D$.

**Observation.** For every independent set $B$ in $F$, the rows $W_i$ for $i\in B$ are disjoint and their union is safe in $H$. Every bare neighbour of a requesting label is isolated there.

Indeed a shared point would supply an additional certificate. Within an individual row all edges are marked and bare neighbours are isolated. Across rows an offending edge supplies the second type. For a triangle assign every vertex to a label in $B$ seeing it. Whichever pair was chosen for that assignment is unsaturated. All these certificates avoid $D$, contradicting maximality.

One may instead use all short paths, spending only their interiors. The same observation holds, so one may then replace $3m$ by $2m$ in deletion costs. A path chosen for a triangle need no longer reserve its third point.

## 2. Smaller-cap price for the cheapest part

Put $w_i=|W_i|$, with increasing rearrangement $w_{(i)}$. For $1\le a\le p/2$ we have
$$
 \boxed{\Delta_a(C)+e\le |D|+a+\sum_{i=1}^a w_{(i)}
               \le |D|+a+\frac{aC}{p^2}(p+2s),}                    \tag{2}
$$
where $\Delta_a(C)=M(C)-M(C-a)$. Delete $D$, the $a$ cheapest labels and all their remaining neighbours. Every intrinsically safe selection in the remainder takes back the deleted labels together in $H$. Hence the remaining order is at most $M(C-a)$, proving the first inequality.

For the second, choose the labels preceding all their $F$-neighbours in a uniform random order. This set is independent in $F$. The observation and expectation give
$$
 \sum_i\frac{w_i}{1+\deg_F(i)}\le C,\qquad
             \left(\sum_i\sqrt{w_i}\right)^2\le C(p+2s)
$$
by Cauchy-Schwarz. For increasing nonnegative $z_i$ one has
$$
             \sum_{i\le a} z_i^2\le \frac{a}{p^2}\left(\sum_i z_i\right)^2
             \quad (a\le p/2).
$$
Indeed decompose $z$ into nonnegative multiples of indicators of final segments and apply the Euclidean triangle inequality to the first $a$ positions. For a segment omitting the first $j<a$ positions the required ratio is $\sqrt{a-j}/(p-j)\le\sqrt a/p$, by squaring and using $2a\le p$. Take $z_i=\sqrt{w_{(i)}}$.

The joint estimate can be sharpened. Fix the returning set $A$ and delete $D$ and $\bigcup_{i\in A}W_i$ outside the labels. For any disjoint $F$-independent groups $B_j$ of the remaining labels one may add
$$
                         \sum_j g(|B_j|),\qquad
                    g(t)=\max(0,M(t)-2t)
$$
to the left of the first inequality of (2) when $A$ is the chosen cheapest set. The next section gives the construction.

## 3. Paying with the remaining groups

For each group with positive gain take a triangle-free graph of order $M(t)$ and independence number $t$, identifying one maximum independent set with the group. This number is exactly $t$ by strict growth. Remove the group from the host and install the $M(t)-t$ nonlabels of the template. Each site requests its template label neighbours and sees their remaining row union. There are no edges between different templates. This is the [group construction](RecoveryLayers.md#2-recovering-several-groups).

Adjacent sites have disjoint requests and disjoint rows. Every row is safe with the required isolation by section 1. Thus site edges are bare, no four-clique is created and original bare edges stay bare. In each group a selected independent set of sites requests at least its size in labels, since untouched labels could join it in the template. All requested labels can return simultaneously to the old selection, by the bare contacts and triangle tests. Also all members of $A$ can return, by their neighbourhood deletion. This proves the sharpening. For $A=\varnothing$ the same argument at the original cap gives
$$
                     k+|D|\ge\sum_j g(|B_j|).                       \tag{3}
$$

**Proof of (1) and its multiplicity version.** Take maximum order and $a=\lfloor p/2\rfloor$. If $m/b\le p-a$, removing one endpoint per saturated pair leaves at least $a$ independent labels in $F$. Apply (3) to get $3m\ge g(a)$. Otherwise $p<2m/b$ and (2) gives
$$
              M(a)\le\Delta_a(C)\le a+3m+2Cm/(bp).
$$
Here $M(a)\le\Delta_a(C)$ follows by disjoint union. Consequently
$$
                  \boxed{(3+2C/(bp))m\ge g(\lfloor p/2\rfloor).}     \tag{4}
$$
In particular $b=\lceil C/p\rceil$ suffices for a packing of at least $g(\lfloor p/2\rfloor)/5$ paths even when the pool is small compared to the cap. The same-order branch of this argument needs maximum order. At lower order retain $k$ on the left of (4).

## 4. A bound independent of the ratio to the cap

Even without first failure, at maximum order every simple maximal packing ($b=1$) has
$$
                        m=\Omega(p^{3/2}/\sqrt{\log p}).
$$
Indeed greedily take disjoint independent groups of size $r$ in $F$ until $l$ labels remain. The same random-order bound with unit weights gives $l^2/(l+2m)<r$ for $l>0$. Thus either $l\ge p/2$, implying $m>p^2/(8r)-p/2$, or (3) gives $3m\ge p g(r)/(2r)$. Take $r=\lceil\sqrt{p\log p}\rceil$ and use the Ramsey lower bound below. This also applies to the cheaper interior-only rule.

## 5. Positive fractions and concentration

Use two external estimates. First $M(t)=\Theta(t^2/\log t)$, as discussed by [Fiz Pontiveros, Griffiths and Morris](https://arxiv.org/abs/1302.6279). Second, [Davies, Dhawan, Methuku, Nguyen and Seo, Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5) give an absolute $c>0$ such that every four-clique-free graph $Q$ satisfies
$$
                  \alpha(Q)\ge c\sum_{v\in Q}
                         \frac{\log(d_Q(v)+2)}{d_Q(v)+1}.
$$
We use this preprint result as an input only to the large-subset conclusions. Neighbourhoods in $H$ are safe, hence degrees are at most $C$. Also $\alpha(H)\le C$. Consequently $n=O(C^2/\log C)$, while at Ramsey order the reverse bound holds.

Fix $\epsilon>0$ and $W$ of size at least $\epsilon n$ in a maximum-order graph. There is $\lambda=\lambda(\epsilon)>0$ such that for sufficiently large $C$ at least half of $W$ has degree at least $\lambda C$ inside $W$. Otherwise the contribution from the lower half to the displayed sum for $H[W]$ exceeds $C$ for sufficiently small fixed $\lambda$. Applying the estimate again to the high-degree half gives an independent set $I$ there with $p\ge\eta_\epsilon C$ for a constant $\eta_\epsilon>0$.

At a maximum-order first failure (4) therefore supplies $\Omega_\epsilon(n)$ paths with different endpoint pairs on $I$, even with whole triangle supports reserved. Indeed this packing bound applies to **every** independent pool of size at least $\eta_\epsilon C$. The supports may leave $W$.

**A complete subdivision inside $W$.** This further conclusion uses maximum order only for the size lower bound $n\ge M(C)$. Use the high-degree pool just obtained. Fix an integer $r>2/\lambda$. Within any $r$ labels greedily pack certificates inside $W$ without a multiplicity bound. If fewer than $\lambda C/6$ are obtained, their supports remove fewer than $\lambda C/2$ points. The remaining rows in $W$ are disjoint with safe union by section 1, but their total size exceeds $r\lambda C/2>C$. This is impossible. All row tests here use statuses frozen in $H$, including for edges with tips outside $W$.

Join a label pair when it has at least $\gamma C$ disjoint certificates inside $W$, where $\gamma=\lambda/(6\binom r2)$. Every $r$ labels contain such a pair. The elementary Ramsey recurrence $R(r,t)\le\binom{r+t-2}{r-1}$ now gives a clique of size at least $C^\beta$ for sufficiently large $C$, for instance with $\beta=1/(2r)$. Trim to $\lceil C^\beta\rceil$ labels. Process the clique edges in any order. Fewer than $3\binom{\lceil C^\beta\rceil}2<\gamma C$ points have been spent, so at least one certificate for the next edge survives. This realizes the complete graph with paths of length two or three, all internal points distinct and outside the labels. The subdivision need not be induced.

These statements do not contradict the triangle-free extremizers themselves. The open problem is to distinguish the consequences of large systems of actual triangle witnesses from those of bare paths. [Checks](dense_pools.py) test the packing invariant and the finite row and return calculations. They do not certify the external theorems or the asymptotic deductions in Lean.
