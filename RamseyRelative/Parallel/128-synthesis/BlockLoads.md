# Balancing external blockers across a packing

At Ramsey order, the tripartite alternative of [TriangleCores](TriangleCores.md) admits a simultaneous assignment of disjoint whole blockers within each block. Across the packing one can either keep point reuse within a constant factor of the average, or avoid prescribed erasure witnesses at a logarithmic loss in this estimate. The construction uses successive safe sets. It does not put all blockers in one maximum.

## Finite assignment theorem

Fix all original conflicts of a four-clique-free graph $G$ once, namely its bare edges and triangles. Peel disjoint sets $T_1,\ldots,T_m$, each a largest conflict-free set among the remaining vertices. Put $Z=\bigcup T_j$ and $U=V-Z$. Only $T_1$ is necessarily a maximum in $G$. In particular loss of the last supporting tip never adds a conflict.

For $y\in U$ let $\mathcal B_j(y)$ consist of the sets $F\subseteq T_j$ such that $F\cup\{y\}$ is an original conflict. These blockers have size one or two. Every list is nonempty. For independent $I\subseteq U$ and $Q\subseteq T_j$,
$$
 |\{y\in I:\ \forall F\in\mathcal B_j(y),\ F\cap Q\ne\varnothing\}|\le |Q|. \tag{1}
$$
Indeed delete $Q$ and insert all counted vertices together. No conflict uses two of them. Maximal cardinality at step $j$ gives (1). Thus projecting each blocker onto any one of its points allows distinct representatives for $I$ in each layer by Hall. Distinct projections alone do not control the second points.

Take any list of batches of at most $k$ labels each from $U$, with $1\le k\le m$ and at most $R$ occurrences of each label in total. Assign each occurrence a layer and a whole blocker there, using distinct layers within each batch. This makes its blockers disjoint. Let $L=\log(2(1+|Z|+m|U|))$. The following are separate guarantees.

* **Balanced assignment.** If $\alpha(G[Y])\ge\beta |Y|$ for every $Y\subseteq U$, $\beta>0$, one can keep each point of $Z$ in at most $4R/(\beta(m-k+1))+L$ assigned blockers. Each label-layer pair is used at most $2R/k+L$ times.
* **Avoidance assignment.** Suppose each batch $D$ is an independent set, with a separately prescribed exclusion $E_D\subseteq Z$. Omit at most $\lfloor |E_D|/(m-k+1)\rfloor$ labels per batch. Every assigned blocker then avoids its entire exclusion, with the same label-layer bound. Each point $z$ is used at most $\deg_G(z)(2R/k+L)$ times.

### Balancing proof

Give the points arbitrary nonnegative weights $w_z$. Write $c_{yj}$ for the minimum total weight of a blocker in the list, and $c_y$ for the $k$th smallest such cost over layers. If $c_y>\lambda\ge0$, in at least $m-k+1$ layers every blocker hits $Q=\{z:w_z>\lambda/2\}$. In each layer the labels for which all blockers hit $Q$ have independence number at most $|Q\cap T_j|$ by (1). Thus
$$
 \beta(m-k+1)|\{y:c_y>\lambda\}|\le |Q|.
$$
Integrating over $\lambda$ bounds the sum of $c_y$ over occurrences by $B\sum_z w_z$, where $B=2R/(\beta(m-k+1))$.

Use a uniform marginal on the cheapest $k$ layers of each occurrence and a cheapest blocker there. These marginals are realizable by injective assignments in each batch. The matrix has row sums one and column sums at most one. Fill the deficits with dummy rows of sum one. A doubly stochastic matrix is a mixture of permutations, since Hall gives a perfect matching on positive entries and subtracting its smallest entry along that matching leaves equal row and column sums with fewer positive entries. Drop the dummy rows.

Consider all distributions on legal assignments with each occurrence-layer probability at most $1/k$. Their expected point loads form a compact convex set. For every nonnegative weight vector the construction gives weighted expected load at most $B\sum_z w_z$. Hence one distribution has every expected load at most $B$. Otherwise strict separation from the closed box of vectors bounded above by $B$ gives a separating weight vector, necessarily nonnegative since the box is unbounded below, contradicting the estimate.

Sample the batch marginals independently. Each point load and each label-layer count is a sum of independent indicators, since each layer occurs at most once per batch. Their means are at most $B$ and $R/k$ respectively. For such a sum $X$ of mean $\mu$, $\mathbb E e^X\le\exp((e-1)\mu)\le e^{2\mu}$. The chance of exceeding $2\mu+L$ is at most $e^{-L}$. A union bound gives the simultaneous claims, charging both points of each triangle blocker.

### Avoidance proof

For each batch, (1) summed over layers gives at most $|E_D|$ incidences $(y,j)$ where every blocker meets the exclusion. Discard labels with fewer than $k$ usable layers. Each discarded label consumed at least $m-k+1$ incidences. Use any $k$ usable layers per remaining label for uniform marginals and choose avoiding blockers. The same permutation and sampling argument gives the label-layer bound. Each point belongs to just one layer and can serve only neighbouring labels. This proves the stated point bound. The cheapest unrestricted blocker in a usable layer may still hit the exclusion, so this argument does not give the balanced price.

## Consequences at Ramsey order

Let $n\ge M(C)=R(3,C+1)-1$ and safe rank at most $C$. Every neighbourhood is safe, so maximum degree is at most $C$. As in [TriangleCores](TriangleCores.md), [Davies et al., Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5) supplies $\beta=c\log(C+2)/(C+1)$ throughout. Applying this to the whole graph and using the [Ramsey lower bound](https://arxiv.org/abs/1302.6279) gives $n=\Theta(C^2/\log C)$. This includes maximum-order counterexamples and needs no fixed-order minimality.

Fix $0<\epsilon\le1$, $s\ge1$ integral, $0<\delta<1$ and $t=\lceil C^{1-\delta}\rceil$. Peel $m=\lfloor\epsilon n/(2C)\rfloor$ layers and set $k=\lceil m/2\rceil$. At most $\epsilon n/2$ points were peeled. For large $C$, $t\le k$ and $\beta m=\Omega_\epsilon(1)$.

Take any $W$ of size at least $\epsilon n$. Unless $W$ already contains $\Omega(nC)$ original bare edges, apply the tripartite packing theorem to $W\cap U$. Take its $\Omega(nC)$ blocks $(A,B,D)$ with side sizes $s,s,t$, edge-disjoint bases and edge multiplicity at most $t$. Use each $D$ as one batch. Each occurrence of $y$ uses $2s$ incident edges, so $R\le Ct/(2s)$.

1. The balanced assignment gives $t$ disjoint external blockers per block, with point load $O(Ct)$. Any constant fraction of the blocks therefore uses $\Omega(n)$ distinct points. This order of maximum load is necessary by averaging.
2. The avoidance assignment permits arbitrary exclusions of size $o(mt)$ per block, losing only $o(t)$ labels per block and giving point load $O(Ct\log C)$. Here and below the little-oh bound is uniform over blocks.
3. In either assignment each label-layer count is $O(t\log C)$. Each used original conflict determines its unique late label and the layer of its other points. Thus $\Omega(nCt)$ assignments use $\Omega(nm)$ **distinct original conflicts**. If the entire graph has $o(nm)$ bare edges, all but a vanishing fraction of assignments use triangles and there are $\Omega(nm)$ distinct such triangles. The weaker hypothesis $o(nC)$ bare edges does not suffice for this counting inference.

### Coupling to erasure witnesses

Now minimize marks at the chosen order and cap. Fix in advance any witnesses $W_{ax}$ of size $C+1$ safe after erasing $ax$, for $a\in A$, $x\in D$. They exist by strict mark descent otherwise. As in [the erasure argument](TriangleCores.md#4-an-actual-erasure-restriction), $W_{ax}-\{a\}$ is originally safe.

For each block choose **any** $q=o(t/\log C)$ such witnesses and take $E_D$ to be the intersection of their union with $Z$ (indexed by the block even for repeated batches). Its size is at most $q(C+1)=o(mt)$. Thus for $t-o(t)$ labels per block both points of every assigned triangle blocker avoid every prescribed witness of that block simultaneously. The same holds for singleton blockers. This works for a growing list of witnesses, with one assignment across the packing. It does not grant avoidance of all $t$ witnesses.

Even in the unrestricted balanced assignment, for every $W_{ax}$ and every $y\in D\cap W_{ax}$ the assigned blocker has a point outside $W_{ax}$, since it avoids $a$ and otherwise contradicts safety of $W_{ax}-\{a\}$. Also every blocker has a point outside $N(a)$ by neighbourhood safety. These two points may differ. No addition of charges over different witnesses is justified.

The remaining obstruction is extensive reuse across blocks with the blockers distributed over many earlier layers. The estimates allow this at Ramsey order. They neither force a common maximum containing the assigned blockers nor yield a larger graph of the same cap.

[Finite checks](block_loads.py) test frozen conflicts, Hall projections, weighted thresholds, avoidance losses and feasible layer choices. They do not test convex separation or prove the asymptotic inputs. This is a paper theorem.
