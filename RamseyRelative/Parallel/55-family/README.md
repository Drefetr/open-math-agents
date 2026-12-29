# 55 · No bounded price for the third vertex

**Theorem.** For every integer $h\ge1$ there is an integer $r>h$ such that for **every sufficiently large integer** $m$ there is a finite noncolourable $K_4$-free host of exact safe cap $C=rm$ with the following properties.

* Every actual adaptive execution deletes the same three independent roots, in some order, and stops. In every good signing of the remainder the three full marked links are identical pairs of pentagons meeting at one hub, with words $01010,10101$ from the hub up to simultaneous inversion. Each of the ten clauses is necessary.
* On either side of every such signing the maximum gain at cost at most $h$ is **two**. One common adjacent pair works at cost zero. Three vertices cost **strictly more than $h$ and at most $r$**, with the upper bound keeping that pair unchanged.
* Along the sequence in §§3–4, the price on each side is $r^{\delta+o(1)}$ where $\delta=\log(32/27)/\log 54$. The explicit bounds in §8 differ by a factor $O((\log r)^2)$. The cap and number of old labels grow. Both the deletion count and the requested gain stay three.

The result is a paper proof. It uses the sender lemma in [Forced §1](../../DegreeThree/Forced.md) and modifies the layers of [Eight](../48-synthesis/Eight.md). The family uses **all $r$ layers**. Only the active layers share the marked core. The others are complete bipartite graphs of the same private rank. This lets us use a support with just one layer needing the core even when it contains many neighbours of 0. We also give the relaxed transfer with all layers sharing the core.

## 1. Meaning of the price

Mark edges in triangles in the host, freeze the marks through deletion and call other edges bare. Safe sets avoid triangles and bare edges. A good signing splits each surviving triangle. A side keeps all surviving bare edges and the marked edges of one sign. Each side is triangle-free and its independent sets are ambient-safe.

On a fixed side $H$ with labels $F$, charge $|E(K)\mathbin{\triangle}E(H)|$ for the **final** graph $K$ on $F$. The graph $L$ on the new sites and their rows $A_i\subseteq F$ are free. One needs triangle-free $K,L$, rows independent in $K$, and disjoint rows at adjacent sites. These are precisely the triangle conditions. The cap condition is

$$
 |I|+\alpha\left(K-\bigcup_{i\in I}A_i\right)\le C
 \qquad\text{for every independent } I\subseteq V(L).
$$

Fix the new part of an independent set and maximize the old part. This proves necessity and sufficiency, including $I=\varnothing$. There is no intermediate cap test. In particular, each row must hit every **top** (independent $C$-set of $K$), and two rows missing a common **near** (independent $(C-1)$-set) force adjacent sites. Our lower bound forces this for every pair on the same $K$. The upper bound checks all independent sets directly.

## 2. Two transfer criteria

Let $J$ be finite, triangle-free, $r$-regular of diameter two, $\alpha(J)=r$, and $1\le h<r$. Write $S=N_J(0)$. A support is any independent $r$-set. Write $\mathcal A,\mathcal B$ for the supports avoiding and containing 0 respectively. Every member of $\mathcal A$ meets $S$ by maximality. Let $T\subseteq S$ meet every member of $\mathcal A$. A layer is called active if its index belongs to $T$. Set

$$
 \mathcal P_T=\{t\in\mathcal A:|t\cap T|=1\},\qquad
 O=\{j:N_J(j)=S\}.
$$

Thus $0\in O$ and $O\cap S=\varnothing$. For $X,Y\subseteq V(J)$ put $x=X\setminus S$, $y=Y\setminus S$, $E(X)=E(J[X])$ and $e(X)=|E(X)|$. Call $X$ eligible when it hits $\mathcal A$ and $e(X)\le h$.

**Transfer theorem.** Either of the following hypotheses gives all the host conclusions above for these $r,h$ and all sufficiently large $m$. The growth exponent is specific to the family of §§3–4.

**A. All layers active.** Take $T=S$. Require

1. $|x|\le e(X)$ for every eligible $X$.
2. For eligible $X,Y$ with $|E(X)\cup E(Y)|\le h$, some $t\in\mathcal B$ misses $X\cup Y$, including when $X=Y$.
3. For each eligible $X$ and $x\subseteq D\subseteq V(J)$ with $|D|\le h$, let $L(D)$ consist of the $i\in S$ for which every $t\in\mathcal P_S$ containing $i$ meets $D$. Require

$$
 \begin{aligned}
 c(D,X)&=e(X)+|D|-|x|+
 \sum_{j\in D\setminus(S\cup x)} |N_J(j)\cap(S\setminus D)|,\\
 c(D,X)+r-|L(D)|&>h.
 \end{aligned} \tag{1}
$$

At $h=r-1$ this is exactly the loss test in Eight. For smaller budgets the displayed strict inequality suffices, including for the separate present-link argument.

**B. A subset of active layers.** It suffices that for every $D\subseteq V(J)$ of size at most $2h$ there exist

$$
 t\in\mathcal P_T,\qquad b\in\mathcal B,\qquad
 t\cap D=\varnothing,\qquad b\subseteq t\cup O. \tag{2}
$$

Only the standing condition that $T$ hits **all** of $\mathcal A$ is needed beyond (2) and the graph and budget hypotheses. In particular the supports certifying (2) need not exhaust either family. Sections 5–8 prove both transfers.

**Why (2) helps.** For every eligible $X$,

$$
 |X\setminus S|\le 2e(X). \tag{3}
$$

Indeed each $j\in X\setminus S$ has $N_J(j)\in\mathcal A$, even for $j=0$. Thus $j$ is incident to an edge inside $X$. Under (2), $|X|>2h$. If $X$ contained a member of $O$, then also every member of $X\cap S$ would be incident to an edge inside $X$. This would give $|X|\le2e(X)\le2h$. Hence $X$ misses $O$.

For two eligible sets with $|E(X)\cup E(Y)|\le h$, all indices in $x\cup y$ are endpoints of this **same union**, so $|x\cup y|\le2h$. Apply (2) to that union of outside indices. The resulting $b$ misses both sets since $b$ avoids $S$ and neither set meets $O$. This proves the common miss.

More quantitatively, let $\tau$ be the minimum number of labels hitting all the $t$ that admit a pairing as in (2), ignoring $D$. Criterion B says $\tau>2h$. Every eligible $X$ may omit at most $r-\tau+2e(X)$ points of $S$, since $|X|\ge\tau$. In §7 we give the corresponding estimate for genuine row contacts.

**The proposed stronger route.** If every eligible $X$ contains $S$ and for each $i\in S$ the tails $t\setminus\{i\}$ of $\mathcal P_S$ through $i$ cannot all be hit by $h$ indices, then A holds. Each $j\notin S$ has a neighbour in $S$ by diameter two (all of $S$ for 0). Fix one such edge per outside index. These edges are distinct and charged even in unions, giving $|x|\le e(X)$ and $|x\cup y|\le h$ for eligible pairs within the union budget. Neither set can contain 0, which costs $r$ edges. Choose a tail avoiding $x\cup y$ and adjoin 0. This gives the common missed support. Also $L(D)=D\cap S$, so $c(D,X)\ge |D|\ge |L(D)|$. In fact a tail hitting number greater than $2h$ at every index would by (3) force $S\subseteq X$ automatically.

Even the 35-index control does not force containment at budget seven. The mask $145117200$ in [Eligible.txt](../48-synthesis/Eligible.txt) replaces 8 in $S$ by 4, with just the four edges from 4 to $12,18,21,27$. In particular all single-neighbour tails through 8 contain 4. This observation uses the published finite list only. The infinite family below is independent of that computation.

## 3. A cube with many well-separated maximum sets

Use any integer $k\ge1024$ and put

$$
 n=3k+1,\qquad v=2^n,\qquad a=\sum_{j=0}^{k}\binom nj,\qquad
 g=v/a,\qquad h_k=\left\lfloor g/(128n)\right\rfloor.
$$

Here $k$ is a Hamming radius. We use $\kappa$ for the private rank later. Let $P$ be the graph of binary words of length $n$, adjacent at distance at least $2k+1$. A neighbourhood is the radius-$k$ ball about the complement, so the degree is $a$. Three pairwise distances sum to at most $2n<3(2k+1)$. Two distinct nonadjacent words have a common neighbour by complementing a midpoint at distance at most $k$ from both.

### Maximum sets

We include the even-diameter argument for [Kleitman's bound](https://doi.org/10.1016/S0021-9800(66)80027-3) with its equality case, since the form of **every** maximum matters. In length $N\ge2s+1$ a family of diameter at most $2s$ has size at most $\sum_{j\le s}\binom Nj$. For $N\ge2s+2$ equality forces a radius-$s$ ball.

Identify words with subsets. Compress down in each coordinate, replacing a 1 by 0 whenever the destination is absent, until hereditary. Then shift from larger to smaller coordinates, replacing 01 by 10 on an ordered pair whenever the destination is absent, until stable. Each operation is simultaneous on its fibres. They terminate by decreasing total size of the sets, then total sum of indices. Neither increases diameter. For a distance to increase, one point must move and the stationary point must have the source pattern. Its destination copy was therefore present and gives the increased distance against the original moving point. Shifts preserve heredity. Subsets of a moved set either omit the new coordinate or follow the same move from subsets of its source, unless already present. A stationary set cannot lose a subset to shifting, since if it contains the source coordinate it also has the needed shifted subsets by heredity and availability of its own replacement or of both coordinates.

Induct on length, with $s=0$ immediate and the bound at $N=2s+1$ given by antipodal pairs. In the stable family split off coordinate $N$, with sections $F_0,F_1$ on $N-1$ coordinates. The first has diameter at most $2s$. The second has diameter at most $2s-1$ by heredity, dropping $N$ from one member. Equality in this last diameter would give disjoint sets $A,B'\in F_1$ of total size $2s-1$ by removing their intersection. Shift $N$ in $A\cup\{N\}$ to an unused smaller coordinate. Stability gives that set at distance $2s+1$ from $B'\cup\{N\}$, impossible. So the second diameter is at most $2s-2$. Pascal's identity proves the bound.

At equality $F_1$ is a ball by induction and is centred at the empty set by heredity. Indeed the empty set is present, so the centre has size at most $s-1$. A nonempty centre would have a point at radius $s-1$ formed by additions, from which dropping a centre coordinate leaves the ball. Now $F_0$ contains no $(s+1)$-set, by opposing a disjoint $(s-1)$-set with $N$ adjoined. Hence the stable family is the lower ball. Shifts preserve the counts by size, so the family before shifting was also this ball.

Undo a single downward compression whose output is a ball. Its centre has compressed bit zero by stability in that coordinate. Double and empty fibres are unchanged. The single fibres correspond to $s$-subsets of differences from the projected centre. Disjoint such subsets must have had equal bits or the original diameter exceeded $2s$. Any one-element exchange has a common disjoint $s$-subset since $N-1\ge2s+1$, and exchanges connect all $s$-subsets. Thus the single bits were uniform, giving a ball again. This completes induction and reversal. In particular $\alpha(P)=a$ and its maximum independent sets are exactly the radius-$k$ balls.

### Many balls with private hits

We construct more than $g/64$ balls $Q_j$ and a set $I$ of words with the following properties.

* $I$ hits every maximum of $P$ and meets each $Q_j$ exactly once.
* Each word belongs to at most $n$ of the $Q_j$.

The following elementary estimates will also give the growth rate.

$$
 \frac{(27/4)^k}{3k+1}\le a\le 2^k(3/2)^n
 =\tfrac32(27/4)^k.
$$

For the lower bound use $\binom{3k}{k}$ and the fact that $k$ is a mode of the binomial distribution with $3k$ trials of probability $1/3$. Its mass is at least $1/(3k+1)$. For the upper bound use the binomial expansion with weight $1/2$ per chosen coordinate, then multiply by $2^k$. In particular $g\ge(4/3)(32/27)^k$.

Choose $B=\lfloor g/16\rfloor$ independent uniform centres, allowing repetitions. Write $Q(c)$ for a radius-$k$ ball and $\Sigma(c)$ for its outer sphere of radius exactly $k$. We verify that the following three requirements can hold at once.

**1. Few close pairs.** The expected number of unordered pairs of positions at distance at most $k$ is $\binom B2/g\le B/32$. The probability that there are at least $B/2$ such pairs is at most $1/16$.

**2. Few balls through each word.** For a fixed word the number $Z$ of chosen balls containing it has mean $B/g\le1/16$. For independent variables $0\le Z_j\le b$ with $\sum_j\mathbb E Z_j\le1/16$, convexity on $[0,1]$ gives

$$
 \mathbb E\exp\left(\sum_j Z_j/b\right)
 \le\prod_j\left(1+(e-1)\mathbb E Z_j/b\right)
 \le \exp(1/(8b)).
$$

Apply this with $b=1$ to the indicators defining $Z$. The probability that any word has $Z\ge n$ is at most $2^n\exp(1/8-n)<1/4$.

**3. Far balls leave a point free on each sphere.** For each fixed $c$, let $Z_j$ be the fraction of $\Sigma(c)$ covered by the ball at position $j$, counted as zero if its centre has distance at most $k$ from $c$. Again $\sum_j\mathbb E Z_j\le B/g\le1/16$ by averaging over the sphere. Each $Z_j$ is at most

$$
 \eta=(n+1)e^{-k/18}.
$$

Indeed, for a centre at distance $d>k$, a uniformly chosen $k$-subset of flips from $c$ must include at least $d/2$ of the differing coordinates to reach its ball. First flip independently with probability $u=k/n<1/3$. For the number $Z'$ flipped among those $d$, the probability of $Z'\ge d/2$ is at most

$$
 \mathbb E 2^{Z'-d/2}=\left((1+u)/\sqrt2\right)^d
 \le (8/9)^{d/2}\le e^{-d/18}.
$$

Condition on exactly $k$ flips in all. That count is a mode by the binomial probability ratios, so conditioning costs at most $n+1$. This proves the bound. Apply the exponential estimate in step 2 with $b=\eta$. The probability of $\sum_j Z_j\ge1$ for any $c$ is at most $2^n\exp(-7/(8\eta))<1/4$. Here $\eta<1/(4n)$ for $k\ge1024$, since $4(3k+1)(3k+2)e^{-k/18}$ is already below one there and decreasing.

Thus a list satisfying all three requirements exists. Remove one endpoint of every remaining close pair until none remain. More than $B/2>g/64$ centres survive, at distances greater than $k$. The two upper bounds on coverage persist under removals. Use the surviving balls as $Q_j$. Let $I$ consist of their centres together with all words outside their union. Each $Q_j$ now contains exactly its centre from $I$. For any ball $Q(c)$ with no surviving centre inside, every surviving centre is far from $c$. Step 3 leaves a word of $\Sigma(c)$ outside the union, hence in $I$. This proves the transversal assertion.

This is a finite existence proof by counting. If a definite choice is desired, take the first list in lexicographic order passing the three requirements and always discard the later member of the first remaining close pair. All three tests use integer counts, with the sphere fractions having the same denominator. No sampled instance is needed.

## 4. The index graph and its supports

Use a Mycielski graph with independent twin classes. For context on this construction method see [Brandt, *Triangle-free graphs whose independence number equals the degree*](https://doi.org/10.1016/j.disc.2009.05.021). We give the full argument needed here.

For each word $u$ make $v-a$ originals $H_u$ and $a$ shadows $S_u$. Add a set $O$ of $a^2$ apices. Put $S=\bigcup_u S_u$. Join $O$ completely to $S$. On every edge $uz$ of $P$ join $H_u$ completely to $H_z$ and to $S_z$, and $H_z$ to $S_u$. There are no other edges. Take any $0\in O$. This is $J$, with

$$
 |J|=v^2+a^2,\qquad r=va.
$$

An original sees $a$ blocks of size $v$ each. A shadow sees $a(v-a)+a^2$ points. Every apex sees exactly $S$, and only apices have this neighbourhood. Triangles away from apices would project to triangles of $P$ and $S$ is independent. Two shadows have a common apex, an apex and an original have a common shadow, and two apices share neighbours. For nonadjacent pairs involving an original and no apex, a common original follows from diameter two of $P$, using any neighbour for equal underlying words.

For $U\subseteq V(P)$ write $H(U)=\bigcup_{u\in U}H_u$ and $S(U)=\bigcup_{u\in U}S_u$. **All** the supports are

| Type | Set | Parameter |
| --- | --- | --- |
| $\mathcal A$ | $S$ | none |
| $\mathcal A$ | $H(U)\cup S(U)$ | any maximum $U$ of $P$ |
| $\mathcal B$ | $O\cup H(U)$ | any maximum $U$ of $P$ |

To prove this and $\alpha(J)=r$, the represented originals have independent word set $U$, of size $s\le a$. Using any apex excludes shadows and gives at most $a^2+(v-a)a=r$, with equality as listed. Without apices the bound is

$$
 (v-a)s+a(v-|N_P(U)|).
$$

Here $N_P(U)=\bigcup_{u\in U}N_P(u)$. Set $V'=V(P)\setminus(U\cup N_P(U))$. Each neighbourhood of $P$ meets $V'$ in at most $a-s$ words by adjoining $U$, and the average is $a|V'|/v$ by regularity. When $0<s<a$ this inequality on the average is strict, since a vertex of $U$ gives zero. Hence $|N_P(U)|\ge(v-a)s/a$, strictly at intermediate sizes. The bound is at most $r$ and equality requires $s=0$ or $s=a$, with every available class filled. Maximality gives $V'=\varnothing$ when $s=a$. This proves the list.

Choose **one** shadow of each $u\in I$ for $T$. By §3 and the list this meets all of $\mathcal A$. For the selected balls use the paired supports

$$
 t_j=H(Q_j)\cup S(Q_j),\qquad b_j=O\cup H(Q_j).
$$

Only one member of $T$ occurs in $t_j$, the selected shadow of the centre. Each label of $J$ spoils at most $n$ choices of $t_j$, and an apex spoils none. Thus $\tau>g/(64n)$, since there are more than $g/64$ choices and $b_j\subseteq t_j\cup O$. This proves (2) at $h_k$ and every smaller positive budget. We have $1\le h_k<r$, and $h_k$ tends to infinity by §3. Given any requested $h$, take any $k\ge1024$ with $h_k\ge h$.

**Why simple replication would fail.** If every index belongs to an independent twin class of size at least two, every support and every neighbourhood is a union of entire classes. Thus $\mathcal P_S$ is empty for any choice of 0 and even (1) fails at $X=S,D=\varnothing$. Also one representative per class in $S$ already hits $\mathcal A$ at zero cost. This obstruction applies to our $J$. Selecting one active shadow per word of $I$ exploits the multiplicities without assuming the row must take all twins.

## 5. Core and the two kinds of private layers

We prove the transfer in §2. Fix $r,h,J,T$ as there. We use $r-1$ copies per forcing requirement and $r-1$ outside markers per core vertex, even for small $h$.

### Core

Take two pentagons sharing only their hub, with successive signs $01010$ and $10101$ starting from the hub. Add one fresh reference edge. For each of the ten rim edges use $r-1$ separate positive or negative senders to the common reference, prescribing equality or inequality as given by the word. Use [Forced §1](../../DegreeThree/Forced.md) with signal endpoint distance at least four. All interiors are private. Add three mutually nonadjacent roots each seeing just the same nine rim vertices at this stage. Discard forcing edges lying in no triangle. This leaves the constraints unchanged since such edges can be assigned freely. Neither signal can disappear, as flipping it alone in the sender would then preserve a good signing.

The core $Q$ is $K_4$-free. A clique using an interior point stays in one sender by separation, and the rim is triangle-free. Write $q=|Q|$, $\ell$ for its number of triangles, and $M$ for its nonroots. The sender assignments extend simultaneously on $M$. Every good signing there forces the ten signs up to global inversion. Within each sender, flipping the rim edge alone would spoil a split triangle. Its third vertex is private and both legs have the opposite sign. Thus there are at least $r-1$ distinct such centres for each rim edge in each signing.

A sign-$i$ edge forbids both spokes having sign $i$. Each hub value forces alternation to a failed closure on one cycle. Removing a clause leaves an intact odd cycle and a tree attached to it. Alternate the spoke values around the cycle except for a closing pair equal and opposite to the closing edge sign, then alternate along the tree. This verifies all ten removals and the five clauses of each sign. Already $M$ with any one root fails signing.

### An active layer

Here are the details of the shared selector from [Eight §3](../48-synthesis/Eight.md). Each active layer has fresh private set $Y_i$ and uses the same $Q$. Distinct private layers have no edges between them.

* Give each $v\in Q$ a marker $p_v$ seeing $v$. Use a full binary tree with one leaf per core triangle, joined to its three markers. At each internal node put an edge whose two ends respectively see all leaves in its two child subtrees. Write $V_*$ for this private selector. Its edges and marker contacts are bare.
* The safe cap on the selector with $Q$ is at most $q+\ell-1$. With $j>0$ selected leaves, exactly $j-1$ internal nodes have both children represented, by contracting unary branches in the selected subtree. Both endpoints are lost there. Any selected triangle leaf excludes its three markers, and safety excludes at least one vertex of that triangle. Thus at least one core-marker pair is empty. With no leaves use at most one per pair. For a triangle $H'$ its leaf, one compatible end per internal edge and every marker outside $H'$ give a set $D_{H'}$ of size $q+\ell-3$ inducing no edge together with $H'$ except the triangle itself.
* Partition $V_*$ into ordered coordinates $\Lambda$, all singleton except the three root markers, grouped together last. Use $V_P$ for the union of the parts in $P\subseteq\Lambda$. Adjoin $b_*$ independent extras per part to give groups $G_t$, where $b_*>|V_*|+12q+10$. Put $c_*=b_*|\Lambda|+q+\ell-1$. For each proper pattern $P\subsetneq\Lambda$ make an independent set $Z_P$ of size $c_*-b_*|P|-\alpha(V_P)$, taking independence in the selector. Assign one point per core vertex, splitting all surplus as evenly as possible among the three roots. There are more than $12q$ surplus points in each such set. A point assigned to $v$ sees $v$ and all of the first omitted group except $p_v$ if present.
* At each coordinate put a complete bipartite switch, with shores 0 and 1 each of size $l$ greater than the entire nonswitch order of this layer including $Q$. Group $G_t$ sees shore 0 there. Each point of $Z_P$ sees the shore opposite to the bit of $P$ at every coordinate. There are no further edges. At the first omission, a group and a point seeing it use opposite shores. The marker exception prevents a triangle at a core vertex. The groups are independent and all these added edges are bare.

Use identical parameters and put $\kappa=l|\Lambda|+c_*$. We need four properties.

**Cap.** A safe selection on $Q\cup Y_i$ has size at most $\kappa$. If any switch is empty this follows from the choice of $l$. Otherwise occupied shores prescribe a pattern $P$ of 1-bits. Only the groups in $P$ and, for proper $P$, the matching $Z_P$ can occur. For the full pattern apply the selector bound and count extras. For proper $P$ count at most $b_*|P|+\alpha(V_P)$ in the groups and at most $|Z_P|$ in $Q\cup Z_P$ by the assigned matching.

**Private covers.** Each $y\in Y_i$ belongs to a host-independent $\kappa$-set $T_i(y)\subseteq Y_i$ containing a neighbour of every core vertex. Use whole shores. For the full pattern take all extras and markers and one point per internal edge. For a proper pattern take the available extras, a maximum on $V_P$ and all of $Z_P$. All root markers can occur together in their group. The full, empty and individual coordinate patterns cover the groups and switches, and each $Z_P$ uses its own pattern.

**Disjoint response.** Fix a terminal signing and a side. Allow arbitrary edits within $M$ that preserve the side status of each rim edge. If $A$ is independent on $Y_i\cup M$ with the layer and its core contacts intact, there is a disjoint independent $\kappa$-set there. For any root, some opposite-sign rim edge $xy$ misses $A$. Otherwise assigning the side sign on the rim vertices of $A$ and the opposite sign elsewhere solves the spoke formula, since no present edge lies in $A$.

Choose the shore opposite a touched shore, and at an untouched switch choose 1 precisely when the row misses the group. The chosen shores and available groups miss the row. In particular if a touched 0-shore led to choosing 1, the row point on that 0-shore excludes the whole group. For a full pattern, at any root $a_0$ take $D_{\{a_0,x,y\}}$, the two points $x,y$, all extras and the chosen shores. This uses only the absent rim pair in $M$.

For a proper pattern use the private cover for that pattern. The only possible intersection is in $Z_P$. If any switch was touched, its row point excludes all of $Z_P$. Otherwise the first omitted group was hit. A conflict requires the row to hit this group just at $p_v$ and to contain a point assigned to $v$. For a nonroot replace that unique point by $v$, outside the row by the assignment edge. Its marker is omitted and no other chosen point sees it. For a root $v$ only the final group was omitted. The row misses all extras and all other root markers and touched no switch. Use the full pattern response at $v$, which omits $p_v$. These are all cases, even after other core edits.

**Link witness.** For a present rim edge $xy$ and any one of its opposite centres $z$, take the full pattern with $D_{\{x,y,z\}}$, all extras, full 1-shores and $x,y,z$. This gives $\kappa+1$ points whose only original side edge is $xy$.

### A passive layer

For each $i\in S\setminus T$ use a private $K_{\kappa,\kappa}$ with no core contacts. It has cap $\kappa$, the shore containing $y$ is its private cover $T_i(y)$, and an independent row misses a whole shore. Its response uses no core vertices. We will only count the core with an active layer or with the outside markers. In particular we will never use a passive cover to charge a class-to-core insertion.

## 6. Outer classes, exact cap and actual execution

Add an independent set $W$ of $r-1$ markers per core vertex, each seeing just that vertex so far. Write

$$
 w=(r-1)q,\qquad f=q+w+\sum_{i\in S}|Y_i|,\qquad C=rm.
$$

Here $f$ counts all nonclass labels including the roots, separately from the budget $h$. Use independent classes indexed by $J$, with complete joins on its edges, of sizes

$$
 |U_0|=m-w-1,\qquad |U_i|=m-\kappa\quad(i\in S),
 \qquad |U_j|=m\quad(j\notin S\cup\{0\}).
$$

All classes indexed by $S$ see all of $W$. Each $u\in U_j$ sees one prescribed private cover $T_i(y)$ in each $Y_i$ with $i\in S\cap N_J(j)$. These are all further edges. Use every tuple of choices, including the empty tuple when applicable, at least $f+2r+10$ times in each relevant class. Choose $m>f+2r+10$ large enough for these repetitions and fill surplus slots by repetition. All requirements are finite and independent of $m$ before filling the classes.

These added edges are bare. Two adjacent class indices cannot share a layer neighbour or both belong to $S$. Each prescription is host-independent and no class sees the core. No marker in $W$ sees more than one core point. Thus the host remains $K_4$-free, all marked edges are in $Q$, and the only marked neighbours of each root are its nine specified vertices.

### Size and pair

Any safe selection of size at least $C-2$ represents exactly $r$ classes forming a support $t$, since $(r-1)m+f<C-2$. It omits at most $f+2$ points in the represented classes in total. For every $i\in S\setminus t$, maximality supplies a neighbour of $i$ in $t$, and the tuple repetitions exclude every point of $Y_i$. Write $u_t$ for the omissions in the represented classes.

* For $t\in\mathcal B$ all layers are excluded. Match $Q$ into $W$ to bound the combined contribution by $w$. The total is at most $C-1-u_t$.
* For $t\in\mathcal A$ a represented $S$ class excludes $W$. At least one represented layer is active since $T$ hits $\mathcal A$. Sum the $\kappa$ bounds over $t\cap S$, counting $Q$ with every active layer. The total is at most $C-u_t$.

For every $t\in\mathcal A$ all its classes together with one private cover for each $i\in t\cap S$ form a host-independent $C$-set. This proves exact safe cap. Every top of an unedited side contains all points of the classes of a support in $\mathcal A$. Choose two disjoint rows each using one point per $S$ class, with no other contacts. They are independent and hit every top. Join the two new sites. At most one occurs in an independent set, so this is an unedited pair on every side.

### Liveness, both choices and stopping

Use the frozen marked graph and the recursion in [Trace19.lean](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean), especially `route_suffix`. A surviving root is live by taking a minimal noncolourable edge subgraph on that root with $M$. The witness must use the root since $M$ is colourable. No label outside $Q$ can be live. The live witness gives the size and energy bounds for any applicable witness floors by `trace_floor`.

Write $M'$ for marked degree into the current live set and $B'$ for bare degree into all remaining labels. By [Baseline](../../../Cap18Research/Lean134/sources/Baseline.lean) and [AdaptiveCap](../../../Cap18Research/Lean134/sources/AdaptiveCap.lean), the scores use integer differences. The first trial minimizes $2(C-8-B')-(M'-8)$ or equivalently maximizes payment $2M'+4B'$. The adaptive choice minimizes $2(C-8-B')-3(M'-8)$ or equivalently maximizes $3M'+2B'$.

On $Q$, $M'\le q-1$. All core points have the same marker and base assignment counts in active layers, equal bare contributions from $W$ and none from classes or passive layers. There is at least one active layer. Its surplus alone gives each root more than $3(q-1)$ extra bare contacts relative to each nonroot. All these bare contacts survive. Hence every tie at either maximum is confined to roots. With at least two roots the trial leaves a live obstruction, consumes **no** deletion, and the adaptive choice deletes one root and leaves another witness. With one root the first trial succeeds, as $M$ is colourable and there are no other marked edges to constrain the signing. This gives two nonterminal steps and the final deletion under the first branch of `StopRule`. It works for every tie resolution.

## 7. Lower bound for arbitrary final edits

Fix any terminal signing and one side. Consider any final old graph $K$ of distance at most $h$, triangle-free with $\alpha(K)\le C$. If a side nonedge has at least $h$ distinct common neighbours, it cannot be inserted. Its $h$ two-edge paths are edge-disjoint, requiring $h$ erasures besides the insertion.

### Protected pairs and damage

The following nonedges are protected in this sense.

* Within a class or between classes of nonadjacent indices use an adjacent or common adjacent class. Between $U_j$ and $Y_i$ for $j=i$ or $ji$ a nonedge, use such a class prescribing a cover through the given private point. Between different private layers use simultaneous prescriptions from $U_0$.
* Within $W$ use any $S$ class. Between $W$ and a class whose index occurs on a support through 0, use a common neighbouring $S$ class, by diameter two or directly at 0.
* Between an $S$ class and a point in $M$ use its $r-1$ markers in $W$. For an absent rim edge use its $r-1$ private opposite centres.

All class counts and repetitions exceed $h$. Define $D_1\subseteq S$ by recording each layer with a toggle inside $Y_i$ or between $Y_i$ and $M$. Define $Z$ by recording every index $j$ of an insertion between $U_j$ and $M$. Thus $Z\cap S=\varnothing$. Distinct recorded indices in these two lists cost distinct edits, so $|D_1|+|Z|\le h$. Edits within $M$, including a possible present rim erasure, are separate.

### Additional count for criterion A

Suppose $X$ is eligible and each edge of $E(X)$ already costs an erasure between those classes or between one of them and the layer of the other index. Write $D=x\cup D_1\cup Z$. Then

$$
 |D|\le |x|+|D_1|+|Z|\le e(X)+|D_1|+|Z|\le h.
$$

At least $c(D,X)$ edits are compulsory, none touching $W$ or internal to $M$. Indeed the first two terms $e(X)+|D|-|x|$ count the index edges and damage outside $x$. For each $j\in D\setminus(S\cup x)$ take one insertion $uv$ with $u\in U_j,v\in M$. For **every** $i\in N_J(j)\cap(S\setminus D)$ the cover prescribed to $u$ in $Y_i$ contains a neighbour of $v$, as all layers are active under A. That contact to $v$ survives since $i\notin D_1$. Triangle-freeness of $K$ forces an erasure from $u$ to $Y_i$. Distinct pairs $(j,i)$ force distinct erasures, outside the two damage lists and outside $E(X)$ since $j\notin X$. This sums the charges for simultaneous insertions, including when they share the core endpoint. Extra insertions at a repeated index can only consume more budget.

Under criterion B we use only the direct count $|D_1|+|Z|\le h$. There is no charge through a passive cover.

### A present rim edge cannot be erased

Suppose $xy$ is erased. Under A apply the additional count to **$X=S$**, eligible with empty $x$ and no index charges. Here $D=D_1\cup Z$ and $c(D,S)\le h-1$ because the rim erasure is internal to $M$. By (1), $|L(D)|<r$, so some $t\in\mathcal P_S$ misses $D$. Under B take $t$ from (2) for $D=D_1\cup Z$.

In either case $t$ has exactly one active layer. In it use the link witness for $xy$ and a centre $z$ with neither leg inserted. There are $r-1$ choices and at most $h-1$ insertions, each spoiling at most one centre by its legs. The erased pair and those two legs are the only core pairs used. Add all classes of $t$ and a private cover for each represented passive layer. The layers and their core contacts are intact, $t$ avoids $Z$, and all other required cross pairs are protected. We get an independent set of size $C+1$ in $K$, a contradiction. Thus all rim statuses required by the disjoint response are preserved.

### Project a candidate row

Let $A\subseteq F$ be any independent row in $K$ hitting all its tops. Let $R$ be the indices of classes met by $A$. Form $X$ from $R$ by adjoining every $i\in S\setminus R$ for which **each** $j\in R\cap N_J(i)$ suffered an erasure between $U_j$ and $Y_i$. An empty list qualifies.

Every edge of $E(X)$ costs an erasure of the kind above. For two original indices in $R$ use row independence. For an added index use its defining condition, since added indices are pairwise nonadjacent. One old erasure can account for only one unordered index pair. Thus the **union** of the index edge sets for any number of rows on this $K$ has size at most $h$.

If $t\in\mathcal A$ misses $X$, take all its classes. For every $i\in S\cap t$ choose $j\in R\cap N_J(i)$ with no erasure from $U_j$ to $Y_i$, and choose $u\in A\cap U_j$. Its prescribed cover in $Y_i$ lies in $N_K(u)$, so misses $A$ and is independent even if there were edits within $Y_i$. These covers join the classes and one another independently by the protections. This is a missed top. Therefore $X$ is eligible.

### The row misses $W$

If $A$ meets $W$, at least $|R\cap S|$ distinct erasures to $W$ are needed by row independence.

Under A use $D=x\cup D_1\cup Z$ as above. Each $i\in S\setminus R$ must lie in $L(D)$. Otherwise a support in $\mathcal P_S$ through $i$ avoiding $D$ would avoid $R$, since $R\setminus S=x$. Its one layer is intact. The disjoint response there joins all its classes by protection and avoidance of $Z$, giving a missed top. Thus $|R\cap S|\ge r-|L(D)|$. Including the separate erasures to $W$ costs at least $c(D,X)+r-|L(D)|>h$.

Under B every support $t$ paired as in (2) must meet $D=R\cup D_1\cup Z$. Otherwise take all classes of $t$, the disjoint response on its sole active layer and a disjoint shore in each represented passive layer. All these layers are intact. Only the active response may use $M$. There is no insertion from the represented classes to $M$ and all remaining cross pairs are protected or intact. This gives a missed top of size $C$.

Therefore, even without assuming a contact to $W$, the genuine class contacts satisfy

$$
 |R\cap S|\ge \tau-2e(X)-|D_1|-|Z|
$$

by (3) since $R\setminus S=x$. If the row met $W$, the erasures to $W$, index charges and damage edits would all be separate, giving

$$
 h\ge |R\cap S|+e(X)+|D_1|+|Z|\ge \tau-e(X)>h.
$$

This counts actual contacts even when projected indices were added for free.

### Two rows force adjacency

For any two candidate rows, the union charge under A or the consequence of (2) in §2 under B gives a common missed support in $\mathcal B$ for the projections, repetitions allowed. All its classes and all of $W$ form a protected independent $(C-1)$-set in $K$ missing both rows. The sites must be adjacent. Three rows force a triangle, ruling out any triple and hence any larger gain by restriction. The argument allows simultaneous reselection of the sign, all rows and all new edges, and every mixture of insertions and erasures within budget.

## 8. A common finite upper witness

Keep the adjacent pair from §6. Choose a fresh representative in each class with index in $\{0\}\cup S$, all different from the two rows' points. Erase exactly the $r$ bare star edges between the representative at 0 and the others. Add the third vertex with exactly these $r+1$ representatives as its row and no edge to the other two sites. The row is now independent, so the graph is triangle-free.

At most two new vertices can occur in an independent selection. If its old part uses both endpoints of an erasure, set aside all $r+1$ representatives. The selected leaf excludes the rest of $U_0$ and the selected centre excludes all remaining $S$-class points. The remaining represented class indices are independent and may be augmented by 0, so number at most $r-1$. The entire selection has size at most

$$
 (r-1)m+f+(r+1)+2<C.
$$

Otherwise its old part was independent before the edits. It suffices to check old sizes at least $C-2$. For $t\in\mathcal A$ every selected new vertex forces a distinct omission in the represented classes since the rows are disjoint and all meet those classes. For $t\in\mathcal B$ the unit of slack pays for at most one of the adjacent pair, and the third vertex forces an omission at 0. The bounds of §6 therefore pay every trace, including the empty new part and old sets not lying in a larger independent set. This finishes both transfers.

### A shorter star and the growth exponent

In fact the star needs just the leaves indexed by **any** subset $S'\subseteq S$ hitting $\mathcal A$. Use the same pair and take the third row at 0 and $S'$ only. In the damaged case the centre still excludes all other $S$ points, including the entire classes omitted from the star. In the other case the third row still meets every represented support. The preceding proof works unchanged with at most $r+1$ representatives set aside.

For §4 choose a hitting set of size at most $\lceil gn\rceil$ for the radius-$k$ balls in $P$. Indeed that many uniform independent draws miss a fixed ball with probability at most $\exp(-n)$, and $v\exp(-n)<1$. Take one shadow per distinct word drawn in a successful list. This hits $\mathcal A$ by the complete support table, whether or not these shadows are active. Thus, writing $\pi$ for the minimum cost on either individual side or the minimum over the sides, we have for the hosts with budget $h_k$

$$
 \frac{g}{128n}<\pi\le \min\{r,\lceil gn\rceil\}.
$$

The lower strict inequality uses integrality. Since $n=O(\log r)$, the ratio is $O((\log r)^2)$. By the two estimates on $a$ in §3,

$$
 \log g=k\log(32/27)+O(\log k),\qquad
 \log r=k\log 54+O(\log k).
$$

This proves the stated exponent uniformly in sufficiently large $m$ and in the signing and side. It is an exponent in the **index degree**, with no comparable growth claim in the host order.

## 9. Scope, provenance and hand-off

**For synthesis.** Use criterion B of §2 with the family of §§3–4 and the construction of §§5–8. The common missed near survives unbounded budgets for a fixed debt three. In this family the two explicit bounds in §8 determine the growth exponent. Exact prices along the sequence remain open. For the original all-active projection a first open implication is whether (1) together with the other two tests holds for unbounded budgets. The twin obstruction in §4 explains why this proof changes the layers.

The theorem concerns actual adaptive executions. Removing the common hub alone also makes the host signable. Restrict a terminal signing off the hub and solve each remaining spoke formula separately by clause minimality. No triangle uses two roots. Thus the minimum signing deletion distance is one. The $r$-erasure witness already gives a triangle-free comparison on the full host order. No claim about a minimum-marked first failure, the unrestricted Ramsey-relative bridge, or a numerical endpoint follows.

**Inputs and status.** Refreshed [research/rr-48-synthesis](https://github.com/Drefetr/open-math-agents/tree/ef91ca1297a9101534ebece183f110f9645d2282/RamseyRelative/Parallel/48-synthesis) at `ef91ca1297a9101534ebece183f110f9645d2282`, identical to the reference with no intervening changes. The GitHub connector provided the isolated branch and pinned reads. Earlier inputs were [41 §§1–6](https://github.com/Drefetr/open-math-agents/blob/736e4dd701197677d71b6e7b4c063487752edb1f/RamseyRelative/Parallel/41-third/README.md), [42 §§1–5](https://github.com/Drefetr/open-math-agents/blob/b977a2328d2517c5e5c26a9364b3577724e7eb33/RamseyRelative/Parallel/42-resistance/README.md), [44 §1](https://github.com/Drefetr/open-math-agents/blob/83df292fb125e48f99f0a7de09a2853d9714146d/RamseyRelative/Parallel/44-links/README.md) and [Links §1](https://github.com/Drefetr/open-math-agents/blob/83df292fb125e48f99f0a7de09a2853d9714146d/RamseyRelative/Parallel/44-links/Links.md). The new proof uses no search output or solver assumption. There is no new kernel-checked result. Earlier reports were read directly at their pins.

**Finite control only.** I replayed the 35-index check in a temporary directory from the pinned synthesis files with Bash, g++ 14.2.0, Python 3.12.16 and GNU coreutils. The [wrapper](../48-synthesis/projection.sh) limits virtual memory to 1 GiB, compilation to 60 s, C++ enumeration to 120 s and independent Python verification to 240 s. Output matched [Projection.txt](../48-synthesis/Projection.txt) and [Verify35.txt](../48-synthesis/Verify35.txt) exactly, including 4,568 eligible masks, 176,525 compatible pairs and the independent pass over 10,435,596 unordered pairs with repetition. The final lookup printed `145117200`. The C++ code generates by increasing labels. The Python code branches on uncovered supports and compares the whole list. No infinite-family assertion depends on this check.

From the pinned repository root, reproduce with

~~~bash
set -euo pipefail
d=RamseyRelative/Parallel/48-synthesis
bash "$d/projection.sh"
(ulimit -v 131072
 timeout 5s grep -Fx 145117200 "$d/Eligible.txt")
~~~
