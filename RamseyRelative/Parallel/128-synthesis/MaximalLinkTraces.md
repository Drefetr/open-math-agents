# Maximal selections or an ordered sequence of link matchings

The [trace core](TraceCore.md) concerns near-maximum selections. Exponentially many such selections can come from deleting points of just one maximum. Here the selections are **inclusion-maximal in the actual remainder**. The proof uses the same link at several recovery depths. A single depth need not repay the deletion.

Suppose a survivor has deficit $d$ at least a fixed positive fraction of the recovery bill, and $d$ grows. Then:

* At a bare centre, or one whose triangle link has bounded maximum degree, there are $\exp(\Omega(d))$ maximal selections of deficit below $d/2$, separated by $\Omega(d)$ on that link including bare neighbours.
* For an arbitrary centre, either there are $\exp(\Omega(d^{1/2}))$ such maximal selections separated by $\Omega(d^{3/4})$, or there are $\Omega(\log d)$ ordered matchings of size $\Omega(d)$ in its triangle link. Each matching lies in one actual maximal selection. **No earlier matching edge has both ends among the endpoints of a later matching.** In particular the link needs $\Omega(d\log d)$ distinct triangle edges in this alternative.

The theorem also works after any prescribed further $O(d)$ deletions avoiding the centre. Constants may depend on this allowance. Neither alternative alone contradicts Ramsey order.

## 1. Finite recovery from a bounded-degree subgraph

Let $H$ be four-clique-free, of safe rank at most $c$, and let $E$ be a bill such that adding more than $E$ sites at cap $c$ is impossible. Take $G$ of maximum order at the least failing cap $C$, $H=G-Y$, $c=C$, $E=|Y|$. Alternatively, if $c=s(H)<C$ use $E=M(c)-|H|$ by smaller-cap comparison. Here $M(b)=R(3,b+1)-1$. Safety in $H$ excludes bare edges and triangles, recomputed in $H$. At $x\in H$ put
$$
 d=c-\max_{S\ni x}|S|,\qquad N=N_H(x),\qquad L=H[N].
$$
Each inclusion-maximal safe $T$ with $c-|T|<d/2$ misses $x$. Its blockers are the isolates of $L$ in $T$ as singletons and edges of $L[T\cap N]$ as pairs. Every transversal of these blockers has size at least $d-(c-|T|)+1>d/2$ by inserting $x$ after its removal.

Fix an integer $D\ge1$ and **one** subgraph $F\subseteq L$ of maximum degree at most $D$. Allow all original singleton blockers but only pairs belonging to $F$. Assume each such $T$ has $r=\lfloor d/16\rfloor$ disjoint allowed blockers. We call this the coverage condition. Fix a power of two $P\ge2$, and put
$$
 u_p=\left\lfloor\frac{r}{8Dp}\right\rfloor
 \quad(p=2,4,\ldots,P),\qquad u_{2P}=0
$$
where the last value is a convention for the lowest step. Require $u_P\ge1$. Let $K$ be the largest number of these maximal selections with pairwise symmetric differences on $N$ greater than $u_P$. Write $M_p(b)$ for the maximum order of a triangle-free $p$-colourable graph with independence number at most $b$.

**Finite test.** At least one of the following holds:
$$
 \boxed{\quad KP\exp\left(-\frac{r}{96D^3P^2}\right)\ge1
 \quad\text{or}\quad
 \sum_{p=2,4,\ldots,P} M_p(u_p-u_{2p})\le E.\quad}                    \tag{1}
$$
Failure of both inequalities constructs an order gain.

**Assigning rows.** Take a maximal separated family, so every relevant $T$ differs from a representative on at most $u_P$ contact points. Choose a list of $r$ disjoint allowed blockers at each representative. For fixed $p$ assign each bare neighbour an independent uniform colour in $[p]$. Give each edge of $F$ an independent continuous uniform priority and an independent uniform colour. Keep the edges whose priority is smallest among all edges meeting them, including themselves. These form a matching. Assign both ends of every kept edge its colour. Leave all other points unassigned.

For one representative and one colour count the listed singletons with that colour and the listed edges kept with that colour. Call this count $X$. Each listed edge competes with at most $2D-1$ edges including itself, so $\mathbb EX\ge r/(2Dp)$. The count depends on at most $3rD$ independent variables, the competing priorities and the listed colours. A priority change affects at most two listed edges by their disjointness. A colour change affects at most one item. Thus
$$
        \Pr(X<2u_p)\le \exp(-r/(96D^3p^2)).                          \tag{2}
$$
For detail, expose the variables in order. Each conditional expectation increment has conditional range of length at most two. Its conditional exponential moment at parameter $\lambda$ is at most $\exp(\lambda^2/2)$, since the second derivative of the log moment generating function is a tilted variance at most one on such an interval, and the increment is centred. Multiplying and optimizing bounds a lower deviation $w$ by $\exp(-w^2/(6rD))$. Use $w=r/(4Dp)$.

If the first inequality in (1) fails, the union bound gives an assignment with $X\ge2u_p$ for every representative and colour. Choose it separately at each depth. Each actual relevant $T$ retains at least $u_p$ whole blockers per colour because its difference from its representative costs at most $u_P$ disjoint blockers. **This surplus pays for extension to maximality.** Any safe $S$ with $c-|S|<u_p$ extends to a relevant maximal $T$ by adding fewer than $u_p$ points. At least one whole blocker per colour remains in $S$.

**Installing all levels.** Use the colour rows at depth $u_p$ on a template realizing $M_p(u_p-u_{2p})$. Give a site all the neighbours in its colour row. Put no edges between levels. Adjacent sites have disjoint rows, hence their edge is bare. The rows lie in $N$, so no old bare edge gains a tip and no four-clique is created. A bare neighbour in a row stays isolated there. A listed pair in a row forms a triangle with its site. Thus even one used site at that level forces old deficit at least $u_p$. The total number of sites a safe selection uses is bounded by the sum of independence budgets through its highest used depth, at most that depth. This proves (1) in the original host by [layered recovery](LayeredRecovery.md). The graph $F$ is used only for assigning contacts.

## 2. What failure of coverage gives

If no $F$ of degree at most $D$ satisfies coverage, start with no edges. For $D+1$ successive steps take a relevant maximal $T_i$ with fewer than $r$ disjoint allowed blockers for the union of previous matchings. The union has maximum degree at most $D$ when queried. Take a maximal disjoint list of these allowed blockers and remove all their points from $T_i\cap N$, fewer than $2r$ points. This hits all bare blockers there and every old matching edge there. The remaining full blocker system still needs more than $d/2-2r$ points in a transversal. It consists only of pairs, so a maximal matching has size greater than $d/4-r$. Keep $\lfloor d/8\rfloor$ of them as $B_i$.

This proves the ordered assertion, with a little more information. In the **whole** $T_i$ the earlier matching edges and the bare blockers have a common cover of fewer than $2r$ points. The $T_i$ are distinct since each earlier one contains a full earlier matching. The $B_i$ are edge-disjoint. This is not an assertion of induced matchings in the full link. All subsequent edges and unused edges remain present.

One can also take the contrapositive without constructing any matchings. If the link has a vertex cover of size below $\lfloor d/8\rfloor$, or fewer than $(D+1)\lfloor d/8\rfloor$ edges, this alternative is excluded. Bounded maximum degree directly gives coverage by taking the whole link and using the transversal lower bound.

## 3. Rates at Ramsey order

Write $E\le A d$ for fixed $A>0$. By [the colour-class estimate](LayeredRecovery.md#2-measuring-the-entire-profile), $M_p(b)\ge c_0pb$ for $1\le p\le b/\log(2b)$ with an absolute $c_0>0$. This follows by taking the largest colour classes of a triangle-free Ramsey extremizer, using [classical Ramsey growth](https://arxiv.org/abs/1302.6279) to colour it greedily in $O(b/\log(2b))$ colours.

For fixed $D$, take $P$ a sufficiently large constant power of two depending on $A,D$. The increments $u_p-u_{2p}$ are at least $u_p/2$, hence at least $r/(32Dp)$ for large $d$. Each summand pays at least $c_0r/(32D)$, so the sum exceeds $E$. Under coverage (1) forces $K\ge \exp(\Omega_{A,D}(d))$ with separation $\Omega_{A,D}(d)$. For every fixed requested length of the matching sequence one can use this argument with that fixed degree budget as well.

For the growing version choose $P$ the largest power of two at most $d^{1/8}$, and $D=\lfloor \gamma\log d\rfloor$ for sufficiently small $\gamma=\gamma(A)>0$. The colour-class estimate applies uniformly since $P^2 D\log d=o(d)$. The sum is at least $c_0r\log_2(P)/(32D)>E$ for large $d$. Thus coverage gives
$$
 \log K=\Omega_A(d^{3/4}/\log^3 d),\qquad
 u_P=\Omega_A(d^{7/8}/\log d).                                       \tag{3}
$$
Otherwise Section 2 applies. The opening statement weakens both powers for readability.

Any further prescribed deletion $Z$ avoiding $x$ preserves the argument with cap $c$ unchanged and bill $E+|Z|$. Intrinsic safe sets of the new remainder were safe before, so the deficit at $x$ cannot decrease. If $|Z|=O(d)$ then the new bill is still at most a constant times the new deficit. The new maximal selections need not extend to maxima of the original graph. All conclusions refer to the actual remainder queried.

## 4. Simultaneous patterns and external blockers

Let $n_x=|N|$. If $K>\sum_{i=0}^{b-1}\binom{n_x}i$, some $b$-point set $B\subseteq N$ realizes every inclusion pattern in the **same separated family**. Indeed a family of subsets shatters at least as many sets as its own cardinality, where shattering means realizing all patterns. To see this split on one coordinate and project it away. Every set shattered by the union of the two projected families stays shattered. Every set shattered by their intersection is also shattered with the coordinate appended. Induct and use inclusion-exclusion for the two cardinalities, starting with the empty ground set.

For example in the fixed-degree case this gives $b=\Omega_{A,D}(d/\log(2+n_x/d))$ as $d$ grows, with at least one coordinate whenever $K>1$. This follows from $\sum_{i\le j}\binom{n_x}i\le(en_x/j)^j$ for $1\le j\le n_x$, by taking a sufficiently small constant times the stated quantity and rounding down. The binomial bound follows by weighting terms with $(j/n_x)^i$. Here $n_x>d/2$ by the blocker bound at any one of the relevant maximal selections.

When $x$ has only bare contacts there is a concrete external consequence. For $v\in B$ take the maximal selection realizing $B-\{v\}$. Maximality gives a singleton or pair $P_v$ in that selection which with $v$ forms an actual forbidden clique. Since $N$ is independent and $x$ absent, $P_v$ lies outside $N\cup\{x\}$. It cannot block any other point of $B$, as all those points occur in this same selection. Thus the $P_v$ are distinct private blockers. More generally for every omitted subset, its points have simultaneous blockers in a single selection, each avoiding blocking every included point. These blockers may intersect, and the private choices from the one-omission patterns need not coexist.

### Separation on both sides at a bare centre

In the bare case one can require linear separation on the exterior as well. Use $D=1$ and the same fixed $P$ making the sum in (1) exceed $E$. For each $p$ restrict the representative search to maximal selections of deficit below $u_p$ and take separation greater than $4u_p$. All listed blockers are singletons. Their expected count in each colour is $r/p\ge8u_p$. The same exponential moment estimate gives failure probability at most $\exp(-r/(96p^2))$ for the target $5u_p$, since the gap is at least $r/(4p)$. Paying $4u_p$ for differences and fewer than $u_p$ for extension still works. If every level admitted a separated family of maximum cardinality below $\exp(r/(96p^2))/p$, every level could be installed. Hence some one level forces at least this many separated maximal selections.

For any two of that family, orient them as $T,S$ so $B=(T-S)\cap N$ has size greater than $2u_p$. Every forbidden clique in $S\cup B$ has exactly one point of $B$ by independence of $N$. It also has a point of $S-T$ outside $N$ by safety of $T$. Project each clique to its point in $B$ and **any** such exterior point. A vertex cover of the projected graph leaves a safe subset of $S\cup B$, so has size at least $|B|-(c-|S|)>u_p$. Bipartite matching duality therefore gives more than $u_p$ disjoint actual contacts into $(S-T)-N$ for every projection. Thus each pair differs linearly outside the link too, with a matching witnessing that change. Different pairs need not share a matching.

## 5. Why maximality matters

Take the windmill with $l$ triangles sharing only $x$. Then $c=2l$, $d=l-1$, and the link is a matching. The only maximal selection of deficit less than $d/2$ is the whole link, but it contains exponentially many different near-maximum selections. Partition the $l$ edges as evenly as possible over $p$ colours. Each row gets at least $\lfloor l/p\rfloor$ whole edges. Using depths $\lfloor l/p\rfloor$ for dyadic $2\le p\le l^{1/3}$ as above gives $\Omega(l\log l)$ sites at the original cap. The full link still attains the cap. A deletion experiment starts with $d$ extra independent sites on the full link. Deleting them and installing the levels gives a strict gain for large $l$. This family lies below Ramsey order.

[Checks](maximal_link_traces.py) test the marked windmill, the random priority estimate on disjoint lists and the ordered extraction. The open issue is to exclude both alternatives in a maximum-order failure, or force a suitable large deficit. Maximal selections can have positive deficit. No claim of exponentially many maximum sets follows.
