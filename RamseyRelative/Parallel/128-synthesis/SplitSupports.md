# Which old edges can survive a paired split?

[PairedRecovery](PairedRecovery.md) pays for bases of maximal selections. Here the test is on the actual old part of an excess. One support requirement can cover arbitrarily many different selections. There is also a deterministic simplification of the proposed wiring, valid before taking any probabilities.

## 1. A common tip for an entire component

Let $H$ be a four-clique-free graph of safe rank at most $C$. Safety excludes bare edges and triangles. Split an independent set $X$ of $r$ owners into pairs of adjacent sites in a triangle-free template $Q$ on $2r$ vertices. Write $b=\alpha(Q)$ and $W=V(H)-X$. Keep $H[W]$. Each $v\in W$ is awarded to at most one site whose owner sees it in $H$, with abstention allowed. Join each site to its awards. As in [the split construction](PairedRecovery.md#6-decoding-in-the-original-remainder), the output is four-clique-free, template edges are bare and bare edges on $W$ stay bare.

Call an edge on $W$ **exposed** if its nonempty set of original common neighbours lies entirely in $X$. Call it **persistent** if it has a common neighbour in $W$. Both definitions use $H$, before awards.

For an output excess take its old part $T$ and retain just $d+1$ selected sites $J$, where $d=C-|T|$. Then $T$ is safe in $H$, $0\le d<b$ and $J$ is independent. Each connected component $U$ with an edge in the exposed graph on $T$ must be awarded in full to **one** site outside $J$ whose owner sees all of $U$.

Indeed each exposed edge in $T$ needs a new tip or it is bare. A selected tip would make a forbidden triangle. Consecutive edges must use the same site because their common point receives only one award. In particular, even a path whose edges have nonempty but collectively disjoint tip lists can never survive intact. The test also works on any connected subgraph of exposed edges. Extending $T$ to a maximal selection before applying it would be invalid.

## 2. Strip redundant contacts simultaneously

In each installed row $R$ keep precisely

* the isolated points of $H[R]$, and
* both ends of every persistent edge of $H[R]$.

**Every safe selection after stripping was safe before stripping.** No old bare edge or bare site contact disappears, since bare site contacts are exactly the isolated row points. A destroyed triangle had one site and an old edge with a removed endpoint. That edge was exposed, and now becomes bare because no other site could have supported it. These observations account for every former forbidden set. The operation is idempotent since persistent edges and isolated points survive.

Consequently, when testing existence of a successful allocation it suffices to consider rows of this form. In a stripped output every endpoint of a restored exposed edge needs a persistent partner **in the same row**. These partners need not be selected. An exposed component $U$ can thus use only owners in
$$
 A(U)=\{x\in X: U\subseteq N_H(x),\
 \forall v\in U\ \exists w\in W\cap N_H(x)\text{ with }vw\text{ persistent}\}.
$$
In particular the whole component fails if one endpoint has no such partner at any common owner. If all old row edges at an owner are exposed, its two rows can be taken independent, even for an odd link.

## 3. A shared probability budget

Independently at each point $v\in W$ give site $s$ probability $p_{vs}\ge0$, zero for ineligible awards, with $\sum_s p_{vs}\le1$. Strip after awarding. Consider all candidate pairs $(T,J)$ from Section 1 satisfying the size, original safety and independence tests. The following partial records can be shared by any number of pairs.

* Specify disjoint connected exposed subgraphs with vertex sets $U$ of size at least two in $T$. Specify any $J_0\subseteq J$. For each $U$ use the factor
$$
 c_U=\sum_{s\notin J_0:\ \mathrm{owner}(s)\in A(U)}
             \prod_{v\in U}p_{vs}.
$$
* Outside their union, for any selected sites $s\in J$ specify lists of blockers in $T$ at their owners. These are original bare neighbours as singletons or adjacent pairs of neighbours. Let $q_s$ be the probability that an independent Bernoulli subset with marginals $p_{vs}$ on the listed points contains no whole listed blocker. For disjoint blockers within one list this is $\prod_B(1-\prod_{v\in B}p_{vs})$.

A record applies whenever the stated inclusions hold. Its cost is
$$
                       c=\prod_U c_U\prod_s q_s.                   \tag{1}
$$
Allow empty products. Impossible component records cost zero.

**Recovery test.** Give records nonnegative weights covering each candidate pair to total weight at least one. If $\sum \lambda c<1$, some single stripped output has rank at most $C$ and order $|H|+r$.

**Proof.** An actual excess requires each indicated component award already in the raw draw. Choices of site for a given component are mutually exclusive and separate components use independent points. Also the excess was safe before stripping. Thus no specified site won a whole blocker in the raw draw. These avoidance events use points outside the indicated components. Across sites their joint probability is at most the product by [the exclusive-award argument](PairedRecovery.md#5-splitting-every-owner), valid also with abstention. Thus the necessary event for a record has probability at most (1). On failure the total weight of occurring events is at least one. Take expectations.

Equivalently, if every draw fails, choosing one actual excess per draw gives a probability law on candidate pairs under which **every** record has mass at most (1). This includes records chosen after the law is known. For instance, if each point sees at most $D$ owners and eligible site probabilities are $1/(2D)$, any fixed exposed tree on $u$ points occurs in $T$ with probability at most $(2D)^{1-u}$, since $|A(U)|\le D$. This bound has no factor for the number of extensions of the tree or the number of site selections. One can use a different law for each allocation experiment.

### Charging partners without double counting

There is a sharper version of (1). For a component and prospective site $s$, choose any subset of points $v\in U$ without a persistent partner inside $U$. Put
$
 P_{vs}=\{w\in W-U: vw\text{ persistent},\ w\in N_H(\mathrm{owner}(s))\}.
$
Require the chosen lists to be disjoint for this site, outside all recorded components and blocker points. Also require disjointness across distinct components for every combination of prospective sites. Inside the sum defining $c_U$, multiply the term for $s$ by
$
                  \prod_{v\ \mathrm{chosen}}
                \left(1-\prod_{w\in P_{vs}}(1-p_{ws})\right).
$
The full list is needed for each chosen point. Condition on the component awards and apply independence to the remaining disjoint lists. This pays only for a necessary partner in the raw draw.

In particular for one exposed edge $uv$ alone, use both endpoints automatically. The two lists are disjoint since a common member would tip $uv$ in $W$. At uniform probability $p$ and with both list sizes at most $a$ at every eligible site, the edge costs at most $2|A(\{u,v\})|a^2p^4$. The two persistent edges used also need distinct old tips in $W$, again because $uv$ is exposed. Thus even one surviving edge can require four physical awards. The [checks](split_supports.py) include a row path with separate old tips at its ends where this survival really occurs.

At maximum order $L(C)$, delete any $k$ points to form the intrinsic remainder $H$ and use $r=k+1$ independent owners whenever available. Restoring the deleted points cannot invalidate a safe selection of the remainder. The recovery test would exceed $L(C)$ by one, so the law is compulsory for every such experiment. This step uses no assumption that the remainder has the original rank.

## 4. Connected controls with two different payments

Take a cycle on $m\ge3$ independent owners (the cycle indexes gadgets only). For each oriented cycle edge $ij$ add a separate path $a_e b_e c_e$. Join $i$ to $a_e,b_e$ and $j$ to $b_e,c_e$. Add $t\ge1$ separate bare squares $x_f u_f w_f v_f x_f$, with $x_f$ another owner each. Join every $w_f$ to one fixed middle point $b_1$. These bridges are bare. All triangles are the indicated path triangles.

The rank is $C=3m+2t$. Each selected cycle owner forces an omission on its outgoing path, and each square contributes at most two. Equality holds on all paths and all square leaves $u_f,v_f$. Deleting all owners leaves intrinsic rank $2m+2t$ by the path endpoints and square leaves. Thus plain disjoint Ramsey replacement of this opening at the available cap $m$ cannot even restore order when $m+t>M(m)$.

Use just the owner matching as template. Regardless of path awards, no whole path can survive because its two exposed edges have different unique owners. This pays for all $m$ cycle sites that can be selected. Award $u_f,v_f$ to opposite sites of $x_f$. Each square becomes a bare pentagon, paying for its own selection. The output therefore gains $m+t$ vertices at unchanged cap. Equivalently, any remaining candidate pair after excluding whole paths must select a square site with its awarded leaf, a zero-cost avoidance record in (1).

In contrast, requiring both sites of every owner to win a whole original blocker on the displayed maximum is impossible. All cycle blockers there use a middle point, with just $m$ such points for $2m$ sites. Thus neither this full-blocker test nor plain replacement of the **same** opening explains the gain. The controls are below Ramsey order and smaller openings may already pay. The unresolved case is a maximum-order graph sustaining the simultaneous laws, in particular through selections avoiding exposed edges altogether. No bound here rules out that case.
