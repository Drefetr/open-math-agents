# A repeated row without the bipartiteness assumption

[PairRelays](PairRelays.md) paid to remove cross edges and odd cycles before selecting an independent row. Allowing a marked row removes both preliminary requirements. There is an exact path test for preserving the return, including edges that lose all their old supports. **An odd component untouched by the forced choices may be kept whole.** In a maximum-order extremizer chosen by twin classes, the path obstruction has a strict price even when the new row introduces many marks.

## 1. The row and the extremizer

Take a four-clique-free graph $G$ of safe cap $C$. We may use positive integer vertex weights $w$ throughout, meaning independent twin classes with complete adjacency over edges. The ordinary graph has weights one. A safe set contains no triangle or bare edge. With all weights positive, projection and full lifting give exactly the weighted safe rank.

Take a nonempty safe set $J$ and put
$$
 d=C-\max_{S\supseteq J} w(S-J),\qquad \delta=d-w(J)
$$
using originally safe $S$. Pay $Y$ disjoint from $J$ and put $H=G-(J\cup Y)$, $P=N_G(J)\cap V(H)$. Install $d$ independent sites with a common row $R\subseteq P$, joining each to every member of each class in $R$. Impose two requirements.

1. $R$ contains no **original** forbidden clique. This prevents a four-clique at a site and keeps all surviving original bare edges bare.
2. Every safe selection using a site can replace the sites by $J$ in $G$, keeping its entire exterior.

The order gain is $\delta-w(Y)$. The first requirement suffices for original safety of any selected exterior. With a site the second bounds exterior order by $C-d$. More generally install $d-j>0$ sites for a drop $j$ if every safe exterior with **the installed supports present** has weight at most $C-j$. Intrinsic rank before adding sites can underestimate that exterior rank.

At a least failure first maximize order, then **minimize the number of distinct open neighbourhoods**, and finally minimize edge count. Take the quotient by identical open neighbourhoods, weighted by class size. This is a fresh extremal choice. No minimum-mark assumption is used. For every safe $J$ of at least two quotient vertices the two requirements imply
$$
                          w(Y)\ge\delta+1.                           \tag{1}
$$
Indeed a tie in order removes at least two classes and installs just one. Every surviving old class stays a twin set, since contacts are classwise. Mergers only help. The order-gain test itself works without extremality.

## 2. Exact forced choices

Let $F$ be the singleton traces on $H$ of original forbidden cliques contained in $J\cup V(H)$ meeting both parts, identifying singletons with their vertices. Let $E$ be the pair traces that have a supporting tip in $H$. Here a pair trace is always an edge. A trace bare in $H$ is deliberately left out of $E$.

A contact to a row isolate is bare. Two selected endpoints of an edge inside the row are forbidden with any site. Thus, subject to requirement 1, requirement 2 is equivalent to

* every point of $F$ is a row isolate,
* each $ab\in E$ has a row isolate as an endpoint or has both endpoints in the row.

Necessity follows by testing the singleton or the supported pair with one site. A pair not in $E$ either stays bare or gains a site as a tip, in which case the site forbids selecting both endpoints with it. This proves sufficiency, including support changes.

Give each $a\in P$ two literals $a^+$ and $a^-$. They mean respectively **forced row isolate** and **omitted**. They need not exhaust the possibilities. Use arcs
$$
 a^+\to b^-,\quad b^+\to a^- \quad(ab\in G[P]),
 \qquad
 a^-\to b^+,\quad b^-\to a^+ \quad(ab\in E).
$$
For every original forbidden clique in $P$ nominate one of its points for omission. The sources are all $a^+$ for $a\in F$ and all nominated negatives. The targets are the opposite literals of the sources.

**Exact test.** A row exists if and only if some nomination has no directed source-to-target path. Include zero-length paths.

A working row nominates omitted vertices, and both implications hold for forced isolates and omissions. Conversely take the reachable literals. They cannot contain opposite literals, since reversing a path and complementing every literal gives another path. If a source reaches one sign and another reaches its opposite, concatenate with the reversed complemented second path. Include every point except those reached negatively. Reached positives are isolated by the first arcs. Every active edge with an omitted end forces an isolated opposite end. Nominations enforce requirement 1. All unreached vertices can be kept simultaneously, even in a nonbipartite component. Without any original forbidden clique in $P$ there is no nomination search.

## 3. A simultaneous weighted path price

For any preliminary $Y$ and any nomination, give both literals of $a$ capacity $w_a$ **each**. Let $p$ be the maximum integral path packing from sources to targets with these vertex capacities, terminals included. In the extremizer of Section 1,
$$
                        w(Y)+p\ge\delta+1.                           \tag{2}
$$
To see this, split each literal at its capacity, with all other arcs and terminal attachments of capacity greater than the sum of the literal capacities. Integral flow and cut give a literal cut of weight $p$. Delete the entire physical class of each cut literal, paying at most $p$ even if both signs were cut. Recompute reachability after removing both signs and dropping any active arcs that lost all their supports. Every still-present forbidden clique keeps its nominee. Sources from vanished cliques may be dropped. No new path can appear, so (1) applies.

The packing is on literals. Opposite signs can use the same physical point. In particular (2) does not require the physical deletion optimum to equal the flow. With a fixed nomination and all surviving positive requirements frozen, deleting the union of classes in a literal cut costs at most twice the best class cut removing both signs. Actual support loss can further reduce costs.

One may also nominate **after** propagating just the singleton sources. A reached negative already handles any clique containing it. A reached positive has no neighbour among remaining row points. Consequently only original forbidden cliques wholly inside the unreached region still need nominees. Deleting a cover of just those cliques after a singleton path cut also works, by restricting the resulting row. This prices cross interference only where it survives the implications.

### Exact physical charge, including reusable supports

There is an exact version when many paths depend on the same outside supports. Work at a fixed preliminary $Y$ and nominate on that boundary before any additional payment. Form records for all simple source-to-target paths (including length zero).

* Record each physical vertex of a literal on the path, once.
* At each end specify a reason for the source there (at the target use its opposite). A singleton needs only its own point. For a nomination add all vertices of the nominating forbidden clique.
* On each negative-to-positive step add one surviving supporting tip in $H$ of the underlying edge. Use all choices of tips and reasons as separate records.

Let $\tau_w$ be minimum physical hitting weight, allowing points in $H$ outside $P$. Then
$$
 \min_{\text{nominations}}\tau_w(\text{records})
    =\min\{w(Z): Z\subseteq V(H),\ \text{a row exists after paying }Y\cup Z\}.
$$
Indeed a path survives precisely when some record for it avoids the additional payment, using only the source reasons of still-present cliques. All negative-to-positive steps retain a witness in that record. Conversely a nomination after payment extends arbitrarily to vanished cliques. No additional original clique can appear, and a newly bare pair trace no longer requires an arc. Thus Section 2 applies in both directions. In particular **every** nomination has physical transversal weight at least $\delta+1-w(Y)$ at the extremal choice above. A shared supporter may be paid once across paths and across both signs.

The gap from the flow can be unbounded. Start with edge $uv$. Give it $2m$ independent tips $s_i,t_i$ in pairs. Add private neighbours $a_i,b_i$ of $u$ with edges $a_ib_i,s_ia_i,t_ib_i$. Add one point $r$ adjacent to all $a_i,b_i$ and no further edges. This graph is four-clique-free. After opening $u,v$ the only active private steps are over $a_ib_i$, each supported just by $r$. There is no boundary nomination. Both directions between each $s_i,t_i$ give $2m$ disjoint literal paths in total. But deleting $r$ makes all those steps inactive, and the tips alone form a valid row. The physical minimum is exactly one. This is a local test of the charge, with no extremality assertion.

## 4. Marked pair, arbitrary private links

Take $J=\{u,v\}$ a marked quotient edge, with common tips $T$ of total weight $t$. Erasing the entire edge bundle cannot split a twin class. By the last tie-break it produces an excess of weight at least $C+1$. Every original conflict there uses $uv$, so removing the selected common tips gives an original safe set containing both classes. In particular $\sigma=t-\delta-1\ge0$.

Write $A=N(u)-N[v]$ and $B=N(v)-N[u]$. Suppose first there are no cross edges between $A$ and $B$. Then the boundary has no original forbidden clique. Indeed each private side with the tips lies in a single neighbourhood. The original bare neighbours of the two gates are isolated in the boundary. For any $S\subseteq T$ pay $T-S$ and apply (2). There are at least
$$
                              w(S)-\sigma                            \tag{3}
$$
units of paths from positive tips to negative tips. Internal tips can be eliminated by stopping at the first negative tip or starting at the last positive tip. Bare-neighbour terminals have no arcs. Each remaining path projects to an odd walk with interior in one private side. The private steps starting with the first use surviving supported edges alternately, since negative-to-positive arcs require support. The supports are computed after removing both gates and all tips outside $S$.

At $\sigma=0$ the paths can be assigned to a permutation of the physical tips in $S$, because every source and target capacity is saturated. For a singleton class $S$ this gives a closed odd walk through its tip. It may run along a stem to an odd cycle. Unlike the bipartite case one cannot infer a simple cycle through the tip from this walk alone. With cross edges present the same bound holds for **all** sources and targets together for each nomination, or subtract $w(Z)$ on the right for any deletion $Z\subseteq A\cup B$ clearing just the cross edges.

## 5. A separation with arbitrarily many odd cycles and cross edges

Fix $t\ge3$. Start with an edge $uv$ and $t$ independent tips adjacent to both ends. At each gate add a helper adjacent to that gate and all tips, with its own private leaf. Use any triangle-free graph $D$ on a disjoint set $A'\sqcup B'$ with no isolates inside either induced side. Join every point of $A'$ to $u$ and every point of $B'$ to $v$. Give every point of $D$ a private leaf. Give each edge of $D$ a private supporting vertex seeing just its endpoints. There are no other edges.

The graph is four-clique-free by triangle-freeness of $D$ and the indicated neighbourhoods. Put $q=2+|D|+|E(D)|$, with $|D|$ counting vertices. At most $q$ points can be taken beyond the gates and tips, by the pendant pairs and the supporting vertices. All leaves and supporting vertices realise $q$. Consequently
$$
                        C=q+t+1,\qquad d=t+1.
$$
The gates alone together exclude every tip. A single gate with all tips is safe. Even erasing $uv$ gives the full excess with both gates and all tips, since each spoke retains helper support.

Open the two gates. Use the row $T\cup V(D)$. All tips are isolated there and every private edge is covered at both ends. The helpers are omitted. Any pair trace involving a helper also contains a common tip. Each point of $D$ has a same-side neighbour, so no gate contact to $D$ is bare. All row edges already have private supports. Without sites the exterior rank is exactly $q+t$ and remains so with the installed supports. With a site no tip can be taken. Thus $t$ sites give **order gain $t-2$ and cap drop one**.

For instance use arbitrarily many disjoint odd cycles of length at least five on each side and also a large matching between vertices of the two sides. Any independent row certifying full gate return must hit every surviving cycle edge with its private support present. This is impossible on an intact odd cycle, since exactly one endpoint of every edge would be chosen. Additional deletions must therefore spend at least one point per cycle, counting private supports too. Taking more cycles than $t$ defeats the budget of the independent repeated-row test. Clearing all cross edges separately can also cost arbitrarily much. The new row requires neither payment.

[Checks](neutral_rows.py) compare the path test to direct installation, including lost supports. The controls are below Ramsey order. The remaining obstacle is to force a cheap cut for some safe opening, or handle the paths forced from genuine obligations rather than from unforced odd cycles.
