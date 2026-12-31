# Completing protected sites with adjacent Ramsey anchors

The relevant price of a protected set $A$ is a **function on subsets**. It allows more sites even when no independent subset meets every maximum repeat pattern. In particular a bipartite subset can save one rank using two adjacent anchors. The savings can be used simultaneously in one Ramsey graph.

## 1. The subset price

Take one installation as in [ProtectedSites](ProtectedSites.md) with old graph $R$ of order $n-k$, payment $Z$ of old nonsampled points, template $Q$ and label graph $B$. Write $y_i$ for the label at site $i$. Use one ownership assignment protecting $A$ at **all** sizes, for instance by losing at most one unpaid contact per site of $A$. An alternative is to use pair graphs covering the required occurrences at every size used below. Protection at just one cap does not imply this.

For $X\subseteq A$ put
$$
 P(X)=\max_{U\text{ safe in }R,\ U\cap Z=\varnothing}
 \left(|U|+\alpha(Q[\{i\in X:y_i\in U\}])\right),\qquad p=P(A).
$$
Safety avoids bare edges and triangles. In the original installation, every safe set avoiding $Z$ using only sites of $X$ has size at most $P(X)$. Otherwise trim to $P(X)+1$, minimize the site count and maximize repeats. By [the two-loss exchange](DoubleLosses.md) any unrepeated site would have two recorded unpaid losses, contradicting protection. All sites therefore repeat, which violates the defining bound. This holds for every $X$ with the same witnesses.

Discard the sites outside $A$. Install any triangle-free graph $D$ on new sites, giving $v\in D$ a row $L_v\subseteq A$ independent in $(B\cup Q)[A]$. Require disjoint rows on adjacent new sites. There are no new contacts to old points. Then the output after paying $Z$ has rank at most
$$
              \max_{J\text{ independent in }D}
                  \left(|J|+P(A-\bigcup_{v\in J}L_v)\right).        \tag{1}
$$
Indeed no new edge belongs to a triangle. Delete the selected new sites from a safe selection. What remains avoids their rows and was safe in the original installation, since taking an induced subgraph can only create more forbidden pairs among survivors. This proves (1) and preserves four-clique exclusion.

Formula (1) also applies with the actual frozen ranks in place of $P$ when doing a direct completion. No old labels need to be reselected after the new sites are chosen.

## 2. Bipartite groups

Take disjoint subsets $T_1,\ldots,T_t$ of $A$ inducing bipartite graphs in $B\cup Q$, with no edges between different subsets. Split $T_i$ into its independent shores $T_i^0,T_i^1$. Define
$$
       \lambda=\min_{I\subseteq[t]}
            \left(t-|I|+p-P(A-\bigcup_{i\in I}T_i)\right).           \tag{2}
$$
Thus $0\le\lambda\le t$. Full credit $\lambda=t$ means every union drops the price by at least its number of groups. Equivalently every old safe $U$ avoiding $Z$ and independent $K$ in $Q$ on its repeated labels in $A$ satisfy
$$
        |\{i:K\cap T_i=\varnothing\}|\le p-|U|-|K|.
$$
For partial credit add $t-\lambda$ on the right. In one direction take $I$ to be the missed groups. In the other take a maximizing selection after deleting the groups in $I$.

**Completion theorem.** Suppose $F$ is triangle-free with $\alpha(F)\le b$ and has an induced matching of $t$ edges. One can attain order and cap
$$
       n-k-|Z|+|A|+|F|-2t,\qquad c=p+b-\lambda.                     \tag{3}
$$
Reserve the matched endpoints $u_i^0,u_i^1$ and take $D$ to be the remaining induced graph. For $v\in D$ use the union of shores $T_i^e$ whose endpoint $u_i^e$ is adjacent to $v$ in $F$. A row never takes opposite shores since the endpoints are adjacent. Neighbouring new sites never use the same shore. Thus the row conditions hold.

For independent $J$ in $D$, let $I$ consist of the groups for which $J$ sees **both** endpoints, possibly from different sites. All groups in $I$ disappear from the price in (1). From each other group one may add an unseen endpoint to $J$ in $F$, simultaneously by the induced matching. Hence $|J|\le b-t+|I|$. Equation (2) gives $P(A-\bigcup_{i\in I}T_i)\le p+t-|I|-\lambda$. Adding proves (3).

If only one shore of a group is nonempty, reserve a singleton instead, counting it as a group seen in full when its one endpoint is seen. This saves one vertex per such group provided the reserved induced graph is the corresponding union of edges and isolates. With only isolates the argument reduces to the independent group construction of [ReturnSlots](ReturnSlots.md).

## 3. Price and its limitations

Let $M(b)$ denote the maximum triangle-free order at independence number at most $b$. Every extremizer supplies the induced matching whenever
$$
                  2b(t-1)<M(b)-b,\qquad t\ge1.
$$
Repeatedly pick an edge and remove both closed neighbourhoods. Each degree is at most $b$ and the closed neighbourhoods share both endpoints, so each step removes at most $2b$ vertices. More than $b$ remaining vertices guarantee another edge. This argument chooses the anchors in the very graph used for completion.

At [maximum order](DistanceRecovery.md) $n=L(C)$ at the least failing cap, put $B_C=0$ and $B_c=n-M(c)$ for $c<C$. For $c=p+b-\lambda\le C$ and the matching supply above we obtain
$$
 \boxed{\quad |A|+M(b)-2t+B_c\le k+|Z|.\quad}                       \tag{4}
$$
Thus among all previous site choices one may retain the protected part and replace the rest by $M(b)-2t$ sites subject to the joint price. In particular, if $p+b-t=C$ and the order in (3) exceeds $n$, some nonempty set of groups must violate full credit. The repeat formulation then supplies **one** old selection and one independent repeat set missing more groups than their deficit.

Two checks are necessary before claiming extra leverage. Against a disjoint graph at the same final cap the improvement is $M(b)-M(b-\lambda)-2t$. Against keeping the protected part alone at its own cap the improvement in the left side is
$$
                   M(b)-2t+B_c-B_p .                               \tag{5}
$$
For $\lambda=1$ the latter is always nonpositive if $p<c$. Indeed a triangle-free extremizer of cap $p\ge1$ has a bipartite transversal of its maxima, the closed neighbourhood of any vertex. Apply the direct frozen-rank construction to it with one group. This proves $M(p+b-1)\ge M(p)+M(b)-2$. Consequently $B_p-B_c\ge M(b)-2$ also at $c=C$. For $p=0$ a nonempty full-credit group is impossible. For general $t$ a nonpositive (5) likewise retires the test for that choice.

In fact compare against **all** partial deletions. Write $T_I=\bigcup_{i\in I}T_i$ and $p_I=P(A-T_I)$. To improve on every direct protected-set price, one needs
$$
                |T_I|+M(b)-2t>B_{p_I}-B_c
                \qquad(I\subseteq[t]).                              \tag{6}
$$
This follows by applying the earlier bound to $A-T_I$ at its own cap. In particular (2) with all groups gives $p_{[t]}\le p-\lambda=c-b$ even for partial credit. For $p_{[t]},b>0$ and larger input at least three, the ordinary merge in the linked table below forces
$$
                 |T_{[t]}|>2t+\min(p_{[t]},b)+1 .
$$
Indeed $B_{p_{[t]}}-B_c\ge M(c)-M(p_{[t]})\ge M(b)+\min(p_{[t]},b)+1$.

There is a stronger automatic screen. Put $w=|T_{[t]}|$. Take the larger shore of each group. Their union is independent in $B\cup Q$. The old labels alone therefore give $p_{[t]}\ge\lceil w/2\rceil$, and taking their repeats also gives $p\ge 2\lceil w/2\rceil$. None of these labels is paid. Thus if $b\ge 2t+2$, the completion can improve on all direct prices only if
$$
                             w\ge 4t+4.
$$
For $w\le4t+3$ we have $b\ge\lceil w/2\rceil$, giving $w>2t+\lceil w/2\rceil+1$, impossible. The proof does not assume monotonicity of the Ramsey jumps.

## 4. Separation from independent groups

Take $t$ disjoint old pentagons, copy every label with full contacts, use the label edges between copies and leave $Q$ empty. Then $P(A)=4t$ and all sites are protected. In each copy pentagon take three consecutive sites as a group. Every independent pair of that pentagon meets the group, since the omitted two sites are adjacent. Removing the group drops its module price from four to three. Additivity gives $\lambda=t$.

In contrast no independent set of sites hits every maximum repeat pattern. In each pentagon the complement of any independent set contains an independent pair, and these pairs coexist across the modules. Even the doubled host has no independent transversal of its maxima, by projecting an independent set to the original pentagons.

Take $b$ large enough for the matching supply. The gain over disjoint union is positive, for example when $b-t\ge t\ge3$ by the [ordinary merge bound](../111-synthesis/Bridge.md#2-global-constructions-and-reusable-outputs), giving $M(b)-M(b-t)\ge M(t)+t+1>2t$. This tests the mechanism below Ramsey order. It does not beat the smaller-cap comparison on the control itself. Whether a maximum-order graph forces a profitable simultaneous completion beyond (5) remains open.

[Checks](paired_anchors.py) verify the interface on actual graphs and exercise simultaneous selection of endpoints and the partial-credit formula.
