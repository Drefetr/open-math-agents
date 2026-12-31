# Erasure contacts at both endpoints

Fix one maximum $T$ in the [maximum-order extremal graph](DistanceRecovery.md), with both tie-breaks. In fact only a $K_4$-free graph of safe rank $C$ in which every edge erasure has a safe $(C+1)$-set is needed. Safety forbids bare edges and triangles, recomputed after the erasure. All neighbourhoods below are in the original graph. We use $\Delta(G)\le C$ since every neighbourhood is safe.

Here is a different source of extras from [private arrays](PrivateArrays.md). It applies even when there is just one requested erasure per label. A large matching of edges requiring contacts off $T$ forces almost linear growth at Ramsey order. In the other direction it gives a weighted exceptional set for the **whole graph**. The exceptional set is only for describing edges. We never recompute witnesses after removing it.

## 1. The parameter and the bound

For $e=ix$ write $\mathcal W_e$ for all excess witnesses after erasing $e$. Each includes $i,x$, and dropping either gives an original maximum. Define
$$
 A_e(W)=(W-e-T)\cap(N(i)\cup N(x)),\qquad
 a_e=\min_{W\in\mathcal W_e}|A_e(W)|.
$$
Use only edges with both endpoints outside $T$ for now. For an induced matching $P$ of these edges orient each edge from a label $i$ to an endpoint $x$. Thus $I$ is independent and $x$ sees only its own label. Write
$$
 q(P)=\min_{(W_e)}\left|\bigcup_{ix\in P}
              ((W_{ix}-\{x\})-(T\cup I))\right|.
$$
Treat orientations as part of $P$. Other matched endpoints in a record can switch label status under reorientation. Let $Q$ be the maximum of $q(P)$ over induced matchings of size at most $m=\lceil n/C\rceil$, including the empty one. These are the actual extra pools of [OppositeEndpoints](OppositeEndpoints.md) for the indicated requests. Extending the **record list** on the same labels can only increase the pool.

For sufficiently large $C$ let $b=\lceil 6\log C/\log\log C\rceil$. There are nonnegative integer prices $p_v$ outside $T$ with
$$
 \boxed{\quad a_{ix}\le p_i+p_x,\qquad
                \sum_v p_v\le 64 C b Q.\quad} \tag{1}
$$
In particular outside at most $64 C b Q$ exceptional vertices, every exterior edge has an actual witness whose remaining vertices adjacent to **either** endpoint all lie in $T$. For a marked edge the whole nonempty set of its witness tips therefore lies in $T$. Bare edges are included in (1) as they too can require other contacts.

If $n\ge M(C)$ and a matching of $\Omega(n)$ exterior edges fails this witness test, or even if their maximum matching weight is $\Omega(n)$, some induced matching forces
$$
 q(P)=\Omega(C\log\log C/\log^2 C)
$$
by the [Ramsey order input](PatternSampling.md#2-a-bare-or-triangle-alternative-in-one-prescribed-maximum). Conversely $Q=O(\sqrt C)$ leaves only $O(C^{3/2}\log C/\log\log C)=o(n)$ exceptions. The quantifier on $Q$ matters. One small pool for one preselected family does not imply the graph-wide conclusion.

## 2. Sampling a matching

Start with **any** exterior matching $M$. Select each edge independently with probability $1/(16C)$. Discard selected edges with another selected edge adjacent to an endpoint, meaning an edge with an endpoint joined to one of theirs. Also discard any selected edge having an endpoint adjacent to a vertex that sees endpoints of more than $b$ distinct sampled edges. If the original sample exceeds $m$, discard everything.

Conditional on an edge being selected, at most $2C$ conflicting edges give probability at most $1/8$ of the first loss. For each of at most $2C$ neighbours, at most $C$ other matching edges can touch its neighbourhood. The second loss has probability at most
$$
           2C\binom Cb(16C)^{-b}\le 2C(e/(16b))^b=o(1).
$$
The size loss needs at least $m$ other selections, of expectation at most $n/(32C)$, so costs at most $1/32$ in probability. Every edge thus survives with probability at least $1/(32C)$. Some resulting induced matching $P$ has weight at least $\sum_{e\in M}a_e/(32C)$.

For **any** subsequent witness choices all points of $A_e(W_e)$ belong to the extra pool by inducedness. Each point contributes to at most $b$ different edges. Hence
$$
       \sum_{e\in M}a_e\le32 C \sum_{e\in P}a_e\le32 C b q(P).
$$
Process the exterior edges in decreasing weight, taking an edge if neither endpoint has been used. Give each endpoint its taken weight, leaving unused points at zero. Every skipped edge meets an earlier edge of at least its weight. This proves (1). More generally the same calculation shows that outside at most $64CbQ/h$ vertices every exterior edge has a witness with fewer than $h$ external contacts, by removing points priced at least $h/2$.

## 3. A simultaneous version at one endpoint

For $i\notin T$ allow **all** incident requests, including edges into $T$. Put
$$
 d_i=\min_{(W_{ix}:x\in N(i))}
     \left|\bigcup_{x\in N(i)} ((W_{ix}-\{x\}-T)\cap N(i))\right|.
$$
Define $Q_*$ like $Q$ but maximize over independent label sets of size at most $m$, recording all incident edges separately even for repeated endpoints. Then
$$
                    \sum_{i\notin T}d_i\le32 C b Q_* . \tag{2}
$$
Indeed sample vertices outside $T$ instead of matching edges. Discard adjacent selections and labels having any neighbour with more than $b$ sampled neighbours, with the same size cutoff. The preceding estimates apply with at most $C$ conflicts, $C$ neighbours and $n/(16C)$ expected other selections. No label can supply a counted neighbour of another label. Each pool point pays at most once per surviving label and for at most $b$ labels.

When $d_i=0$, every nonisolated vertex of the link $G[N(i)]$ has a neighbour in $T\cap N(i)$. In fact for each marked $ix$ an excess must contain a common tip, and all such tips in the chosen witness belong to $T$. Applying this also to the tip itself as the requested endpoint shows that every such $i$ with any mark sits on a triangle with an **internal edge of $T$**. Thus if $Q_*=O(\sqrt C)$, all but $o(n)$ marked vertices must be covered this way at Ramsey order.

## 4. Scope and control

Take the [icosahedral graph](forced_shores.py) with $T=\{2,4,6,7,9,11\}$. Edge $01$ has neither tip in $T$ and $a_{01}=1$. Every other exterior edge has price zero. Disjoint copies give a matching requiring one distinct extra per copy, even under optimal witness choices. Indeed an erased component can gain at most one point, so its witness must attain the local excess and all other components must be maximum. The local witnesses extend by $T$ on the other copies. This tests the actual contact count below Ramsey order.

The remaining possibility is extensive coverage by the same prescribed maximum. The witnesses in (1) can vary by edge, and a vertex outside both endpoint neighbourhoods can still appear in many witnesses. Neither (1) nor (2) bounds that reuse. The argument gives no universal descent. [Checks](endpoint_contacts.py) verify actual erasures, the weighted cover and the load count.
