# Routing exchanges through other labels

This gives a cut-to-recovery theorem in both branches of [ClassLoads](ClassLoads.md). The labels may be adjacent and may see each other's assigned points. A path may continue through another label, paying for this use from the size of that class. A deficient cut changes copy counts in one actual graph. At maximum order either fractional branch therefore requires the full integral flow.

## 1. Rows on one base

Let $G$ be four-clique-free at safe cap $C$. Delete $k$ vertices to obtain $H$ and recompute all bare edges and triangles there. Use any safe base $T$ of $H$. Take labels $i$ outside $T$, each an independent class of $w_i$ identical open neighbourhoods in $H$. Singletons suffice. The classes are disjoint. Write $O$ for the points outside the base and all labels.

Give each label an integer request $h_i\ge0$, and disjoint sets $P_i\subseteq T\cap N(i)$ across labels. Require that any maximal safe set $S$ containing label $i$ omit at least $w_i+h_i$ points of $P_i$. It suffices to assign $w_i+h_i$ disjoint blockers at $i$ on $T$, using their union as $P_i$. A blocker is a bare neighbour or a pair forming a triangle at $i$. Only the omissions matter. In particular a point assigned to one label may be adjacent to others.

Each maximal $S$ takes whole labels. Put $A_S=\{i:i\text{ present in }S\}$, $d_S=C-|S|$, $h(B)=\sum_{i\in B}h_i$, $b=h(I)$ for the entire index set $I$. Use just the **active** selections
$$
                              d_S<h(A_S).
$$
Thus every record has deficit below $b$. For each active $S$ choose $w_i+h_i$ omitted points $R_i(S)\subseteq P_i-S$ for every $i\in A_S$. In the union of $S$ with these chosen points list every forbidden clique of $H$. Each meets the chosen points by safety of $S$, and meets $S-T$ by safety of $T$. From each choose any one such point $t$ and any one such entrant $y\in S-T$. Record the edge $ty$ unless $y$ belongs to the label owning $t$. All choices can depend on the particular clique and selection.

## 2. The network and the price

Make a source, one node per label, one per assigned base point, an entry node for every individual vertex outside $T$, and a sink. Use the following arcs.

* Source to label $i$ has capacity $h_i$.
* Label $i$ to each $t\in P_i$ has capacity one.
* Each recorded $ty$ gives an arc from $t$ to the entry of $y$, of capacity $b+1$.
* The entry of $y$ has one outgoing arc of capacity one, to the sink for $y\in O$, and to its label otherwise.

If the maximum flow is $f$, **order at least $|G|-k+b-f$ is attainable at cap $C$**. In particular at maximum order $f\ge b-k$. With $k=0$ this forces full flow for every choice in Section 1. The terminal contacts use distinct ordinary outsiders and all steps use distinct assigned base points. At most $\sum_i w_i$ paths need any intermediate label, by its entry capacities. Each recorded step has an actual witness. The witnesses need not be the same along a path.

**Proof.** Take a minimum cut, of cost at most $b$. Write $B$ for its source-side labels. For $i\in B$ let $U_i$ consist of its assigned points on the sink side, $u_i=|U_i|$. Let $Z$ consist of the source-side entries whose outgoing arcs cross the cut, identified with their vertices. These are ordinary entrants or members of labels outside $B$. Then
$$
                   f=b-h(B)+\sum_{i\in B}u_i+|Z|.
$$
Delete $Z$. For each $i\in B$ set the new class size to
$$
                     w'_i=\max(0,w_i+h_i-u_i).
$$
This gives the stated order. The truncation can only help the count. The formula allows a **decrease** at a label even on the receiving side of the cut.

It remains to check the rank. Every output selection projects into a maximal safe $S$ in $H$ since an independent blow-up retains old bare edges and triangles, and deleting classes cannot make a previously forbidden old selection safe. The total available weight over $S$ increases by at most $h(A_S)$, so inactive selections already fit.

For an active $S$, remove $Z\cap S$ and every present label in $B$ from $S$. For each removed label restore a subset of $R_i(S)-U_i$ of size $w'_i$, which exists by counting. Any forbidden clique now present was listed in Section 1. Its chosen point $t$ was restored, so its owner was removed. If the chosen entrant belongs to that owner it is gone. Otherwise the recorded arc forces its entry onto the source side. Its vertex was then removed either in $Z$ or with a source-side label. This proves safety. The restored set in $H$ has exactly the total new weight over $S$, so that weight is at most $C$. Integral max-flow min-cut gives the path assertion.

The cut is also useful at equality. In the [square-maximizing graph](ClassLoads.md) with $k=0$, use whole twin classes as labels and a base consisting of whole classes. Let $z_j$ count the deletions in each other twin class. If $f=b$, the order cannot increase, so truncation saves nothing. Every such cut must satisfy
$$
 \sum_{i\in B}\left(2w_i(h_i-u_i)+(h_i-u_i)^2\right)
       \le \sum_{j\notin B}z_j(2w_j-z_j),                             \tag{1}
$$
where the right side ranges over all other classes. Mergers only increase squares. In particular if all labels have the same weight $r$ and all ordinary classes have size at most $r$, the full flow survives withdrawal of any one ordinary terminal arc. Otherwise a deficient cut after withdrawal had cost $b$ before it and charged that ordinary vertex. Its nonzero change has zero total and transfers from weights at most $r$ to weight $r$, strictly increasing squares. This contradicts (1). The size condition on ordinary classes is needed for this argument.

## 3. Application to the expanding layer

In the graph of ClassLoads take the equal-size layer of positive density and bounded common size $r$. Fix one maximum $T$ of the expanded graph. Apply [RequestGraph, Sections 1-2](RequestGraph.md) in that layer with this base. Its blocker and degree conclusions do not use individual erasure witnesses. Write $g=\log C/\log\log C$. We obtain $\Theta(C/g)$ vertices with $s=\Theta(g)$ assigned disjoint blockers each, disjoint across the entire family. The request graph has minimum degree $\Omega(\log\log C)$, and is either originally bare or has many original tips outside the family and base on every edge.

Keep one sampled vertex per represented twin class and its own blockers. The number of classes drops by at most a factor $r$. Project the request graph onto those classes, retaining edges whenever some sampled pair gave the contact. There are no loops and minimum degree loses at most the same factor. Each contact has a quotient erasure witness of excess at most $r$ by ClassLoads. These witnesses are separate from the active selections used in our flow.

Use these whole classes as labels, with $h_i=s-r$. Section 2 gives $\Theta(C)$ paths, all but $O(C/g)$ direct, even though the labels have growing mutual degree. More locally take any subfamily or reduce the requests to total $b$ by retaining fewer blockers. There are $b$ paths witnessed step by step at deficits below $b$. If all but at most one participating label receive full requests, at most $r\lceil b/(s-r)\rceil$ paths can require intermediate labels. In particular one can work at $b$ of order $\sqrt{C\log C}$ with a vanishing proportion of such paths. The application inherits the independence preprint of RequestGraph. The cut theorem itself is finite and independent of it.

## 4. Why the intermediate labels matter

For $r\ge1$ take an independent base with $r$ pairs $a_i,b_i$ and $2r$ further points $c_j$. Give singleton label $i$ the neighbours $a_i,b_i$. Give one class $L$ of size $r$ all $b_i,c_j$ as neighbours. Give each $c_j$ a private outside leaf $y_j$. All edges are bare. The rank is $4r$. Without $L$ the $r$ triples each give at most two points and the $2r$ pendant pairs at most one each. With $L$ at most one of $i,a_i$ is available per index, again giving $4r$.

Assign each singleton its pair and request one. Assign $L$ the $c_j$ and request $r$. Selecting all labels and leaves is an active maximum. The only possible non-self steps from the singleton labels use $b_i$ to enter $L$. They can use distinct copies there and continue to the leaves through distinct $c_j$, with $r$ more paths starting at $L$. No singleton has a direct step to an ordinary outsider.

Remove one leaf from the input. The base still gives rank $4r$. There are only $2r-1$ ordinary terminals. The cut paying all remaining leaves now gives a net gain of one by doubling the label sizes and deleting those leaves. The controls illustrate the finite rule below first-failure order.

[Checks](exchange_flow.py) test the cut constructions and the need for intermediate labels. The outstanding question is how to force a deficient or square-improving cut in a genuine failure. The flow supplies a simultaneous obstruction, not a proof of the comparison.
