# A polynomial batch in a prescribed exact maximum

[BatchCompensation](BatchCompensation.md) fixed comparison bases first and obtained unit-active batches that might all be singletons. Reverse the order of choice. Fix **any exact maximum $S$ first**. We find polynomially many independent labels in $S$, each with polynomially many compensation paths into this same $S$, and construct the comparison base $T$ afterwards. In particular $S$ maximizes the unit score with the entire batch present. No maximization of graph order among failures is needed.

There is a distinction between a private omitted point and a private whole blocker. Either we achieve disjoint whole records, or almost all outsiders are blocked through a single sparse graph of heavily supported edges of $G[S]$. In the latter case we still obtain the paths, but one retained partner per label can be shared by its whole list. This gives simultaneous one-for-one swaps on the comparison base.

## 1. Statement

Use a four-clique-free graph of safe cap $C$ and order $n>M(C)$ at a least failing cap. Original safety excludes triangles and bare edges. $M(j)$ is the largest triangle-free order with independence number at most $j$. All claims are for sufficiently large $C$. Fix
$$
      0<\beta<1/3,\qquad 0<\alpha<(1-\beta)/2,\qquad
      2\beta<\lambda<1-\beta,\qquad \beta<\mu<1-\lambda .
$$
Put $a=\lfloor C^\alpha\rfloor$, $t=\lfloor C^\beta\rfloor$. For any original safe $S$ of size $C$ there are independent labels $I\subseteq S$ of size $a$, an originally safe comparison set $T$ disjoint from $I$, and disjoint sets $X_i\subseteq T-S$ of size $t$ for $i\in I$, with
$$
                 C-|T|=O\big(\sqrt{Cat\log C}\big)=o(C/\log C).
$$
The union $X$ of all starts $X_i$ is independent. Each $x\in X_i$ sees only $i$ among the labels. We have two original conflicts per start.

1. The first is a bare $ix$ or a triangle $ixz$ with a designated partner $z\in S\cap T$. Write $Z$ for the set of all such partners. In fact $S\cap T=Z$. Among $Z$ the start sees just its partner if any.
2. The second is $\{x\}\cup F_x$, with $\varnothing\ne F_x\subseteq S-I$ and at least one entrant in $F_x-Z$. Thus $i,x,y$ for $y\in F_x-Z$ is an actual path with $y\in S-(T\cup I)$. The $F_x$ are pairwise disjoint.

One of the following holds.

* **Disjoint records.** Partners are all distinct. The two conflicts per start, excluding the owner label, are disjoint across starts. For every $B\subseteq I$, if $(T-D)\cup B$ is safe, then $|D\cap T|\ge t|B|$. Yet $S$ contains every label at deficit zero. In particular at least $(t-1)a$ further entrants beyond the labels are required in any exact completion containing all labels relative to this $T$.
* **Repeated partners.** Each $i$ has a different $z_i$, common to all its starts, and all second conflicts avoid $Z$. This is the only resource repetition apart from the label itself. For every $B\subseteq I$, $(T-\{z_i:i\in B\})\cup B$ is safe, and fewer than $|B|$ removals never suffice. In this branch there is also a triangle-free graph $J\subseteq G[S]$ of maximum degree less than $\lceil C^\lambda\rceil$. Each edge has at least $C^\mu$ common neighbours outside $S$. For all but $o(n)$ outsiders $x$, there is no bare edge to $S$ and **every** edge of $G[N(x)\cap S]$ lies in $J$. All but any fixed positive fraction of outsiders have $\Omega(\log C/\log\log C)$ disjoint such edges by the [blocker lemma](AssignedBases.md#4-a-lower-bound-against-every-preselected-family).

Here $T$ can be extended separately for each construction. There is no assertion that a specified $T$ works, or that $T$ is exact. The score $|U|+|U\cap I|$ on original safe sets is at most $C+a$ and $S$ attains it. Every maximizing set contains **all** the labels.

## 2. Preparing separated groups

We use $\Delta(G)\le C$ by neighbourhood safety and $n=\Theta(C^2/\log C)$ by [Ramsey growth](RankLoss.md#1-the-price-through-a-vertex) and comparison after deleting one closed neighbourhood. The rank is indeed $C$ by smaller-cap comparison. Call an outsider light if it sees at most $\log^2 C$ points of $S$. Only $O(C^2/\log^2 C)=o(n)$ outsiders are not light. Every outsider is blocked by a bare neighbour or an adjacent pair in $S$, by maximality.

We seek $m=\lceil 4a^2\rceil$ groups. A group has an owner $i\in S$, $6t+2$ independent light starts outside $S$, and first conflicts as above. Within a group partners are either distinct or all the same. A start sees no unintended partner. To separate groups after choosing one, make the following exclusions for later choices.

* Forbid as future owners and partners the current owner and all neighbours in $S$ of its starts.
* Remove from the available outsiders the starts, their neighbours and all neighbours of the owner and partners.

Consequently starts in different groups are nonadjacent and see none of the other owners or partners. The total number of forbidden points on $S$ is $O(mt\log^2 C)$, and the total number of removed outsiders is $O(mt C)$. Even all neighbours of the forbidden points cost only $O(mt C\log^2 C)=o(n)$, since $2\alpha+\beta<1$. This accounting also applies if we restart the construction once.

## 3. The matching test and its failure

At an available owner $i$ consider the following subsets of the remaining vertices. Use singletons $\{x\}$ for bare contacts to available light outsiders and pairs $\{x,z\}$ for triangles $ixz$ with an available light outsider and an allowed partner $z\in S-\{i\}$. Suppose some owner has a disjoint family of $r=\lceil C^\lambda\rceil$ such sets.

The corresponding $r$ starts lie in the triangle-free neighbourhood of $i$. They have an independent subset of order $\Omega(\sqrt r)$, by taking a large neighbourhood or greedily colouring at low degree. On this subset draw an arc when a start sees another's partner. Outdegree is at most $\log^2 C$ by lightness and partner distinctness. Every induced subgraph of the underlying undirected graph has average degree at most $2\log^2 C$. Greedy removal of low-degree vertices and reverse colouring give an independent subset of size $\Omega(\sqrt r/\log^2 C)>6t+2$. Use this group and continue Section 2. Finishing $m$ groups gives the distinct-partner construction.

Otherwise freeze the first failed stage. Ignore forbidden base points by dropping **all** outsiders seeing one, in addition to the prior exclusions. Only $o(n)$ outsiders have been lost. For each remaining owner take a maximal disjoint family in its test. It has size below $r$, so the union consists of fewer than $r$ outsiders and fewer than $r$ partners, hitting all the owner's test sets. Drop the listed outsiders for every owner, costing at most $Cr=o(n)$. No remaining outsider has a bare contact into $S$. Every triangle it forms with a base edge $iz$ requires $z$ on the partner list at $i$ and $i$ on the partner list at $z$.

The graph of mutual listings has maximum degree below $r$ and lies in $G[S]$. Drop all remaining outsiders tipping any listed edge with fewer than $C^\mu$ remaining outsider tips, using counts before this last drop. This costs at most $Cr C^\mu=o(n)$. Keep the edges meeting the threshold as $J$. The stated tip bound is in the original graph. No iteration of the drop is needed.

Restart Section 2 on the surviving outsiders. At every step discard also the neighbours of all currently forbidden base points. There remain $n-o(n)$ outsiders, each tipping an edge of $J$. Since $|E(J)|\le Cr$, some allowed edge $iz$ has at least $\Omega(n/(Cr))>6t+2$ current tips. Its tips are independent by four-clique exclusion. Choose them as a group with owner $i$ and common partner $z$. Thus even on failure we obtain $m$ groups.

## 4. Compensation in one actual maximum

Keep $a$ groups with independent owners, possible because the induced graph on the $m$ owners is triangle-free. Indeed if some degree is at least $a$ take that neighbourhood, otherwise greedily colour with at most $a$ colours. Write $I$ for those owners. Use provisional starts and partners until the packing below is finished.

For **any** subset $R$ of the provisional starts, consider original conflicts in $R\cup(S-I)$. These are precisely some $\{x\}\cup F$ with $x\in R$ and $\varnothing\ne F\subseteq S-I$, because the starts are independent. Any transversal has size at least
$$
                  |R|-|\{i:R\text{ uses group }i\}| .                \tag{1}
$$
Indeed remove just the represented owners from $S$, insert $R$, and delete the transversal. Unremoved labels see no inserted point. Compare the safe result with $C$.

In the repeated-partner branch restrict the records to those avoiding all provisional partners. This reduces the lower bound by at most one per represented owner. To hit the unrestricted family it suffices to add back those owners' partners to a cover of the restricted family. No other partner is seen. In the distinct case keep all records. Every available $F$ contains an entrant outside the provisional partners. Otherwise $x$ would have a bare edge to its own triangle partner or would see two partners.

Give each owner $t$ slots. An offer for a slot is the set $\{x\}\cup F$ of an available conflict of its group. If there is no disjoint choice, [the alternating-list lemma](WitnessBundles.md#1-a-finite-disjointness-lemma) gives $u>0$ slots whose offers have a common transversal of size at most $6(u-1)$ (pad to size three). For their $v$ distinct owners this is at most $6(tv-1)$. Inequality (1) then forces at least $6tv$ points even after the partner restriction, a contradiction.

Keep the assigned starts, second conflicts and the first partners used by these starts. Distinct partners cannot collide with another start's second conflict by the exclusions. Repeated partners occur only in first conflicts. We now have all the claimed reservations.

## 5. Completing the comparison base

Set $B=X\cup Z$. It is originally safe. Partners are in $S$, starts are independent, and the only cross edges are supported by the corresponding owners. No start sees two partners. To complete $B$, exclude $S$ and the closed neighbourhood of $I\cup B$, costing $O(Cat)$ points. Take $d=\lceil K\sqrt{Cat\log C}\rceil$ for sufficiently large constant $K$. Since $n-M(C-d-1)>M(d+1)$ by disjoint union, comparison gives an intrinsic selection $U$ of size $C-d$ in the remainder. Then $T=B\cup U$ is originally safe with $T\cap S=Z$.

The removal lower bounds follow from the first conflicts alone. In the repeated case swapping in any owners for their partners preserves safety. All retained owners and partners belong to $S$. Each start has just one neighbour among them, with its opposite tip still present in $G$. The filler $U$ is anticomplete to all these choices. These are selections with original witnesses fixed, not physical vertex deletions.

This rules out singleton behaviour when the comparison base may follow the maximum and the retained partners may be shared. It leaves the prescribed-base question open. In particular the high-multiplicity branch does not supply $t$ disjoint whole first blockers at a label, and the construction gives no order gain yet. [Checks](reverse_batches.py) test the witness distinctions and the matching obstruction.
