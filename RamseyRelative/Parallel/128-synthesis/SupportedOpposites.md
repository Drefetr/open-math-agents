# Paying for opposite rows with their common tips

An overlap in [OppositeRows](OppositeRows.md) need not prevent the joining edge. A shared contact can itself forbid the simultaneous selection that exhausted the third price. We give an exact test for any number of rows, a one-deletion consequence for prescribed vertices, and a family of arbitrary odd cycle lengths where a supported join succeeds on the same contact domain on which all bare joins and all unjoined pairs fail.

## 1. Simultaneous supported joins

In a four-clique-free graph $H$, safety excludes bare edges and triangles. A row $R$ is safe in $H$. Write $B(R)$ for the isolates of $H[R]$. Use a finite list of rows $R_i$ and a triangle-free graph $D$ on their sites. Keep $H$, attach each site to its row, and install $D$. Put
$$
 K_{ij}=R_i\cap R_j,\qquad
 B_i'=B(R_i)-\bigcup_{j\in N_D(i)} K_{ij}.
$$
The output is four-clique-free exactly when $K_{ij}$ is independent for every site edge. Indeed a four-clique would have exactly two sites, since a row has no triangle. All old statuses persist, since a row contains no bare edge. A site contact is bare exactly at $B_i'$. A site edge is bare exactly at an empty intersection.

Consequently for a selected site set $A$ the exact old selections are the safe $T$ of $H$ satisfying

* $T$ avoids $B_i'$ and contains no edge of $H[R_i]$ for each $i\in A$,
* for every edge $ij$ of $D[A]$, $K_{ij}\ne\varnothing$ and $T\cap K_{ij}=\varnothing$.

These list every bare edge and triangle. In particular $B_i'$ is computed against **all installed neighbours**, including unselected ones.

Here is the resulting extension to the two families of OppositeRows. Use its notation and copy hypothesis (1). Apply the rule above with the graph already carrying the copies as host, using safe left and right rows $Z\cup I_i$ and $P\cup J_j$ as in its Section 4. Restrict $I_i$ to avoid $P$ so every overlap lies in $I_i\cap J_j$. Keep the three tests there, changing row compatibility to use the reduced isolate sets above. For mixed sublists exclude any choice containing a bare join, and additionally avoid the union of $K_{ij}$ on the selected joins. Indeed the exclusions of $Z$ on the left and $P$ on the right remain bare. The right-only projection back to full labels still preserves all its tests. This works for arbitrary bipartite patterns of joins with independent intersections.

## 2. One deletion and one common selection

Let $G$ have maximum order $L(C)$ at safe cap $C$, and let $H=G-v$ for **any** vertex. Take safe rows $R,S$ of $H$ with independent $K=R\cap S$. Suppose every intrinsic $C$-set of $H$ is blocked separately by each row even when we waive isolates in $K$. That is, for each row the selection contains an edge of the row or meets its isolates outside $K$.

Then $K$ is nonempty and there is a single intrinsic $(C-1)$-set in $H$ passing both original rows and **avoiding all of $K$**. Install the two sites and their edge. The order is $L(C)+1$. An excess must use both sites, by the individual hypotheses. Section 1 forces the conclusion after trimming. In particular if shared points are nonisolated in both rows the ordinary individual tests suffice. For $L(C)=M(C)$ below a least failure the same argument works in any host of order $M(C)-1$ and cap at most $C$.

**Prescribed vertices.** Suppose distinct $x,y$ are absent from every intrinsic $C$-set of $H$. Suppose their common neighbourhood $K$ is independent and at most one point of $K$ is bare-adjacent to $x$, and likewise at $y$. Then one intrinsic $(C-1)$-set contains both $x,y$ and avoids $K$. Indeed take their whole neighbourhood rows. A $C$-set passing the weakened test at $x$ could take $x$ after dropping at most one point, impossible by the hypothesis at $x$. The other test is identical. In the resulting $(C-1)$-set a missing request could be inserted without any deletion, giving the same contradiction. This strengthens the ordinary joint inclusion conclusion of [CompletionVetoes](CompletionVetoes.md) by excluding the full common neighbourhood under these additional hypotheses.

Keeping the two absence hypotheses and independence of $K$ but allowing arbitrary bare counts, failure of this joint avoidance forces a $C$-set at one end whose **only** blockers there are at least two shared bare neighbours. This follows by negating the weakened test and using the same one-point exchange. No markedness tie or assumption that missing vertices exist is used.

### Arbitrary deletion budgets

More generally let $H$ have cap at most $C$ and order $L(C)-k$. For two distinct vertices $x,y$ with independent common neighbourhood $K$, write $d_i=C-\max_{T\ni i}|T|$ on safe sets of $H$. Let $b_i$ count bare neighbours of $i$ in $K$ and put $a_i=\max(0,d_i-(b_i-1)_+)$.

If $a_x+a_y>k$, then $K$ is nonempty and **one safe set of size at least $C-k$ contains both vertices and avoids all of $K$**.

First $d_i\le k$, since $k+1$ independent full copies of $i$ otherwise fit. Thus both allowances are positive. Install $a_x$ copies on $N_H(x)$ and $a_y$ on $N_H(y)$, completely joining opposite copies. A selection using only side $i$ leaves an old part of size at most $C-a_i$. Indeed if $i$ is absent, drop at most $b_i$ shared bare neighbours and insert it, and if present apply the definition directly. Therefore one can trim the installation to $k+1$ copies retaining both sides. An excess must use both, forcing $K\ne\varnothing$ and an old part of size at least $C-k$ avoiding $K$. Both vertices can be inserted if missing. Each individual blocker is absent and an edge between the two vertices would be marked with all common tips excluded. This proves the assertion.

For instance, deleting any $k$ points of one maximum-order graph gives the dichotomy above in the actual remainder. Below the first failing cap use $k=M(C)-|H|$. No compatibility of separately optimized deficit witnesses is assumed.

## 3. A consequence for forced companions

Here we can retain the original witnesses. In the maximum-order, minimum-mark, minimum-bare graph of [CompanionForest](CompanionForest.md), let $x$ force every member of $Y$, meaning that all maxima through $x$ contain $Y$. Assume $x\notin Y$. For each $y\in Y$ suppose $K_y=N(x)\cap N(y)$ is independent. Put $K=\bigcup_y K_y$.

Either one maximum through $x$ avoids $K$ and $Y$ is independent, or one maximum missing $x$ and at least one companion has only bare blockers at $x$, at least two of them, all in $K$ and adjacent only to missing companions among $Y$.

To prove this, recall the erasure argument. Erasing $xj$ gives a safe $(C+1)$-set containing both ends by the tie choices. Dropping either end gives an original maximum. Hence $x$ has no neighbour in $Y$, and every $j\in N(x)$ coexists in a maximum with the whole of $Y$. Thus $N(x)\cup Y$ is safe. The only possible additional triangle beyond these checks would use $y$ and two neighbours of $x$, excluded by independence of $K_y$.

Add one site on this union. A maximum $T$ must pass the row. Its only possible blockers at $x$ are originally bare neighbours made nonisolated in the union, hence members of $K$, each missing all its neighbours in $Y$ from $T$. If $x$ is absent there are at least two, since inserting $x$ after dropping just one would still miss a forced companion. If $x$ occurs, all of $Y$ occurs, giving the first alternative by row compatibility.

In particular if at most one bare neighbour of $x$ sees these companions, they must be independent and all their common contacts with $x$ can be avoided simultaneously.

## 4. A fixed domain where the supported join is essential

Take two disjoint chordless odd cycles of arbitrary lengths at least five. Add $u$ adjacent to one vertex in each cycle. Each cycle with its edge to $u$ is called a side. Give each edge of the two sides a separate tip adjacent to its ends. Add two isolated padding points $p,q$. Call this base $W$ and restrict both new rows to the union of the sides, excluding tips and padding. All subsets of this domain are safe. We arrange the following traces on $W$.

* The maximum traces are $e\cup f$, one edge from each side, **except** when both edges contain $u$.
* Every trace one below maximum is contained in one of those sets or in $\{u,p,q\}$, and $\{u,p,q\}$ occurs one below maximum.

For completeness use the [binary switches of PairTraceRows](PairTraceRows.md#3-realizing-traces-while-preserving-marked-edges) with the displayed four-sets and the special three-set as options. Use $m=|W|+1$ levels. At each level place the options at the leaves of a full binary tree. Each internal node supplies a disjoint edge whose two endpoints see respectively the options of its two child subtrees. There are no other tree contacts. For each option and each base point outside that option add a length-three path between them with private interiors. All new edges are bare. At fixed safe base trace $S$ the optimum size is
$$
 |S|+J+mb+m[\,S\text{ lies in an option}\,],
$$
where $J$ counts paths and $b$ counts internal nodes per level. Each path pays one except when both ends occur. Selecting $t>0$ options at a level loses both choices on exactly $t-1$ switches by counting branching nodes, so the bonus over selecting no options is one exactly when a compatible option exists. This proves both trace claims, including the exclusion of unsupported larger traces. Write $c$ for the resulting rank.

Use the whole sides as rows and join their sites. Each maximum is blocked on both sides. The intersection is $\{u\}$ with neither contact isolated. A joint selection avoiding $u$ one below maximum would have to retain at least one whole side edge, since the two defining edges are disjoint. The special trace contains $u$. Thus the joined output has cap at most $c$.

**Why no alternative bare join works.** Call a row successful alone if it blocks every maximum. It must block every cycle edge in at least one of the cycles. Otherwise two passing cycle edges together give a passing maximum. A row blocking every edge of an odd cycle contains that cycle in full. Indeed if a consecutive pair belongs to the row, both are nonisolated and membership propagates around the cycle: a nonisolated point cannot block the next edge without its other endpoint. Otherwise an independent subset would have to cover the odd cycle.

If a successful row omits $u$, take a cycle that it contains. The edge from that cycle to $u$ passes since the attachment point is nonisolated. Pairing that edge with each cycle edge on the other side shows the row contains both cycles. Consequently two disjoint successful rows cannot exist. Each must contain a whole cycle and at least one would omit $u$. A bare join therefore fails regardless of how the two rows are chosen within the common domain.

Nor can two successful unjoined sites work. Each row either omits $u$ or has it nonisolated by the full cycle it contains. Both pass the special three-set, giving an excess. The example is below extremal order and does not constrain contacts outside the stated domain.

[Finite checks](supported_opposites.py) test the formula and the trace construction. The outstanding step is finding profitable rows in an actual first failure.
