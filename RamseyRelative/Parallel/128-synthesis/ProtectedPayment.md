# Three selections and a payment after all deductions

[BothDeficits](BothDeficits.md) obtained a price beating either deficit after subtracting the inserted population. Here we use a third selection to beat the **sum** after that subtraction. The argument succeeds for independent insertions when many independent owners have bare contacts. With general safe insertions it leaves a specific obstruction involving marked edges on two prescribed selections.

The result is a comparison of actual selections. A positive payment by itself does not supply a graph of larger order.

## 1. The accounts

Use a four-clique-free graph of safe rank $C$. Freeze all original bare edges and triangles. For a safe set $F$ put $d_F=C-|F|$. If $Y$ is safe and disjoint from $F$, let $c_F(Y)$ be the fewest points to omit from $F$ to admit all of $Y$. In particular this accounts for triangles with **two** points of $Y$. For a singleton $x$, its blockers on $F$ are bare neighbours as singletons and pairs forming triangles with $x$. Their transversal number is $c_F(x)$. A support $K\subseteq F\cap N(x)$ preserves that price if $c_K(x)=c_F(x)$.

For disjoint safe $V,E$ and $Y\subseteq V$ the target at integer margin $H\ge1$ is
$$
                  c_E(Y)-|Y|-d_V-d_E>H.                             \tag{1}
$$
Prescribe three pairwise disjoint safe sets $S,T,R$ and put $D=d_S+d_T+d_R+H$.

**Independent case.** Suppose there are $m\ge 64(A+1)D$ distinct independent points $x_i$ outside the three sets, distinct independent $s_i\in S$ with $s_ix_i$ bare, and pairwise disjoint supports $K_i$ on $T$ preserving the respective prices, of size at most $A$. Then (1) holds with $Y$ independent.

**General case.** Either (1) holds for a safe $Y$, or the following structure exists. Delete at most $4D$ points from each of $S,T$, leaving $S',T'$. One can fix a graph $P$ of at most $2C$ edges across $S',T'$, oriented with outdegree at most one, with the property below. If both directions are nominated on an edge one may keep just one orientation. The construction uses the nominations before forgetting directions.

Consider independent $x_i$ outside the three sets with pairwise disjoint blockers $B_i$ on $S'$ and pairwise disjoint supports $K_i\subseteq T'$ preserving their prices on **all of $T$**, of size at most $A$. If
$$
                          P[B_i,K_i]=\varnothing\quad\text{for each }i,
$$
then
$$
                            m<1024(2A+5)D.                            \tag{2}
$$
The same $P$ works for all choices of candidates, blockers and supports, and with $S,T$ interchanged. Each nominated edge belongs to an actual mixed conflict in $S'\cup T'$. Section 5 gives the resulting condition on almost all individual candidates at Ramsey order.

## 2. Why a protected insertion pays

Suppose we can choose indices $I$, $k=|I|$, and insert $B=\bigcup_{i\in I}B_i$ into $T$, obtaining a safe
$$
                  W=(T-L)\cup B,\qquad |L|\le |B|+D+e,
                  \qquad L\cap\bigcup_{i\in I}K_i=\varnothing .
$$
Here the $B_i$ can equally well be the singletons $\{s_i\}$ of the independent case. Put $X=\{x_i:i\in I\}$. By independence of $X$ and disjointness of the supports,
$$
            c_W(X)\ge \sum_{i\in I}c_T(x_i)+k\ \ge\ c_T(X)+k.        \tag{3}
$$
Indeed each retained support charges its original price, and each disjoint $B_i$ costs at least one more. No blocker on $R$ is assumed private.

If $c_R(X)>c_T(X)+D$, insert $X$ at minimum cost into $T$ and compare against $R$. Otherwise insert $X$ at minimum cost into $R$ and compare against $W$. Inserting into a side $F$ produces deficit $d_F+c_F(X)-k$, so the population term cancels exactly. The first comparison gives (1) directly. The second gives at least $k-D-d_R-d_W$, with $d_W\le d_T+D+e$. Since $d_T+d_R+H\le D$, the sufficient threshold is
$$
                               k>3D+e.                              \tag{4}
$$
The inserted family tested in (1) here is independent even if the intermediate $B$ is not.

## 3. Choosing common centres

If some $B\subseteq S$ has $c_T(B)>|B|+D$, (1) already holds, and likewise in reverse. Assume neither occurs. For each $s\in S$ inspect its blockers on $T$. While some owner has price at least two on the remaining points, remove the support of two disjoint blockers of that owner. These exist because the pair blockers form a triangle-free graph in the link of $s$. An intersecting family of singletons and pairs with no triangle has a common point. After $l$ removals, the set of owners used has size at most $l$ and price at least $2l$ on the initial $T$, by disjointness of all reservations. Thus $l\le D$. Repeat in reverse, removing at most $4D$ points on each side. On the two remainders nominate from each owner one common point of all its blockers if any. This defines $P$.

For a family as in (2), put an arrow from index $i$ to $j$ if a point in $B_i$ nominates a point in $K_j$, or a point in $K_i$ nominates a point in $B_j$. There are no loops, and outdegree is at most $A+2$. There is an independent subfamily of size at least $m/(2A+5)$ by the average-degree bound. Restrict to it and put $K$ equal to the union of its supports. Now no nomination crosses between $K$ and the retained blocks.

In particular no $t\in K$ has a blocker contained in the union of the blocks. A conflict using $K$ when inserting some blocks can therefore only be a triangle with one block point $s$, one $t\in K$ and the nominated centre $z_s\in T'-K$ of $s$. We call $z_st$ a threatened pair for the block of $s$. This list includes **all** such triangles. Subsequent restrictions to fewer blocks or a smaller exterior use this same list of threats restricted to surviving points, shrinking $K$ when indicated.

### Shorter proof for independent owners

In the independent case only run the first removal procedure with owners among the $s_i$. If a subset of these owners violates the price bound, it is already an independent answer. Otherwise discard indices whose $K_i$ meet the at most $4D$ removed points. From the others draw just the arrows from $s_i$ to the index of its nominated centre, if any. A loop is impossible because $s_ix_i$ is bare and the centre in $K_i$ would be a common neighbour. Retain at least $(m-4D)/3$ indices without arrows between them. Insert their owners by dropping the removed points and at most one centre per owner. There are no triangles with two inserted owners. All retained supports survive, so Section 2 applies with $e=4D$. This proves the independent assertion.

## 4. Paying for protection in the presence of triangles

Assume the opposite of (2), so Section 3 gives at least $1024D$ blocks without arrows between them. A forced centre need not belong to a minimum deletion for a **group** of blocks. We need a simultaneous way to pay for the centres that are used.

Maintain a preliminary deletion $Z\subseteq T$, initially $T-T'$. Whenever points are added to $Z$, discard the blocks whose supports they touch. A block can also be discarded voluntarily. Use the following rule on the remaining blocks and exterior.

**Reservation rule.** Suppose for each selected block we can cover all its surviving threatened pairs by specified centres outside $K$, and for every specified centre there is a threatened pair using it, with these witness pairs disjoint across all specified centres. Then the insertion in Section 2 is possible with $e=|Z|$.

Indeed take a minimum omission set on $T-Z$ to admit the selected blocks. Its cost is at most $|B|+D$ by the original price bound. Remove all points of $K$ from that omission set and add the specified centres. Every added centre not already paid for had to be paid for at the other end of its witness pair. These refunds are distinct. All newly exposed conflicts involve $K$ and are covered by the centres. Restore the preliminary bill $Z$ to the omissions. This proves the rule, including the case of no threatened pairs.

* First take a maximal family of distinct blocks each supplying **two** threatened pairs, with all their exterior endpoints disjoint. If there are at least $8D$ blocks, use them. Each block has at most two possible centres, so the two pairs certify both. The rule and (4) apply since $|Z|\le4D$.
* Otherwise discard those blocks and add the exterior endpoints of the reserved pairs to $Z$. This adds fewer than $32D$ points and discards fewer than $40D$ blocks in total including the chosen ones. Now no block has two disjoint surviving threatened pairs. Its pairs form a bipartite graph across $K$ and its complement, hence are empty or form a star.
* If a nonempty star has no common centre outside $K$, its common end $t$ lies in $K$. Draw an arrow to the block owning the support containing $t$ if that block is still present. A loop would give two different centres and hence two distinct points of the same block adjacent to $t$. These form a triangle with $x_i$, and $t\in K_i$ sees all three, a four-clique. Retain at least a third of the remaining blocks without arrows between them and restrict $K$ to their supports. All stars of this problematic kind disappear. Each remaining nonempty list now has a common centre outside $K$.
* Take a maximal family of disjoint threatened pairs with distinct blocks. If it has at least $40D$ members, the rule applies with one centre per chosen block and $|Z|\le36D$. Otherwise discard these blocks, add their pair endpoints to $Z$ and discard blocks whose supports are touched. Fewer than $120D$ blocks are lost in this step. No threatened pair remains on the survivors. We have $|Z|\le116D$ and at least $(1024-40)D/3-120D>119D$ blocks. Use all of them in the rule.

Every case gives (4). This proves the general assertion. Shrinking $K$ at the arrow step is legitimate since any threat to a smaller support union was already a threat to the larger one with its centre outside that larger union.

## 5. Consequences at Ramsey order

Let $G$ have order $n>M(C)$ at the least failing cap. Take any original maximum $S$ and successive intrinsic maxima $T,R$ after removing the earlier sets. All three are originally safe. Each deficit is $O(\sqrt{C\log C})$. Indeed a positive deficit $d$ after at most $2C$ deletions gives $M(d)\le M(C)-M(C-d)<2C$ by disjoint union and comparison. Use [classical Ramsey growth](RankLoss.md). Take $H=\lfloor C^{1-\epsilon}\rfloor$ for any fixed $0<\epsilon<1/2$.

**Independent outcome.** If $S$ has an independent subset of size $C-O(C^{1-\gamma})$ for some fixed $\gamma>0$, the independent conclusion (1) holds for large $C$. More generally it suffices that a positive fraction of the exterior has a bare contact to one independent subset of $S$.

For the first assertion, call the subset $J$. Exterior points without a bare neighbour in $J$ have independence number at most $C-|J|$, since an independent group among them can join the independent $J$. There are at most $(C+1)(C-|J|)=o(n)$ such points by maximum degree at most $C$ (every neighbourhood is safe). For the more general hypothesis, trim to $A=O(\log C)$ contacts on $T$ per candidate, retaining a positive fraction by the $C^2$ incidence bound. Choose a bare contact for each and take all its $T$ neighbours as support. Greedily enforce disjointness and independence. Each choice excludes at most $1+C+(A+1)C$ candidates. This supplies $\Omega(C/\log^2 C)$ indices, more than required.

**Obstruction for safe insertions.** If (1) fails for all safe insertions, take the common nominations of Section 3. For all but $o(n)$ exterior points $x$, **every** blocker $B$ on $S$ has a point joined by a nominated edge to **every price-preserving support** on $T$, in the sense that $P[B,K]$ is nonempty for every such $K$. The same holds in reverse. In particular almost no exterior points have bare contacts to either side.

Indeed discard neighbours of the exceptional points removed in Section 3, at cost $O(DC)=o(n)$. If a positive fraction still admit a violating pair, trim to $A=O(\log C)$ contacts on $T$, choose one violating pair per candidate and greedily select as above, now excluding at most $1+C+(A+2)C$ each time. This contradicts (2). A bare singleton cannot have the required edge since it would acquire tip $x$.

This obstruction is nonvacuous on both sides. On either side at most $d_F(C+1)$ exterior points lack a blocker, by adjoining a greedy independent set of such points to $F$. Thus for almost every candidate the nominated edge occurs in a triangle with tip $x$. The edge also belongs to an original mixed conflict between the two sides, necessarily a triangle since it is marked. Its other tip is inside $S\cup T$. In particular, discarding nominated edges with fewer than $C/\log^2 C$ exterior tips costs only $o(n)$ candidates.

### Disjoint internal and external witnesses

There is also a packing consequence, without assuming that the internal tips are spread out. Under the same resistance, one can find $\Omega(C/\log^3 C)$ **vertex-disjoint induced diamonds**. Each has a spine in the same $P$, one tip in $S'\cup T'$ and one exterior tip. The exterior tips can be chosen independent in any prescribed region of order $\Omega(n)$. Each spine has $\Omega(C/\log C)$ possible exterior tips in that region.

To prove it, at each step remove from $S',T'$ just the previously used internal points. Keep a nomination only while the owner still has a blocker in the remaining opposite side and the owner survives. This leaves common centres, since every remaining blocker originally contained the nominated point. Apply the proof of (2) to these smaller sides, with the new total deficit in $D$. It works for these inherited nominations because the proof after Section 3 needs only the common-centre property. No second cleaning is needed. For up to $\lambda C/\log^3 C$ steps the new $D$ is at most $9D_{\rm initial}+3\lambda C/\log^3 C$.

Exclude the three original sides and the closed neighbourhoods of all used exterior tips. This costs $o(n)$. On a positive fraction of the prescribed region both sides have blockers, by the independent extension bound above with the new deficits. Trim to $A=O(\log C)$ contacts on the two smaller sides together. If a fixed positive fraction of this pool had no surviving nominated edge with both ends adjacent to the candidate, the greedy selection would supply at least $c_0 C/\log^2 C$ clean indices for some constant $c_0>0$ independent of the step. This exceeds the bound (2) for sufficiently small fixed $\lambda$ and large $C$. Hence a positive fraction of the region tips surviving nominations. By averaging over at most $2C$ edges one has $\Omega(C/\log C)$ available tips. Use one and the owner's actual opposite-side blocker, which is a pair because the nominated edge is marked. The two tips cannot be adjacent by four-clique-freeness. This is the next diamond.

In particular one may take the region from [ContactBudget, Section 4](ContactBudget.md#4-all-partitions-of-the-original-graph). The argument does not require expansion and does not assert the internal points belong to that region.

## 6. Scope

The safe comparison can stop at an expensive multi-point insertion in Section 3. Its inserted points need not be independent. In the protected construction itself the final insertion is independent. The result does not rule out the marked obstruction, nor does a positive net comparison alone contradict maximum order. The three banks arise in one graph by deletion. No equality between separately extremized graphs is required.

[Checks](protected_payment.py) exercise the payment identity, the need to protect a support, the two-centre refund, the exclusion of a loop and the size bounds.
