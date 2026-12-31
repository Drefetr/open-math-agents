# Inserting a family into complementary switches

[WeightedPatterns](WeightedPatterns.md) assigns high payments but does not require the candidates to occur together in a near-maximum. We can make them occur by changing the two comparisons **together**. One block assignment and its complement give disjoint safe sets. We choose the cheaper side for insertion and keep the expensive side as a simultaneous test.

At Ramsey order this either yields a common selection whose deficit is strictly beaten by the compulsory payments, or forces order $\log C$ separate base contacts per typical candidate in blocks also used by exterior blockers. A single collision no longer suffices for the latter. The comparisons can be mixed and the payments are transversal numbers. This does not give an exterior-only selection with the same matching price on a prescribed maximum.

## 1. Two prices on the same graph

Use the [switch setting](SwitchEntropy.md#1-a-simultaneous-price-for-any-partition) with index set $I$, representatives $t_i$ in a safe exterior selection $T$, blocks $\mathcal B$, and $s=C-|I|$. In particular all mixed conflicts between the original maximum $S$ and cleared exterior $O$ have two base points. For $U\subseteq\mathcal B$ write $B_U$ for the union of its blocks and $R_U=\{t_i:i\in B_U\}$. Then
$$
              F_U=B_U\cup R_{\bar U},\qquad F_{\bar U}=B_{\bar U}\cup R_U
$$
are disjoint safe sets, each of deficit $s$.

For $x\in O-T$ and a safe set $F$ disjoint from $x$, let $c_x(F)$ be the least number of points of $F$ whose removal permits insertion of $x$. This is the transversal number of the bare singletons and triangle pairs on $F$ at $x$. Put $a_x=c_x(I)$ and $b_x=c_x(R_{\mathcal B})$. We have the exact identity
$$
                c_x(F_U)=c_x(B_U)+c_x(R_{\bar U}).               \tag{1}
$$
No triangle through $x$ has one point on each side. All conflicts and all occurrence tests are original.

On the representative side choose any subfamily of blockers still of transversal number $b_x$. Mark the blocks containing their points, and call the set of these blocks $D_x$. These points also contain every minimum transversal of the full family. Indeed restricting such a transversal to the recorded points must still hit the subfamily and thus still have size at least $b_x$. This can be done separately for each candidate. On $I$ let $J_x=G[N(x)\cap I]$. Write $r_x$ for the matching number of $J_x$ on points in blocks **outside** $D_x$.

## 2. A finite selection lemma

Suppose $N$ candidates each have at most $A$ neighbours in $I\cup R_{\mathcal B}$ and $r_x\ge r$ for a positive integer $r$. For $0<p\le1/2$ put $g=p^2 r/4$. There is one ordered pair $(F^+,F^-)$ of complementary switches and an independent family $X$ of these candidates with disjoint neighbourhoods on the paired points such that
$$
 |X|\ge \frac{N p^2(1-p)^A}{4(1+C+AC)},\qquad
 h_x:=c_x(F^+)\ge \ell_x+g\quad(x\in X).            \tag{2}
$$
Here $\ell_x=c_x(F^-)$. We use only neighbourhood safety, which bounds degrees by $C$.

If at least half the candidates have $a_x\ge b_x+g$, take the original paired sides, base first. Otherwise work with the remaining half or more. Include blocks in $U$ independently with probability $p$. For each remaining $x$, with probability at least $(1-p)^A$ none of $D_x$ is included. Conditional on this event, the expected number $Z$ of edges of a fixed matching of $r$ edges outside $D_x$ lying wholly in $B_U$ is at least $p^2 r$. This uses probability $p$ for an edge internal to one block and $p^2$ otherwise. Since $Z\le r$, with conditional probability at least $p^2/2$ we have $Z\ge p^2 r/2$. No independence of these edges is assumed.

For such a success (1) gives
$$
 c_x(F_U)\ge b_x,\qquad c_x(F_{\bar U})\le a_x-Z .
$$
Indeed the recorded exterior blockers remain on the first side. On the second, $R_U$ misses a full exterior transversal, so no exterior blocker survives there. Any minimum base cover loses at least $Z$ points on restriction, proving the inequalities. Hence the price gap is at least $g$. Take one outcome attaining at least the expected success count. Greedily retain independent candidates with pairwise disjoint neighbourhoods on the paired points, losing at most $1+C+AC$ per choice.

**Actual insertion.** Remove a minimum transversal for each $x\in X$ on $F^-$ and insert all of $X$, obtaining $V$. The removals are disjoint. Independence prevents any new conflict using two candidates. Thus $V$ is safe, disjoint from $F^+$, and
$$
 C-|V|=s+\sum_{x\in X}(\ell_x-1).
$$
For every $Y\subseteq X$ the least number of omissions permitting $Y$ on $F^+$ is exactly $\sum_{x\in Y}h_x$, by the same disjointness and independence. In particular
$$
 \boxed{\quad \sum_{x\in X}h_x-(C-|V|)-|X|\ge g|X|-s .\quad}       \tag{3}
$$
Subtracting $|X|$ removes the credit for simply inserting the candidates themselves. With identical costs on both sides that trivial credit alone would not give a positive right side.

## 3. A power-scale consequence

Let $0<\epsilon<1$, $s=O(C^{1-\epsilon})$ and fix $0<\delta<\epsilon$. Suppose a pool of at least $\eta C^2/\log C$ candidates has $r_x\ge\lambda\log C$ for fixed $\eta,\lambda>0$. Then, for large $C$, we may take
$$
 |X|=\lfloor C^{1-\delta}\rfloor,\qquad
 h_x-\ell_x=\Omega(\log C),\qquad
 C-|V|=O(C^{1-\delta}\log C)=o(C).
$$
Indeed the total number of contacts with the paired points is at most $2C^2$. Keep at least half the pool with $A=\lceil(4/\eta)\log C\rceil$. Choose $p>0$ sufficiently small that $(1-p)^A\ge C^{-\delta/2}$ eventually. Equation (2) supplies $\Omega(C^{1-\delta/2}/\log^2 C)$ points before trimming. Apply the insertion just to the trimmed family.

Consequently the surplus in (3) is $\Omega(C^{1-\delta}\log C)$, and for a constant $\kappa>0$,
$$
                 \sum_{x\in X}h_x\ge (1+\kappa)(C-|V|+|X|).
$$
Both $F^+$ and $V$ have deficit $o(C)$. The surplus holds using **one** chosen comparison $V$ containing all the tested points. This implication requires no independence preprint.

## 4. What resistance forces

At first-failure order take a cleared cut and the [pairing from AbsorbingCycles](AbsorbingCycles.md#4-consequence-for-three-edges-per-owner) with $d=C-|T|=O(C^{1-\epsilon})$, $0<\epsilon<1/2$. Unless the maximal three-edge allocation has more than $C^{1-\epsilon}$ owners, we can take $s=O(C^{1-\epsilon})$ and blocks of order at most $H=\lceil C^\epsilon\rceil^2$.

On any pool of size at least $\eta C^2/\log C$, all but at most $\eta C^2/(4\log C)$ candidates have a matching of size at least $2\lambda\log C$ in $J_x$ for some $\lambda>0$. This is the [cleared matching estimate](ExteriorContacts.md#2-many-simultaneous-requests-in-the-reverse-direction) after the $s$ missing points, using its cited independence input. If at least $\eta C^2/(4\log C)$ have $r_x\ge\lambda\log C$, Section 3 applies. Otherwise at least half the original pool have $\lambda\log C$ disjoint link edges each meeting blocks in $D_x$.

Select one endpoint $i$ in such a block per edge, and an index $j$ there whose representative occurs in a recorded exterior blocker. We obtain $\Omega(C^2)$ triples $(x,i,j)$, each with
$$
             x\sim i,\quad x\sim t_j,\quad i\ne j .
$$
The last assertion follows from the cleared cut. Every contact to $t_j$ has an original bare or triangle witness on the representative side. Within a candidate the indices $i$ are distinct, but the indices $j$ may repeat.

For a more explicit concentration test, discard index pairs with fewer than $c C/H$ assigned candidates for a sufficiently small fixed $c>0$. There are at most $CH$ pairs, so $\Omega(C^2)$ triples remain. A first index costs at most $C$ triples. A second index could cost more because of repeated use by one candidate. Restrict first to candidates of at most $A=O(\log C)$ contacts as in Section 3, keeping a positive fraction of the candidates and the same order of triples by taking exactly $\lfloor\lambda\log C\rfloor$ per candidate. Then each second index costs at most $AC$ triples. Greedy disjoint selection gives $\Omega(C/\log C)$ disjoint index pairs, each with $\Omega(C/H)$ common neighbours. Each list is independent by its shared base point. Lists for different pairs may overlap.

This alternative requires neither a particular initial entropy failure nor an initially colliding candidate. It uses only the actual alignment of exterior constraints with many disjoint base edges. The remaining difficulty is to rule out that alignment or turn the paid insertion into an order gain. In particular $F^+$ can contain representatives and $V$ can contain base points. The surplus does not by itself imply a safe set larger than $C$.

## 5. Equal initial prices can separate

Take two disjoint copies of a triangle-free graph of order $n$ and independence number $a$. In each choose a maximum independent set, orient edges incident to it toward it, and orient the rest arbitrarily. For every point $i$ outside that independent set add an exterior representative seeing $i$ and its out-neighbours only, as in the [orientation control](ReverseStars.md#exact-cap-control-for-stars). All representatives are independent. The original points are the base and the nonsinks are paired. Every paired link is covered by its own index, so singleton blocks suffice.

On the paired points of the first copy take a maximal matching of size $m\ge(n-2a)/2$. Partition its edges into $u$ nonempty groups. Add one independent candidate per group seeing the group's endpoints and as many private representatives of the second copy as the cover number $b_x$ of the induced graph on those endpoints. There are enough representatives since the endpoint sets are disjoint. Give each candidate two more private base points joined to each other and to that candidate. These are the only additions.

The base has size $C=2n+2u$ and is safe. The only exterior edges are bare candidate–representative pairs with no common base neighbour. The graph is four-clique-free. In either original copy, among any selected base points the sinks of the restricted orientation are independent. Each nonsink forbids its own representative, so at most $n$ points in that copy including representatives can be selected. Each private triangle contributes at most two. This proves exact cap.

Each candidate has initial prices $b_x,b_x$. Take the first copy's paired base and the second copy's representatives together. The new price is $2b_x$ there and zero on the complement. Thus all $u$ candidates enter the latter, while the former charges at least $2m$ in total. Here $s=2a+2u$. Along triangle-free Ramsey graphs with $a=o(n)$ take $u\to\infty$, $u=o(n)$, so $2m-s=\Omega(n)$. The order is below Ramsey order. This shows why the comparison can gain even under exact equality of initial prices, and why an insertion surplus alone is compatible with exact cap.

[Checks](complementary_switches.py) compare the prices with direct insertion on finite graphs. This is a paper argument.
