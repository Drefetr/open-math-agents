# 120 supplement VIII · Several pins on the same repair

**Paper result.** For a disputed positive base, all its positive pins can be tested together by pairs of directed paths meeting a single constraint. The paths may cross between the two endpoints at already covered tips. Every possible repair choice at a pin forces an entire incoming even cycle in the actual second remainder, even if that cycle needs the other endpoint. The incoming steps can be selected from critical maximum sets. At a reused label these same sets have to supply a simultaneous matching for the other endpoints, with an odd exchange path for each pair. Sections 4–5 relate its ends to the repair constraints. The tests give conditional exclusions. I do not prove unconditional no-reuse.

## 1. One directed graph for all positive pins

Use the closest actual signings of [Through §§1,6](Through.md), minimizing differences on $D$. Fix a second-only edge $op$ in $D$ and try to make it negative in both copies. Keep every other agreement and free the other marked spokes at both centres. Use the residual systems of Through §6, with positions at agreeing spokes identified across copies. Every constraint forbids both of its positions to have some sign $s$. For every tip in either copy add a constraint of sign **negative** between the two spokes there. These last constraints will be called bridges. There are no other constraints to test since every triangle affected by the change uses one or both centres.

Temporarily omit the bridges violated by the old values. They are precisely the second-copy positive pins of $op$, including nonprivate pins. At each such tip $v$ both $ov,pv$ are negative. One must flip at least one of these two positions. The remaining system is satisfied by the old values. On its positions form a directed graph and a set of forbidden pairs as follows.

* If a constraint of sign $s$ joins old values $s,-s$, draw an arrow from the first to the second.
* If it joins $-s,-s$, make its two positions a forbidden pair.

These are all possibilities. For a requested flip at $x$ let $A(x)$ consist of $x$ and every vertex from which $x$ can be reached. An arrow demands that flipping its head flips its tail. A forbidden pair cannot have both ends flipped. Thus the union of $A(x)$ over requests is the least set of changes satisfying the arrow requirements, and works exactly when it contains no forbidden pair and meets every omitted bridge.

**Exact joint obstruction.** Choose one position of each omitted bridge. For every choice the resulting union contains a forbidden pair. Otherwise switching that union agrees on $op$ without losing any previous agreement, contrary to closest distance. Equivalently, forbid any two choices $x,y$, possibly equal, for which there is a forbidden pair $d,f$ with directed paths
$$
 d\leadsto x,\qquad f\leadsto y .
$$
Paths of length zero are allowed. The resulting binary system on the pins must be impossible. This version eliminates the already covered terminals without freezing their assignments. A forbidden pair can be a minority base in a residual link or a bridge with two positive spokes. In particular the two paths need not lie in one link or even in one copy.

Take a minimal nonempty subset of omitted bridges with impossible choices, still keeping the same directed graph and forbidden pairs. At every pin in this subset both choices lead by implications to their opposite, using only the subset. Indeed deleting the pin leaves a solution. If closing a chosen literal under implications gives no clash, override that solution on reached pins. Any violated clause would have forced the opposite choice at its other end. A clash gives a path to the opposite literal by contraposition. Each step of such a return now has the two-path certificate above. This couples several pins without requiring a particular available private pin to be essential.

## 2. Even cycles that survive removal of the tested edge

Write $K_s$ for the full side of sign $s$ in the second remainder, including host bare edges. Both have independence number $q=C-2$, and each edge is critical by [README §2](README.md). We also use the **ambient** cap $q$ of the remainder.

For any marked spoke $ob$ of sign $s$, choose a $(q+1)$-set independent in $K_s-ob$ and remove $o$, leaving $X_b^o$. It is a maximum independent set of $K_s$ with $b$ the only $K_s$-neighbour of $o$ in it. Conversely any such top avoiding $o$ works. There must be a point $d$ of this top with $od,bd$ both of sign $-s$. Indeed adding $o$ would otherwise be ambient-safe. No bare edge can occur and every triangle must use the sole side edge $ob$. Denote the nonempty set of these witnesses in the top by $I_b^o$. The same argument works with $p$ as centre.

Now take **only the second-copy positions** in §1, including identified positions, and use only arrows of that copy. Every position has an incoming arrow even after removal of the tested edge, and one can choose such an arrow using **any** of the above tops.

* At $ob$ with $b\ne p$, a chosen $d\ne p$ gives the arrow $od\to ob$ from the triangle $odb$.
* If $d=p$, then $op,pb$ are positive and $ob$ negative. Use the bridge $pb\to ob$. It was retained because $pb$ is positive.
* Interchange the centres for the other layer.

Choose one predecessor everywhere. Following predecessors from any requested position eventually reaches a simple directed cycle feeding it. Signs alternate. The cycle has length at least four since a single actual constraint cannot point both ways and there is just one constraint per pair in this copy. It can cross the two layers. Every such cycle and its path lie in the forced changes of §1. This is stronger than finding an even cycle before the tested edge was removed. The argument for the replacement bridge uses the positive sign of $op$ in copy two, and is not claimed in copy one.

Two useful consequences follow. A forbidden pair in any one such incoming set eliminates that choice. Also, if two choices reach the same cycle by following their selected predecessors, their forced sets both contain the whole cycle **and every predecessor of that cycle**, regardless of which way the other pins are assigned. All these statements hold after any maximum-set exchanges preserving the single-contact conditions, with the predecessors selected anew.

## 3. Simultaneous matching at a reused label

Let $v$ be a positive pin at $op$. Work on $K_-$ and abbreviate $X=X_v^o$, $I=I_v^o$. For any subset $S$ of the negative neighbours of $v$ other than $o$, one has
$$
 |N_{K_-}(S)\cap(X\setminus\{v\})|\ \ge\ |S|.
$$
Indeed all of $S$ and $o$ lie outside $X$, and are independent together by triangle freedom of $K_-$. Remove $v$ and the indicated neighbourhood from $X$, then add $o$ and $S$. The unique-contact condition and the cap on independence prove the inequality. Hence distinct representatives exist by Hall's theorem.

Take in particular **all** $c$ with $oc$ positive and $vc$ negative. Each is an outgoing step $ov\to oc$ in the original link at $o$ before removing $op$. Every representative $r_c$ is outside $I$, since any $d\in I$ misses $c$ by clique freedom on $o,v,d,c$. Thus in the same top we have
$$
 \{v\},\quad I,\quad \{r_c:c\text{ as above}\}
$$
pairwise disjoint. This is a neighbourhood test, not just a size bound. For instance if $v$ pins both $ta,tb$, choose $o=t$. The **same** incoming witness $d$ supplies both returns and misses both $a,b$. Two distinct other points of $X$ must block $a,b$ by negative-side contacts. A single shared blocker cannot suffice. These contacts may be bare. If the two pins have different tip endpoints, Hall's inequality still applies to all their other negative neighbours at $v$, but the exclusion from $I$ requires adjacency to $o$.

There is a dual use at one endpoint $o$ with several pin labels. For the positive top $X_p^o$ in $K_+$ all positive pins of $op$ lying in this top are exactly $I_p^o$. They form a nonempty batch. For every $v$ in it, the negative top $X_v^o$ supplies the preceding matching, with $p$ among the demands. No identification of the positive and negative tops is asserted.
## 4. Two disjoint paths between different pins

Here is a general exchange lemma. In a graph of independence number $q$ let $X,Y$ be independent $q$-sets and $S$ an independent set outside their union. Write
$$
 A=X\setminus Y,\quad B=Y\setminus X,\quad
 h=|X\cap Y\cap N(S)|,\quad m=|A|=|B|.
$$
There is a perfect matching between $A,B$, since replacing the neighbours of any subset of $B$ in $X$ by that subset gives Hall's inequality. Fix **any** such matching, writing its edges $a_i b_i$. There must be at least $|S|-h$ vertex-disjoint paths from $A\cap N(S)$ to $B\cap N(S)$, starting and ending with matching edges and alternating between matching and nonmatching edges.

Indeed on the indices put $i\to j$ when $i\ne j$ and $b_i a_j$ is an edge. Sources have $a_i\in N(S)$ and targets have $b_i\in N(S)$. A common index is a path of length zero here. If deleting $k$ indices separates sources from targets, choose $b_i$ on indices still reachable from remaining sources and $a_i$ on the others, omitting the deleted indices. This is independent by reachability and avoids $N(S)$. Add the common part outside $N(S)$ and all of $S$. The size $q-k-h+|S|$ forces $k\ge |S|-h$. The vertex form of Menger's theorem gives the paths (equivalently split each index with capacity one, attaching the source and target sets with unrestricted capacity). Expanding each index to its matching edge proves the assertion.

Apply this in $K_-$ with $S=\{o,p\}$ and
$$
 X=X_v^o,\qquad Y=X_u^p
$$
for **any** two positive pins $v,u$ of $op$. Both tops omit both centres, since each contains its own pin, adjacent negatively to both. Every common contact must be $v$ or $u$ by the single-contact conditions. When $v\ne u$, neither is common, since $v$ would be a second contact at $p$ in $Y$, and similarly for $u$. Consequently:

* Different pins require two disjoint alternating paths. Their starts see $p$ and their ends see $o$ in the negative side. The two pin labels themselves are nonadjacent, so a path connecting those labels cannot consist of one matching edge.
* For $v=u$ the common contact is precisely $v$. A separate odd path must join a blocker of $p$ in $X-v$ to a blocker of $o$ in $Y-v$. Neither end can come from the corresponding incoming set $I_v^o,I_v^p$ by §3.

There is also a same-centre path for $X_v^o,X_u^o$ with distinct pins, using $S=\{o\}$. It must connect the two pins themselves and has length at least three. All these paths use actual side edges, possibly bare. They are not implication paths.

For fixed $b,o$ one may first exchange any two tops $X_b^o$ by taking either shore of each component of their symmetric difference, retaining the intersection. Each component is balanced by the perfect matching, and $b$ is common. The unique contact condition is preserved. Thus the incoming sets, matching and path requirements hold on **every** such exchange. In particular either a witness in $I_b^o$ is common or one component carries witnesses on both shores. Otherwise choose shores avoiding them all. This applies in either sign, including to the positive pin batches of §3.

## 5. Reading exchange contacts in the repair graph

Consider a path start $r$ from §4 in $X_v^o$, different from $v$. It is a blocker of $p$. Exactly the following alternatives are available.

* If $r$ sees $v$, then $vr$ is positive by independence in $K_-$, and $pr$ is marked negative. The positions $pv,pr$ form a forbidden pair in the layer at $p$. In particular a reachability path $pr\leadsto pv$ eliminates the choice of flipping $pv$. More generally $pr\leadsto x$ forbids that choice together with a request at $x$.
* If $r$ sees $o$, then $or$ is positive and $pr$ is marked negative. The covered bridge gives $or\to pr$, so every change at $pr$ also forces $or$ and its incoming cycles.
* Otherwise $r$ misses both $v,o$. This includes every bare blocker. No implication involving the missing edges may be inferred.

The first two cases are disjoint by clique freedom. At the other end interchange $o,p$ and use its own pin. These same rules apply to the representative for $p$ in §3. If the start is $v$ itself, its bridge is one of the omitted constraints, not a covered bridge.

**Combined exclusion tests.** For each pin choice one may retain just the predecessors selected by exchanged critical tops in copy two, including the replacement bridges of §2. This gives a necessary subset of the flips. Complete it by adding all predecessors from both copies before testing forbidden pairs. Equivalently use the full sets $A(x)$ directly. The following are sufficient to exclude the proposed configuration.

1. Any live exchange fails the matching or disjoint-path bounds. For example a single separating matched pair between the two contact sets of distinct opposite-end pins is impossible, even when there is one long alternating path.
2. One can choose a side of every omitted bridge so the forced sets jointly contain no forbidden pair. In this test the two-path obstructions can be checked pairwise, including loops. Equivalently every minimal impossible family must have the two returns of §1. Checking only selected cycles cannot certify the absence of other forced changes.

There is a useful test in the opposite direction for locating where an obstruction can be supported. For a fixed selection of requests let $F$ be the union of their forced sets. Suppose $pv\in F$. At $X_v^o$ every blocker $r\ne v$ of the first kind with $pr\in F$ already certifies failure of that selection. If no such certificate occurs, the exchange paths must still exist after discarding these starts, and likewise for the opposite ends when their corresponding pin choices belong to $F$. Thus a separator smaller than the bound after that filtering forces an actual two-path obstruction for the selection. This last deduction eliminates a **repair choice**, not the first failure. A contradiction by repair requires one successful choice covering all pins.

## 6. Boundary

The argument needs no common signing on $D$ and no criticality at rank $C-3$. It does not prove the two exclusion tests exhaustive. The live exchanges can have enough independent paths, while conflicts supported by other labels or other pins can obstruct every repair. In particular one cannot identify a path of side edges with a sequence of implications just because their endpoints coincide. Unconditional exclusion of private-witness reuse remains open. These are paper proofs, with no Lean compilation or fixed-order search.

## 7. Local checks

Run [coupled.py](coupled.py) with assertions enabled from the repository root.

~~~text
python -B RamseyRelative/Parallel/120-domains/coupled.py
exchange deficits 0 to 3 1200 2064 768 64
requests 1288 infeasible 42
~~~

The exchange check fixes three matching edges, varies all six possible additional bipartite edges and all contact sets on each shore. For each of the 4096 inputs it compares the smallest separating index set with three minus the largest independent retention off contacts, enumerating both directly. The repair check uses two omitted bridges and an extra position in each layer. It varies the extra signs, presence and signs of the four within-layer constraints and presence of a covered bridge, retaining only old satisfying assignments on these constraints. For every choice on the omitted bridges it compares directed closure and forbidden pairs with all 64 new assignments. These are local identities, with no claim that the inputs are full first failures.
