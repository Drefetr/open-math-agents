# 43 · Two cross erasures on independently indexed layers

**One free label suffices.** In the outer construction of [Walk §§1–5](../36-synthesis/Walk.md) or [32, TwoEdits §2](https://github.com/Drefetr/open-math-agents/blob/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088/RamseyRelative/Parallel/32-triple/TwoEdits.md), two cross erasures give gain $g+1$ whenever $g\ge1$. Keep all new vertices independent, enlarge one free row while retaining every incidence, and add a row. For $g\ge2$ one can instead keep all $g$ rows **exactly**, adding one edge between two of their vertices. The same edits and new graph work on every signing and sign satisfying the outer hypotheses. Neither repair requires matching enumerations, a particular covering map, nondivisibility, inner editability or a root clause.

Consequently the **$d=3,g=2$ price is exactly two** on the live Walk family, including independent indexing and admissible choices of private covers. The lower bound uses Walk §3, which allows all changes of at most one old unordered pair and arbitrary new graphs. The upper bound here needs just the outer structure. Under blockage, $g+1$ is also the exact maximum gain for $g\ge1$ among at most two **cross erasures**, allowing arbitrary new graphs. Other two-edit choices can do better, as in Walk §4.

If both the $g$ rows and independence of the new vertices are fixed, there is an exact predecessor criterion, with a correction for targets using the default maximum. [Covers](Covers.md) proves the majority statements and gives genuine failures of this restricted protocol, including $b=3k$ with the ten-clause links. [Zero](Zero.md) treats **$g=0$**. With no shared terminal core it classifies *all* two-edit possibilities for the first vertex. It gives a genuine three-deletion example with the links of 32 where the first vertex costs **three** old edits. [Shared](Shared.md) gives a separate exact-price-three example with the ten-clause links of 31 and all core guards inside the two private layers. Duplicating the guards at the outer level restores a two-edit repair there. These zero-label examples lack the pair premise.

## 1. Hypotheses and the count on the final graph

Fix one terminal side $H$, with markings frozen before deletion. Write $Y_i$ for the private layers (called $X_i$ in TwoEdits), $W$ for the possibly empty shared terminal core and $[b]$ for the common set of auxiliary edge indices. The layers need not be isomorphic.

* $H$ is triangle-free. There are no $Y_0$–$Y_1$ edges. Put $J_i=H[Y_i\cup W]$, with $\alpha(J_i)\le k$ and $|Y_i|=b\ge k+5$. A private point is $y_{i,v}$, $v\in[b]$. Each $T_i(v)\subseteq[b]$ is an independent $k$-set in that layer containing $v$. Write $D_i$ for the fixed default independent $k$-set. Identify sets of indices with their points **in the indicated layer**. In the host constructions all prescriptions are host-independent.
* Targets $Z$ have distinct private labels. The only edges inside $Z$ are $b$ disjoint auxiliary edges with labels $p_s,q_s$ on edge $s$. No target sees either private layer. Auxiliary targets miss $W$. Other targets may be guards on independent core points or have no surviving core contacts. Denote these **nonauxiliary** targets by $Z_*$. In the live constructions $Z_*\ne\varnothing$ by root padding.
* Add $g$ free labels with set $F_{\rm free}$ and put $m=|Z|+g$, $C=m+k$. Each independent class $U_i$ has one point $u_{i,t}$ per label. Cross edges join unequal labels exactly. A class point sees its own target $z_t$ if private, no core point, and exactly $B_{i,t}$ in the layers. Here $B_{i,t}=T_{1-i}(s)$ for either end of edge $s$, and $D_{1-i}$ otherwise. These outer edges are bare in the host.
* **Blockage**, used for projection bounds and where stated, means every independent subset of $J_i$ is disjoint from some independent $k$-set there. See [Blocker §1](../../Traces/Blocker.md). The response may use $W$.

The standard free vertices $x_t$ have rows $\{u_{0,t},u_{1,t}\}$, one for each free $t$, and initially no edges to one another. A row is the whole old neighbourhood of a new vertex. All cross edits below are erasures. For independent new vertices it suffices for triangle-freeness that each row be independent in the edited old graph. Along a new edge its two rows must also be disjoint, and the new graph must be triangle-free.

**Counting rule.** Test an arbitrary independent set in the output. With neither class or both classes, at most four class points occur after at most two cross erasures. Each opposite point permits only the equal label and its erased pairs. A projection of size three needs both erasures at the same opposite point, and two projections of size at least two must both have size two. Thus for at most $g+1$ new vertices the bound is
$$
 4+|Z|-b+2k+g+1\le m+k.
$$
Summing the two inner bounds only overcounts the core.

With just $U_i$ represented let $j=1-i$, and let $A$ index the selected points in $Y_j$. Reserve $k$ places for $Y_i\cup W$. In the $m$ labels of $U_i$ charge each selected class point and each target to its own label. For each $v\in A$ both labels of edge $v$ are absent from the class and at most one of their targets occurs. Charge $v$ to one remaining label of that pair. These charges are disjoint. Every selected standard free vertex can use its own absent free label. This also proves the unedited gain $g$. The old cap is attained by $U_i$ with $D_i$.

All counts test **every** independent set, including any subset of the new vertices that is independent and the empty subset. Equivalently, for edited old graph $K$, new graph $L$ and each independent $I$ of $L$, they prove
$$
 |I|+\alpha\left(K-\bigcup_{a\in I}R_a\right)\le C.
$$
No extension of a near or lower set to a top is assumed.

## 2. Two repairs that bypass predecessor tests

**An independent extension for $g\ge1$.** Take any free label $t$ and the two labels $p,q$ of any one auxiliary edge $s$. Erase $u_{0,p}u_{1,t}$ and $u_{0,t}u_{1,q}$. Enlarge the row of $x_t$ to the first row below and add the second. Keep all other free rows unchanged.
$$
 R=\{u_{0,t},u_{1,t},u_{0,p},z_q\},\qquad
 S=\{u_{0,t},u_{1,t},u_{1,q},z_p\}.
$$
The only unequal cross pair within each row has been erased. Neither target sees a class point of its own row. The targets are adjacent to each other, which is harmless across these two independent new vertices.

With one class present, a single selected vertex of this pair costs $t$. When both occur, $t$ is absent and neither target occurs. In $U_0$ label $p$ is absent, and in $U_1$ label $q$ is absent. On the represented side this gives a spare label if $s\notin A$. If $s\in A$, both labels are absent and only one is used by the charge for $s$. This proves the simultaneous bound by §1.

**Unchanged rows for $g\ge2$.** Take two free labels $a,b'$ and erase the two unequal cross pairs between them. Give the extra vertex the four exposed class points. Join $x_a$ to $x_{b'}$ and use no other new edge. Their old rows are disjoint, and the four-point row is independent after erasure. With one class present, selecting the extra vertex removes both free labels, at most one of which can be used by the original two vertices. Apply §1 again.

## 3. Exact criterion when the original rows and independence are fixed

In each layer separately draw $v\to w$ for $w\in T_i(v)$. Let $P_i(s)$ consist of all vertices with a path to $s$, including $s$. Define
$$
 G_i=\{s:P_i(s)\not\subseteq T_i(s)\},\qquad
 E_i=G_i\ \cup\ \{s: Z_*\ne\varnothing,\ P_i(s)\cap D_i\ne\varnothing\}.
$$

**Theorem.** Assume blockage. Keep all $g$ original rows exactly and all $g+1$ new vertices independent. Allow any contacts in the additional row and **any** zero, one or two erasures between classes. Success is equivalent to $E_0\cap E_1\ne\varnothing$. If the extra row must avoid $Z_*$, replace $E_i$ by $G_i$. For a prescribed reciprocal pair at auxiliary index $s$, require membership of that very $s$ in both sets. For sufficiency or for testing a specified row containing all four endpoints, blockage is unnecessary.

**The projections are forced.** Write $A_i(R)$ for the labels of $R\cap U_i$ for any new row. It must hit every old independent $C$-set. Missing $U_i$ is impossible by adjoining $U_i$ to a disjoint maximum of $J_i$ supplied by blockage. Every singleton projection $\{t\}$ must be free. Otherwise for $w\in A_{1-i}(R)$ the row misses the top
$$
 (U_i-\{u_{i,t}\})\cup\{z_t\}\cup B_{1-i,w}.
$$
The opposite contact excludes the private maximum from the row. It has no core point, so even a guard is compatible.

For the extra row, if the targets of its private labels on one projection are mutually independent, take $U_i$ less its free labels and those projected private labels. Include the corresponding targets, $B_{1-i,w}$ as above, all $g$ free vertices and the extra vertex. This independent set has size $C+1$. Hence each projection contains both labels of an auxiliary edge. Two erasures allow only the **same** pair $\{p_s,q_s\}$ on both projections, with both reciprocal cross pairs erased. Indeed the number required for projections of sizes $a,c$ with intersection size $h$ is $ac-h$.

**Exact test for a fixed row.** Let $R$ be independent with these four class contacts. For each layer $j$ at least one of the following must hold, and together these tests suffice.

1. $P_j(s)$ is not independent in $Y_j$.
2. $R$ meets $P_j(s)$ there.
3. $R$ contains some target of $Z_*$ and $P_j(s)$ meets $D_j$.

To prove sufficiency suppose the extra vertex occurs with just $U_i$, $j=1-i$. In §1 both labels of every edge in
$$
 B=\{s\}\cup\{v:T_j(v)\cap A\ne\varnothing\}
$$
are absent from the class. Since $A\subseteq B$, any index in $B-A$ supplies a spare label. Without a spare, $B=A$, hence $s\in A$ and $A$ is closed under **all predecessors**. Thus $P_j(s)\subseteq A$. This contradicts test 1 or 2. Under test 3 the label of a contacted nonauxiliary target is absent by its default contact with $A$ and cannot be charged to its target or an auxiliary index. That is again a spare.

Conversely suppose all three tests fail for layer $j$. Take $A=P_j(s)$ in $Y_j$, all free vertices and the extra vertex. For each $v\in A$ take one end target of edge $v$ outside $R$, possible by independence of $R$. In $U_i$ omit both labels of all those pairs and all free labels. Keep every remaining class point, with the following convention. If $A$ meets $D_j$, replace **all** nonauxiliary class points by their targets, which then all miss $R$ by failure of test 3. Predecessor closure ensures that every retained auxiliary prescription misses $A$. Complete by $T_i(s)$ in $Y_i$, disjoint from $R$ by the opposite class contacts. This particular maximum needs no core points, avoiding any conflict with the selected guards. No target meets either private layer, the layers miss each other, and the extra contacts of $R$ have all been avoided. Each omitted auxiliary pair pays exactly one private point and one target. Thus the size is $m+k+1$.

Finally $R$ cannot touch $T_j(s)$ because of its class contacts. If $P_j(s)\subseteq T_j(s)$, tests 1 and 2 are impossible. If containment fails, add **one** point of $P_j(s)-T_j(s)$ to $R$ in that layer. For layers using test 3 add a single common target of $Z_*$. These additions are independent of one another and of the four class contacts. This proves the theorem and the proposed six-contact sufficiency.

## 4. An upper bound for all new graphs after two cross erasures

Assume blockage and allow arbitrary rows and new edges. We prove gain at most $g+1$. Use the nonempty projections and free singletons of §3. Two rows sharing an old contact cannot be adjacent and therefore cannot miss a common independent $(C-1)$-set.

If two rows share a singleton $\{t\}$ on side $i$ and each has a free contact across, they miss the common near $(U_i-\{u_{i,t}\})\cup D_i$. More generally a shared opposite contact $w$ works in place of the free contacts by using $B_{1-i,w}$.

Suppose a singleton $t$ faces a projection without free labels. This requires two distinct private labels $p,q$ across, consuming both erasures from $t$. Every row has a singleton on the $t$ side since a larger projection there would force an opposite singleton at $p$ or $q$. Rows with no free opposite label then have exactly the same two opposite contacts and number at most one. All others number at most $g$ by the near argument. Henceforth each singleton is unique on its side.

Orient erased pairs from class 0 to class 1. Unless the arcs are reciprocal, each row has a singleton by the count $ac-h$. Charge it to its class 0 singleton if present, else to its class 1 singleton. A duplicate charge $t$ needs a row with class 0 singleton $t$ and another with class 1 singleton $t$. The former cannot have class 1 singleton $t$ by uniqueness, and the latter has a nonsingleton class 0 projection. Thus there is an outgoing and an incoming arc at $t$. At most one label has both without reciprocity. Charges have multiplicity at most two, proving the bound.

For reciprocal arcs at $p,q$, all rows outside these labels are free diagonals of distinct labels. The remaining rows have both projections inside $\{p,q\}$.

* With both private, every such row uses all four points. All miss the near $U_0$ less $p,q$ together with $z_p$ and $B_{1,p}$. At most one occurs.
* With $p$ private and $q$ free, all use $q$ on both sides. Those using $p$ anywhere miss the same near with $D_0$ replacing $B_{1,p}$, so at most one occurs. There is at most one further diagonal at $q$.
* With both free, no three of these vertices can be independent, since their rows miss $U_0$ less $p,q$ together with $D_0$, of size $C-2$. If there are at least three, an edge is necessary. Its ends have disjoint projections on each side, using up both singletons there. Every other row then uses all four points, intersects both ends and all other such rows. Two such rows with one end would give an independent triple. There are at most three in total.

This completes the upper bound. It concerns a fixed terminal side and only the specified old edit domain. In particular, the upper bound permits the row enlargement of §2.

## 5. Consequences and first open implication

* **For synthesis**, take §2 as the primary repair at $d=3,g=2$. It works for any pair of private layers obeying §1, even with arbitrarily high inner edit prices. Both the independent enlargement and the unchanged-row repair are common to all terminal sides with the same outer data. No clause is used. The projection upper bound and the fixed-row converse use blockage.
* **For the fixed protocol**, use $G_i$ if nonauxiliary contacts are forbidden and $E_i$ otherwise. [Covers §§1–2](Covers.md) gives strict majorities for both published maps under arbitrary bijections. Walk permits arbitrary covering maps. In 32, arbitrary outer maps preserve a strict majority for $E_i$ with the published default and inner graph, but can destroy it for $G_i$. Varying the default or the inner covers can destroy even the $E_i$ conclusion. Divisibility alone decides neither common-index test.
* **For higher lower bounds**, defeating predecessors or iterating the two layers leaves the two free-label constructions available. A counterexample with the pair premise must avoid even one usable free label in this structure, or change the outer hypotheses supporting the count. [Shared §§1–4](Shared.md) uses actual clauses for the zero-label core argument and guard repair. Its guard placement and lack of a pair are essential qualifications.

The first open implication for the pair question is from an **arbitrary** successful pair on one terminal side of a genuine three-deletion route with the stated full ten-clause hypotheses to some successful triple within two old changes on either side of that signing. No conversion from such a pair to the free labels here is proved. No conclusion about the unrestricted Ramsey-relative bridge follows.

## 6. Evidence and source record

**Paper results.** All structural statements and price lower bounds here are proved on paper. In the live examples the root sets are independent, the ambient marking is frozen and the stopping rule is checked in [Shared §1](Shared.md) and [Zero §3](Zero.md). The ten-clause constructions use the exact two cycles of 31, up to inversion at each root. Other claims on terminal graphs require only their listed hypotheses.

**Finite controls.** [check.py](check.py) constructs six explicit positive final graphs. Each private layer is $K_{2,2}\sqcup K_{3,3}$, with $b=10,k=5$, ten auxiliary edges and two further targets, no core. The inputs, prescriptions, old changes and rows are literal in the script. The first case has different outside predecessors. The second uses a nonauxiliary target where the closures are contained in the assigned blocks. The next three exercise §2, and the last exercises Zero §2. These are terminal checks only. They do not model liveness or search for a minimum.

The script checks triangles and computes every residual rank by branching on an old point, then checks both child identities in the resulting table independently of the pivot choice. [Check.txt](Check.txt) gives the full output. Low bits select free vertices in order, the highest bit selects the extra vertex, and only independent masks occur. In each of the two independent three-row tests of §3 and the independent three-row test of §2 the residual ranks are $29,28,27,26$ by selected size. All six controls completed. Reproduce from this directory with Bash, Python 3.12.16 (standard library), GNU timeout, a 60 second wall limit and 512 MiB virtual memory.

```bash
set -euo pipefail
unset PYTHONOPTIMIZE
(ulimit -v 524288 && timeout 60s python3 -B check.py) | diff -u Check.txt -
```

**Kernel status.** No new Lean results or kernel verification. The route definition was read from [Trace19](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean). No imported proof, certificate or numerical endpoint changed.

**Provenance.** The refreshed `research/rr-36-synthesis` HEAD was `382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b`, identical to the reference. No intervening changes. The assigned branch `research/rr-43-layers` was absent. Git transport failed certificate validation. The GitHub connector supplied the base for an isolated partial checkout, with the original commit, relevant trees and blobs checked by Git object ID. Earlier reports were read separately at the [ledger](../36-synthesis/Sources.json) pins, [31](https://github.com/Drefetr/open-math-agents/tree/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange) and [32](https://github.com/Drefetr/open-math-agents/tree/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088/RamseyRelative/Parallel/32-triple). All additions are under `RamseyRelative/Parallel/43-layers/`.
