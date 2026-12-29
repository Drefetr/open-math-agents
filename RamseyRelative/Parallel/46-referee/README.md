# 46 · Referee report on the two-edit lower bound

**Follow-up.** [The two-insertion question is false](Insertions.md). A new three-deletion host with the same full 31 pattern admits an unedited pair on both signs of every terminal signing. No number of insertions alone buys a third vertex. One erasure needs exactly two insertions, and two bare erasures suffice on their own. [Finite controls](InsertionChecks.md) check the outer argument. The original Walk family in §6 below still admits its two-insertion repair.

**Verdict.** The lower bound and the two bare erasures in [Walk](../36-synthesis/Walk.md) stand. No Round 3 conclusion in scope needs withdrawal. The word *adaptive*, the agreement hypothesis for the divisibility shortcut, and the distinction between 31's two different constructions all matter.

**Additional result.** In Walk with $d\ge2$, the price of the next vertex above $g$ is exactly two **even with insertions only**. The two insertions, a mixed pair, or the two erasures can be chosen uniformly over both signs of every terminal signing. Thus for $d=3,g=2$ all three edit types attain the lower bound while keeping the exhibited pair. This separates Walk from the additions-only obstruction in 31, Two. Sections 6–8 also give an exact test for the specified predecessor repair and an unrestricted comparison with more than $2C$ vertices to spare. [Small](Small.md) strengthens 32's small-order conclusion to **both** signs.

## 1. Statement and audit scope

For integers $d\ge1,g\ge0$, for every sufficiently large integer $C$ the following holds for the shared-core construction below.

* The finite host is K₄-free, has safe number exactly $C$, and has no good edge signing. Every execution of the two trials in [Trace19](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean) from the whole host deletes just the $d$ independent roots $D$, in some order, then stops. For every good signing on $F=V-D$ the **full** link on the terminal marked neighbours of each deleted root is two pentagons sharing one vertex, with words $01010,10101$ up to inversion. Each formula is inconsistent with every one of its ten clauses removable. The joint minimum number of clauses to drop is $d$.
* On each of the two sides of each such signing, the largest gain with **at most one** old toggle is $g$. Two common bare erasures allow at least $g+d$. If $d\ge2$, for $1\le h'\le d$, $2h'$ common insertions allow at least $g+h'$. One common erasure and $h'$ common insertions also suffice. These constructions preserve the specified $g$ free rows including their internal graph.
* In particular the exact cost of paying the debt when $g<d$ is two, allowing all types of edits. The extra claims about **two** pure insertions or a mixed pair to pay the debt apply here when $d=g+1\ge2$. No maximum gain at two changes is asserted.

A bare edge belongs to no host triangle. Safe sets avoid bare edges and triangles. Keep the marking fixed after deletions. A good signing splits every surviving triangle. A side contains all surviving bare edges and the marked edges of one sign, so is triangle-free with independent sets safe in the host. A gain adds vertices at independence cap $C$, with all their incidences free. Edits toggle unordered pairs inside $F$ relative to **one** side. Write $K$ for the final old graph. Require $K$ triangle-free and $\alpha(K)\le C$. For a triangle-free new graph $J$ the rows must be independent in $K$, disjoint across edges of $J$, and satisfy
$$
 |I|+\alpha(K-\bigcup_{v\in I}R_v)\le C
 \quad\text{for every independent }I\subseteq V(J).
$$
Indeed fix the new part and maximize the old part. This includes all three ranks for a triple, even sets lying in no maximum. It places no condition on intermediate graphs.

| Claim | Scope | Dependency | Verification and limit |
|---|---|---|---|
| Senders, cone, selection | All allowed ties and terminal signings at the designated deletion set | [Inputs §§1–2](Inputs.md), 19 §4, Forced §1, Trace19 | Paper proof including a finite line argument. No explicit large sender computed. |
| 31 original | One root, exact cost one | 31 §§2–6, §2 below | Paper proof, selector and link controls. Its switch erasure is available. |
| 31 Two | One root, exact cost two, no additions-only repair | [Inputs §3](Inputs.md), SwitchProof.json | Paper plus a separately checked 13-vertex lemma. Different switches. |
| 32 original and TwoEdits | All signings, unique deletion set of size at most $d$, prices one and two for $g<d$ | [Inputs §4](Inputs.md), §§3–4 below | Paper and finite controls without senders. No individual removability assertion. |
| Walk | Shared cores, all actual adaptive routes, unrestricted new rows | §§2–5, Inputs | Paper. Other minimum deletion sets exist. |
| Insertion and mixed repairs | Walk, $d\ge2$ | §6 | Paper with finite loss checks. No conclusion for 31 Two. |
| Predecessors | Fixed four-endpoint row with the free rows | §7 | Exact paper criterion for a given side, small independent controls. Other rows need separate analysis. |
| Small | $C\ge4,N\le2C-1$, three deletions | [Small](Small.md) | Paper and complete $C=4,N=7$ control. |
| Unrestricted slack | These large families at their actual caps | §8, [Live §1](../../Traces/Live.md) | Constructive paper proof. No uniform bridge follows. |

## 2. Reconstructing a layer

Use [Inputs](Inputs.md) for the precise finite sender construction and the two-cycle forcing proof. Take $d$ disjoint congruent marked cores of order $q$ with $\ell$ triangles, one root $a$ each. Their union is $Q$, and $L=Q-D$. Use two private layers $Y_0,Y_1$ on this **same** $Q$ with no edges between private layers. We spell out the single-copy argument of [31](https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/README.md) to specify exactly what survives an edit.

Add a marker $p_v$ joined to each respective core vertex $v$, and for each core triangle a leaf joined to its three markers. On a full binary tree with these leaves put an adjacent pair at each internal node, its members adjacent to all leaves in their respective child subtrees. The resulting auxiliary graph $T$ has $n_0=q+3\ell-2$ vertices. These edges are bare by the single core contacts, independent leaves and disjoint child lists. If $j>0$ leaves are used, exactly $j-1$ branching nodes see chosen leaves on both sides and lose their pair. At least one core–marker pair contributes nothing because of the first chosen triangle. With or without leaves the safe bound on the core and selector is $q+\ell-1$. For any triangle $W$, its leaf, a compatible point per internal pair and all markers outside $W$ give $L_W$ of size $q+\ell-3$. The only edges in $L_W\cup W$ are those of $W$.

Order $T$ with $p_a$ last. Set $\lambda\ge n_0+2q+2$ integral and $c=\lambda n_0+q+\ell-1$. At $t$ form a group $G_t=\{t\}\cup E_t$ with $\lambda$ new extras. For each proper $P\subset T$ put
$$
 z_P=c-\lambda|P|-\alpha(T[P])\ge\lambda+q+\ell-n_0\ge3q+\ell+2
$$
independent vertices in $Z_P$. Assign one per core point, all surplus to $a$. Join each to its assigned $v$ and to the group of the first omitted $t_P$, omitting only $p_v$ if $t_P=p_v$. Put a complete bipartite switch at every coordinate with equal shores labelled 0 and 1. The group sees shore 0 there. Each member of $Z_P$ sees the shore opposite the bit of $P$ at every coordinate. No other edges are added. The group and a pattern vertex contacting it see opposite shores there. The omitted marker prevents a triangle with $v$. All lists of switch contacts are independent, and no newly added edge lies in a triangle. Duplicating the auxiliary construction over $Q$ creates no mixed triangle. Hence all marked edges are in $Q$.

In one layer let $K_0$ be the sum of shore sizes, one per switch, $s$ the total nonswitch order including $Q$, and $k=K_0+dc$. Choose every shore size greater than $s+d+2$ before building the outer classes. For a safe set, an empty switch already gives strictly less than $k$. Otherwise each switch chooses one occupied shore. In each copy the choices define a pattern $P$. Only groups in $P$ can contribute. In the full pattern the selector and extras give at most $c$. In a proper pattern the groups give at most $\lambda|P|+\alpha(T[P])$, and only $Z_P$ can contribute among pattern sets. Match each core vertex to a distinct member assigned to it to bound the core and $Z_P$ together by $z_P$. This proves the inner bound $k$, also valid for partially filled shores.

**Private covers.** A host-independent $k$-set in $Y_i$ can use all full-pattern shores, all extras, all markers and one point per internal pair. Use this as $T_i^*$. In any copy with a proper pattern take full chosen shores, its allowed extras, a maximum of $T[P]$ and all $Z_P$. This covers every pattern vertex, shore 0 by the empty pattern, and every selector point by its singleton pattern. Use the full pattern on other copies. Thus for each $y\in Y_i$ fix a private host-independent $k$-set $T_i(y)$ containing it.

**Disjoint response.** For any independent $A$ on the side in $Y_i\cup L$, obtain a disjoint independent $k$-set by summing the following responses. At a touched switch choose the opposite shore, otherwise choose 1 exactly when $A$ misses the group. Then $A$ misses all chosen shores and all groups in $P$.

* In the full pattern $A$ misses both ends of some opposite link edge $xy$. Otherwise assigning the side colour to its link contacts and the other colour elsewhere would solve the formula. Take the chosen shores, all extras and $L_{axy}\cup\{x,y\}$. The only host edge in the response is $xy$ in this copy.
* In a proper pattern use the private construction. Only $Z_P$ can meet $A$. If a switch was touched it excludes every such vertex. Otherwise $A$ meets $G_{t_P}$. Intersection requires $t_P=p_v$ and only that marker in the group hit by $A$. For $v\ne a$ replace the unique conflicting vertex by $v$. It excludes $v$ from $A$, its marker is absent and no other assigned vertex there sees $v$. For $v=a$, only $p_a$ is omitted from $P$. Return to the full response, which needs neither $p_a$ nor any occupied switch and whose extras are all missed.

The same proof works for **any change solely within $L$ preserving the induced signed links** as long as the resulting old graph is legal. Only the two endpoints in a full response ever require a within-copy core nonedge. For multiple copies the proof also needs **no new cross-copy edge between response points**. In Walk such insertions within $L$ are barred by the guards below. This statement concerns the disjoint responses. Private covers remain independent under erasures and edits within $L$. They need not survive arbitrary private insertions absent the outer protection.

**Critical link.** Each link edge $xy$ has a centre off the root with both legs of the opposite sign. Otherwise flip $xy$ off the root and use an assignment satisfying every other clause. It violates just this clause in the original formula, so the flipped clause also works, a contradiction. Inserting an opposite link edge creates a triangle. Erasing a present one leaves the full shores, extras and $L_{xyz}\cup\{x,y,z\}$ independent, one above the inner bound using defaults on other copies. These arguments use every actual triangle in the selector.

## 3. Outer classes, cap and actual route

Let $b=|Y_i|$ with equal parameters and enumerate each $Y_i$ separately. Start $Z$ with $b$ disjoint auxiliary edges. For **every host nonedge** within $L$, including between copies, add a guard target seeing its endpoints. Other targets see just one root or no inner vertex. Each target has its own private label. Include $g$ free labels, giving $m=|Z|+g$. Make independent classes $U_i=\{u_{i,t}\}$ of size $m$, joined across exactly at unequal labels. A private class point sees its target $z_t$. Every $u_{i,t}$ also sees $B_{i,t}\subseteq Y_{1-i}$ equal to $T_{1-i}(y_{1-i,j})$ at **both** labels of auxiliary edge $j$, and $T_{1-i}^*$ otherwise.

The guard endpoints are independent in the host. No target sees a private layer point. Adjacent class points have disjoint prescriptions and distinct labels. A target's two class neighbours are nonadjacent. The auxiliary ends have separate labels. These facts and host independence of the prescriptions exclude all triangles involving the outer vertices. In particular a guard bars its old pair by a bare two-edge path on both signs.

Let $h$ be the order with the auxiliary edges, guards, free labels and their classes in place. Add $10h$ targets per root seeing just that root before class contacts, then any number of neutral targets, updating $m$ and the classes. The final order and cap are
$$
 n=|Q|+2b+3m-g,\qquad N=n-d,\qquad C=m+k.
$$
Neutral targets of arbitrary count give every sufficiently large exact cap. In a safe set meeting just class $U_i$ among the two classes,
$$
 |U_i\text{ selected}|+|Z\text{ selected}|+|Y_{1-i}\text{ selected}|+f_i\le m,       \tag{1}
$$
where $f_i$ counts unselected free labels of $U_i$. Each target charges its own absent label. Each selected $y_{1-i,j}$ excludes both labels of edge $j$, at most one charged to a target. These payments are distinct. The part in $Y_i\cup Q$ contributes at most $k$. With both classes or neither, the bound even allowing $g$ new vertices is
$$
 2+(|Z|-b)+2k+g\le C\qquad (b\ge k+2).
$$
Indeed at most two class vertices occur and each auxiliary edge loses one endpoint. The sum of the two layer bounds **overcounts** each selected core vertex once, in the safe direction. The host-independent $U_i\cup T_i^*$ gives equality. Both counts also work for independent sets when the outer edges used in them remain and the requisite layer ranks have been proved afresh.

**Route.** Every witness is supported inside one marked core. A surviving root has an intact noncolourable core and is live. All nine of its marked neighbours are live by [Inputs §2](Inputs.md). No auxiliary point is live. For each nonroot live point the new class points miss it and the new targets miss it, so both marked degree into the live set $M$ and bare degree into the current set $B$ are at most $h$. Every surviving root has $M=9,B\ge10h$. Congruent roots tie, with
$$
 B=10h+2\left(1+\sum_{P\subsetneq T}(z_P-q+1)\right).
$$
Here the 1 is the marker per layer. As in the original Lean definitions, shortfall is $2(C-8-B)-(M-8)$ and adaptive score is $2(C-8-B)-3(M-8)$. Thus both maximizations $2M+4B$ and $3M+2B$ strictly prefer roots. With at least two roots the maximum-payment trial fails for **every** tie because another core survives. It consumes no deletion. The adaptive choice is made in the same set and can be a different tied root. This deletion still leaves a noncolourable core. At the last root the first trial succeeds. The route has $d-1$ nonterminal steps and payment $d(18+4B)$. With admissible witness floors the support and energy conditions follow from the live witness as in Trace19's trace_floor. The actual trial order comes from route_suffix in the proof of adaptive_walk_route. The bare statement of Route alone would not encode the failed trial.

The independent cone links use separate variables here, so the ten-clause result per copy gives joint deletion number $d$. At least $10^d$ distinct minimum colourabilizing sets are possible, choosing a root or any of its nine link vertices in each copy. All are reachable by arbitrary live choices. In contrast 32 uses $d+1$ otherwise disjoint seeds per root. The distinction is structural. Even with **overlapping** links elsewhere, for independent deleted roots one may replace one deleted root by an endpoint of one of its removable clauses. Restrict the terminal signing after removing the endpoint and use the satisfying spoke assignment at the one restored root. Every remaining triangle there was tested by the full link. This gives another size-$d$ deletion set, with no promise that it is adaptively selected.

## 4. Projection under all zero- or one-pair choices

Fix one signing, sign and legal $K$. A top or near below is independent in **this** $K$ of size $C$ or $C-1$. Every row must hit every top. Intersecting rows cannot be joined, so must together hit every near. Either fact can rule out a proposed larger extension regardless of the remaining new graph.

**Step 1. Both classes are forced.**

* Within $L$ a host nonedge is guarded. An opposite link insertion or a present link erasure fails by §2, completing the latter witness with all of $U_i$. Inserting an opposite nonlink host edge cannot hurt a response in either layer. Within a copy its only possible pair of core vertices is an opposite link edge, and host edges between copies do not exist. A nonlink erasure still permits the disjoint response by §2, even for rows newly independent after erasure. Thus missing $U_i$ misses the response to the restricted row completed by $U_i$, a top.
* For every other edit at least one induced $U_i\cup Y_i\cup L$ is unchanged, since the overlap is just $L$. Its disjoint response forces $u_{i,t}$ in the row for some $t$. If no incidence to $B_{i,t}$ was erased the row misses $B_{i,t}$, so the top $U_{1-i}\cup B_{i,t}$ forces the other class. To check this top under a **single insertion**, a pair within the class has a common opposite-class neighbour ($m\ge3$). A pair within $B_{i,t}$ has common neighbour $u_{i,t}$. For any $u_{j,s}$ and $y\in Y_j$, the latter has two opposite-class contacts at distinct labels, one unequal to $s$. This rules out inserting an edge between the two parts of the top. No deletion destroys independence. Finally if an incidence from $u_{i,t}$ to $B_{i,t}$ was erased, both induced tests were unchanged internally. Apply them separately.

This also handles an edit from a core point into one private layer, or into just one class. It does not assert that a top using arbitrary private points in a damaged layer remains independent.

**Step 2. No cross erasure.** Write $A_i=\{t:u_{i,t}\in R\}$. All unequal cross pairs remain adjacent, hence $A_0=A_1=\{t\}$. Inserting a diagonal can only remove a possibility. The two nears
$$
 P_i(t)=(U_i-\{u_{i,t}\})\cup B_{1-i,t}
$$
are disjoint, and stay independent by Step 1's insertion checks. Every row labelled $t$ misses both unless an incidence into one prescription was erased. Then the other direction is still missed by **all** such rows. For a private label $z_t$ is excluded from the row by at least one of its two class contacts. Originally it joins either near independently. If one contact was erased the other still excludes it. If a prescription edge was erased the untouched direction works. An insertion at $z_t$ spoils at most one completion since the nears are disjoint, and in that case both nears are missed. All other edits leave a missed completion as well. This would be a missed top. Only free labels remain, and a repetition gives intersecting rows missing the same near.

**Step 3. Erase $u_{0,p}u_{1,q}$, $p\ne q$.** Each pair in $A_0\times A_1$ has equal labels or is $(p,q)$. Besides diagonals the possibilities are
$$
 (\{p,q\},\{q\}),\qquad(\{p\},\{p,q\}),\qquad(\{p\},\{q\}).
$$
Indeed once $(p,q)$ occurs the only additional candidates are $q$ on side 0 and $p$ on side 1, and they cannot both occur. If $A_i=\{t\}$ and $t$ is private, choose **any** $s\in A_{1-i}$. The row misses
$$
 (U_i-\{u_{i,t}\})\cup B_{1-i,s}\cup\{z_t\}.
$$
This is a top even when $s\ne t$, since no outer target sees a private layer. Thus every singleton is free. Opposite each singleton there is a free contact, either the opposite singleton or that singleton's own label in the two-element projection. Consequently every row with that same singleton on that same side misses the common near $(U_i-\{u_{i,t}\})\cup T_i^*$. Charge a diagonal to its label and the three listed types respectively to $q,p,p$. Equal charges give a common singleton on side 1 for $q$, side 0 for $p$, and either side otherwise. The rows intersect there and cannot coexist. This proves the injection into the $g$ free labels.

No assumed row ordering, spoke prescription, fixed successful pair or restriction on internal new edges entered the argument. It is a bound on the entire gain. For equality without editing take $g$ mutually nonadjacent vertices with rows $\{u_{0,t},u_{1,t}\}$ at the free labels. The rows are independent. Each selected vertex consumes a different unit of $f_i$ in (1), and the other count already allows all $g$.

## 5. Two bare erasures

In each layer select $d$ different switches. Erase a single edge $uv$ of the first and put $u,v$ in all $d$ additional rows. For $2\le j\le d$ choose a point $w_j$ of switch $j$. Give row $j$ the entire opposite shore of that switch and every other additional row just $w_j$ there. Unite the two layer prescriptions for each row. There are no edges among any of the $g+d$ new vertices. The unordered old pairs erased were bare. Each row is independent after erasure.

Fix **any** selection of the new vertices and let $r$ be the number of additional rows used. In each layer an empty switch, or use of both shores at the damaged switch, gives at most $K_0-\min k_t+2+s< k-d$ old points there including $L$, where $k_t$ are the shore sizes. Indeed the only way to occupy both shores uses exactly the two endpoints, and no switch can supply more than its original shore size. This handles even $r=0$. Otherwise all switches use just one occupied shore each, and the selector and matching counts still bound the nonswitch part because all edges used there are intact. For $r>0$ the first switch loses a point either way. For $r\ge2$, each selected $j\ge2$ prohibits an entire shore and some other selected row prohibits $w_j$. Each such switch loses at least one further point. Thus the layer bound is $k-r$ for every subset.

With one class use (1), charging the selected free rows there, then $k-r$ for the other part. With both classes or neither use
$$
 2+|Z|-b+2(k-r)+g+r\le C.
$$
Again a shared core point can be counted twice. This proves the full rank test, including selections with no new vertices. No safety of independent sets after rewiring was presumed.

## 6. Two insertions also attain the next vertex when $d\ge2$

This is a new repair on **the original Walk graph**, without changing its covers or enumeration. Cycle the $d$ copies, with successor $\pi$ and no fixed points. Pick a subset $S$ of $h'$ source copies. In each layer, for each $j\in S$ add a single edge
$$
                      0_j f_{\pi(j)}
$$
from the shared pentagon centre (link vertex 0) of copy $j$ to one group extra in the successor copy of that layer. These are old nonedges. The core endpoint has no class contacts, the extra has no target contacts, and their inner neighbours belong to different copies. Thus there is no old common neighbour. The additions form a matching per layer, and the two fresh neighbours of the same centre in different layers are nonadjacent. There is no new triangle.

Give **each** of $h'$ extra vertices the same row. In both layers include all inner bare neighbours of all the roots, namely their markers and all pattern vertices assigned to them. Include also the link points $\{2,4,6,8\}$ of every copy. These four are independent even in the host and meet every link edge except $01,05$. The bare contacts have no edges to the selected link points or to one another, by the omitted marker rule and the disjoint copies. The row includes neither endpoint of any inserted edge. Omit the outer root targets. Retain the free rows and use no new internal edges.

For $r=0$ selected additional vertices the old layer bounds persist by monotonicity. For any $r\ge1$ the common row is forbidden. We prove the stronger bound $k-h'$ in each layer. Empty switches suffice as before. With a single occupied shore in each switch, count losses from the nonswitch allowance $c$ per copy.

1. A proper pattern loses at least two units. The root is gone and all $z_P-q+1$ pattern points assigned to it are unavailable. The nonroot core points can still be matched to their own assigned vertices. Thus the core and $Z_P$ together give at most $q-1$ in place of $z_P$.
2. In a full pattern every absent extra costs a unit. If the old set contains **no link edge** in this copy, there is one more unit of loss. In the original inner host fill the absent extras and adjoin the root. There is no pattern point present, the root misses all selected bare contacts, and no root triangle is created. The old part was safe by independence on the original side. The selector bound gives the extra unit independently of the missing extras.
3. A full pattern containing a link edge must contain $0_j$, since $2,4,6,8$ are forbidden. If $j\in S$ the insertion therefore costs an absent extra at its successor when that successor is full. If the successor is proper, use its second lost unit.

Charge each source once, locally in cases 1 and 2 and at its successor in case 3. Successors are distinct. A local loss and an incoming charge are compatible by the two separate units proved in cases 1 and 2. This proves the bound even with overlapping demands from consecutive sources. Now apply the two counts of §5 with $k-h'\le k-r$. In particular $h'=1$ gives gain $g+1$ for just two old insertions.

**Mixed edits.** Use the insertion construction only in layer 0. In layer 1 omit all bare-root contacts and use §5 with $h'$ rows. The combined rows are independent because the switch points have no core or opposite-layer contacts. Include the four indicated core points only once. The only erasure is private to layer 1 and cannot invalidate the original-side safety needed in layer 0. Both layer bounds are at most $k-r$, so the same counts work. This gives one erasure and $h'$ insertions, in particular a mixed pair for $h'=1$.

The cross-copy nonedge between $L$ and a private extra is essential to this proof. Guards on nonedges **inside** $L$ do not protect it. The argument does not apply to a single core and does not contradict 31's separate, guarded switch example.

## 7. Exact scope of the predecessor test

Use either Walk or the outermost construction of [32, TwoEdits](https://github.com/Drefetr/open-math-agents/blob/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088/RamseyRelative/Parallel/32-triple/TwoEdits.md). For 32 use its $X_i$ as the private $Y_i$ and take $L$ empty. Fix a signing and side. On indices of layer $i$ draw $v\to w$ if $y_{i,w}\in T_i(y_{i,v})$. Let $P_i(s)$ consist of all indices reaching $s$, including itself. Use the actual private graph on this side to test independence of indices.

**Criterion.** Suppose $b\ge k+1$ and $\max(k,b-k)\ge3$. For the two labels $p,q$ of auxiliary edge $s$, erase the two unequal cross edges of their rectangle and take its four corners as a new row, retaining the $g$ free rows with no new internal edges. This specific extension works **if and only if** $P_i(s)$ is nonindependent for **each** $i$. No identification of layers is required for this criterion. In particular size $>k$ in both suffices simultaneously for all signings. This tests one common $s$ in both directions.

The four corners are independent after erasure. With neither class present the bound is $|Z|-b+2k+g+1\le C$. With both present, either a diagonal label outside the rectangle supplies both class points, or all class points use $p,q$. In the first case allow the extra row. In the second case the extra vertex is excluded and four class points exclude both auxiliary targets at $s$, saving one more than usual. Thus class points plus targets plus the extra vertex total at most $|Z|-b+3$. One layer including $L$ gives at most $k$, and the remaining private part gives at most $\min(k,b-k)$ because a class contact forbids a prescription of size $k$. Adding $g$ gives the desired bound since $3+\min(k,b-k)\le b$.

With only $U_{1-i}$ represented and the extra vertex selected, let $A$ index the selected points of $Y_i$. Both labels of $s$ are absent. So are both labels of every $v$ pointing into $A$. For any such index outside $A$ at least one missing label is still spare after (1), since at most one of its two targets occurs. Otherwise $s\in A$ and $A$ contains all predecessors of its members. This forces $P_i(s)\subseteq A$, impossible under the criterion. If the extra vertex is omitted (1) suffices.

Conversely let $A=P_i(s)$ be independent. Take the default in $Y_{1-i}$ and the points indexed by $A$ in $Y_i$, with no shared core point. In $U_{1-i}$ retain **only** both auxiliary labels at each index outside $A$. They miss $A$ by predecessor closure. Take one auxiliary target per index in $A$, every nonauxiliary target, all $g$ new free vertices and the extra vertex. All corners are absent since $s\in A$. The nonauxiliary targets miss both private sets and one another. Dropping the nonauxiliary class points matters because $A$ may meet $T_i^*$. The selected set is independent of size
$$
 k+|A|+2(b-|A|)+|A|+(|Z|-2b)+g+1=C+1.
$$
This witnesses failure of the specified extension. It need not be an old top missed by the four corners alone.

**Divisibility.** With matched enumerations and covers the digraphs agree. Each vertex has $k$ distinct outgoing neighbours including itself. If every predecessor set has size at most $k$, each sink strongly connected component has size at least $k$ by closure and at most $k$ by reachability. No outside vertex reaches it. Every vertex reaches some sink, so the graph partitions into isolated complete $k$-sets with loops. Each is a private cover and hence independent. Thus in the matched case existence of a successful index is equivalent to absence of this partition. In particular $k\nmid b$ suffices. Unmatched digraphs cannot simply use two different successful indices in this argument.

**Arithmetic.** For Walk the private nonswitch order per copy is $(\lambda+1)n_0+\sum z_P$. Already $z_\varnothing=c$ and $(\lambda+1)n_0-c=2\ell-1>0$. Adding $2K_0$ gives $b>2k$. Conversely the entire nonswitch order is smaller than $K_0$ by the shore choice, so $b<3k$. For 32 with inner free count zero let $m_0$ be the final inner label count. Then $k=45d+m_0$, $b=210d+3m_0=3k+75d$, and $m_0\ge210d$ gives $k>75d$. Both satisfy the original $b\ge k+5$ and the divisibility shortcut when matched.

## 8. Unrestricted comparison at the actual cap

The matching merge from [Live §1](../../Traces/Live.md) needs no table of Ramsey numbers. For disjoint triangle-free blocks of exact ranks $a\le b'$ match a maximum in the first into a maximum in the second. For each matched pair add an independent new point seeing both original open neighbourhoods. Its row is independent since the anchors were independent within their blocks. Matching edges form no triangle. In any independent selection replace each selected new point by an unused endpoint of its pair, forgetting the matching edges. This proves the rank bound $a+b'$, attained by taking the second maximum and all new points.

Take 1024 equal blocks of $\lfloor C/1024\rfloor$ disjoint edges each. Ten balanced levels then padding with leftover disjoint edges give
$$
 M_3(C)\ge 2C+5120\lfloor C/1024\rfloor\ge7C-5115.
$$
For Walk $m\ge 2b$ and $|Q|<k$, so $n=3m-g+2b+|Q|<4C$. Both 32 families have the same formula with $d$ replacing $|Q|$ and the appropriate private order and inner cap. In original 31 the order is $2K_0+s$ at cap $K_0+c$, and in 31 Two it is $13K_0+s$ at cap $4K_0+c$ using the sum of blowup sizes for $K_0$. Both orders are below $4C$ since $s<K_0$. In each 31 construction $q\ge10,\ell\ge10$ already make $c$ or the switch sizes large enough for $C>5115$. In both 32 constructions and Walk the $10h$ enlargement alone suffices ($h\ge8b$, $b\ge105$). Hence **$M_3(C)-n>2C$** on all these examples. Induced trimming recovers the desired order. This comparison abandons the original side entirely.

## 9. Handoff

Carry forward the lower bound with all-signing quantifiers on the specified adaptive remainder. For $d=3,g=2$ record three ways to attain it here. A higher example using this architecture would have to handle the centre-to-extra insertions as well as switch and cross erasures. Section 7 diagnoses the exact four-corner row only.

**First open implication.** For a genuine adaptive three-deletion walk with independent roots and the specified ten minimally inconsistent full clauses per root, if one side of a fixed terminal signing gains two unchanged, must some side of that signing gain three with at most two old toggles? This remains open here, including for the narrower cycle pattern with possible overlaps. The [follow-up](Insertions.md) shows that any positive answer with two toggles must allow both to be erasures. Neither the unrestricted bridge nor a new numerical threshold is inferred.

[Reproduction and provenance](Replay.md) covers commits, checks, resource limits and the verification boundary.
