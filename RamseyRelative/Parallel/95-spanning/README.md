# 95 · Returning cover vertices in a spanning marked component

**The unrestricted comparison remains open.** The main result is the exchange theorem in §§3–5. It tests **every** marked edge on its actual remainders, including all the expensive thick edges of [78]. No upper bound on the cost of any edge is assumed.

* At true order equality, every deleted cover vertex needs an intrinsic lift. At equality in the one-rank site test the same is true for every cover vertex seeing at most one root, **even after deleting all shared contacts**. The second test allows slack in the first.
* On either side, any collection of eligible cover vertices requires a family of triangles in the surviving remainder. The family has a lower bound on the cost of a transversal. At equality one can assign distinct triangles to the vertices, even when the vertices are adjacent. In particular a triangle-free remainder at true equality forces the joint cover to be empty.
* At saturation, a full signing of the single-label graph forces two different lifts for a one-sided label. Every selected private edge of each lift must be the unique edge of its sign in some supporting triangle. The two orientations give disjoint pairs of exterior witnesses at that label. The version without a signing still forces an odd cycle or an odd path in a graph of **internally marked** contacts.
* Sections 6–7 give two further sufficient tests for comparison. The first keeps arbitrarily many shared contacts under a colouring condition. The second replaces three vertices whenever two sides of a singleton hit admit suitable rows. For arbitrary multiplicity a separate erasure forces an all-thick triangle in both directions at every tip of some genuine record, with no cost threshold.

These are paper results. [Verification](Checks.md) distinguishes the abstract Lean proofs from the finite controls.

## 1. The common domain

Let $G$ be a finite simple $K_4$-free graph. Mark the edges in triangles and call the other edges bare. A safe set contains neither a bare pair nor a triangle. Its largest size is $S(G)$. On a subset, ambient rank $\rho$ uses the original markings. Intrinsic safety uses the induced graph's own markings and implies ambient safety. A top attains the indicated rank.

Use $M(r)=R(3,r+1)-1$, $M(0)=0$, $\Delta_j(C)=M(C)-M(C-j)$, $\Delta=\Delta_1(C)$. Suppose $C$ is the least failing cap and $n=M(C)+1$, $S(G)\le C$, $|G|=n$. Restriction to this order is allowed by intrinsic safety. We have $C\ge12$ by [94 §1](../94-synthesis/Bridge.md). Put $q=C-2$. Smaller-cap induction transfers order only. We take minimum marked count among **all** failures of this order and cap, without a bare tie-break. We can assume the marked graph connected and spanning as in the question. The tests also work without this assumption.

Write $N(s)$ for the full neighbourhood, $B_s$ for its bare part, and $D_s$ for the edges inside $N(s)$ with a witness other than $s$. For any marked $xy$, write $Z=N(x)\cap N(y)$ and $B=B_x\cup B_y$. The tips $Z$ are independent by $K_4$ exclusion. Record $W\cap Z$ for **every** $(C+1)$-set $W$ with no original bare edge and with all triangles through $xy$. By the cap each such $W$ contains $x,y$ and a tip.

A hit $H\subseteq Z$ must meet this whole family. Indeed erasing $xy$ costs a mark and thus allows an intrinsic $(C+1)$-set by minimality. Such sets are exactly the records' witnesses avoiding all tips with a thin spoke, since a spoke in just the one triangle becomes bare. Erasing a thin spoke instead forces a witness whose only old triangle is that triangle, hence the singleton record at that tip. These are the two uses of minimality in [79]'s description of the hit.

Put

$$
 V_0=V(G)\setminus(\{x,y\}\cup B\cup H),\qquad
 J=(D_x\cup D_y)[V_0].
$$

Take **any** vertex cover $F\subseteq V_0$ of $J$, and write $R=V_0\setminus F$, $L=n-|R|$. We identify vertex sets with their induced graphs where clear. We do not need separately chosen covers, a minimum hit or a minimum union. The following observation is useful even when some deleted labels return.

**Record test.** For $A\subseteq F$, every intrinsic $(q+1)$-set of $G[R\cup A]$ selects both endpoints of some $J$-edge. Indeed, adjoin $x,y$. There is no bare conflict. A triangle through just one endpoint would require a selected opposite edge supported in $R\cup A$, hence a $J$-edge. Without such an edge the resulting $(C+1)$-set gives a record missing $H$. Each selected $J$-edge touches $A$.

In particular $S(R)\le q$ and

$$
 s_0=L-1-\Delta_2(C)=M(q)-|R|\ge0.
$$

Equality here is the actual order equality. It does not require equality in the estimate using $\tau(D_x)+\tau(D_y)$, or even that $F$ can be split into disjoint side covers. Conversely any improvement of the actual loss is charged against $s_0$. For instance with a minimum hit of size $h_*$, the separate cover estimate in [79] gives $L\le |B|+\tau(D_x)+\tau(D_y)+h_*$ for the union of the two residual minimum covers. The full hit meets a genuine witness, so together with the centre deletions it removes both ends of an edge of each full link, saving at least one on each restriction. That upper estimate need not be attained.

For context, $k(v)=d(v)-\alpha(G[N(v)\setminus B_v])$. The minimum-marked result of [78, Theorem B][78] supplies a thick edge (at least two tips) with $k(x)+k(y)\ge1+\Delta_2(C)$ in each nontrivial marked component. No step below infers a bound on $L$ from this inequality.

## 2. Return budgets

Use any intrinsically safe $P\subseteq R$ of size $t$. Write $X$ for the vertices of $R-P$ seeing at least two roots in $P$ or any superset in $R-P$. For $h=0$ use $P=X=\varnothing$. Define

$$
 g_0(0)=0,\qquad g_1(t)=t+2,\qquad
 g_2(t)=\begin{cases}2t+4&0\le t\le4,\\2t+3&t\ge5.\end{cases}
$$

The extension down to zero lets us delete roots. Put $\Delta_0(C)=0$ and define the slack

$$
 s_h=L+|X|-1-\Delta_{2-h}(C)-g_h(t).
 \tag{1}
$$

Thus $s_1=s_0+\Delta_1(C-1)-2-(t-|X|)$. At $L=9+u$ and $\Delta=4$, a score $t-|X|\ge3+u$ contradicts comparison at $C-1$. The next score down has $s_1=0$. In general one minimizes (1) over the actual edge, hit, cover and roots jointly.

Here is the site fact we use, including the count needed at $h=2$. Let $K$ be any $K_4$-free graph and let $P'$ be intrinsically safe with pairwise disjoint rows $U_i=N_K(i)\setminus P'$ for $i\in P'$. Write $m(K)$ for its number of marked edges and $\sigma(K,P')$ for the sum of the numbers of nonisolates in $K[U_i]$. If $S(K)\le q$, then

$$
 |K|+g_h(|P'|)\le M(q+h),
 \tag{2}
$$

for $h=0,1$, taking $P'=\varnothing$ at zero. For $h=2$ the same bound holds provided

$$
                 m(K)+2\sigma(K,P')<m(G).                 \tag{3}
$$

**Proof.** At zero use induction. For $h=1,2$ replace each root by an independent group of $h+1$ copies with the same row, and insert empty-row sites, as in [94 §5](../94-synthesis/Bridge.md) and [93]. For completeness the following are the site graphs. Each is triangle-free, has $|P'|+g_h(|P'|)$ vertices and has independence at most $k+h$ on the empty sites and any $k$ groups.

* At one use two shores with one empty site and one copy of every group on each. Include all cross edges except between group mates. A selection lies on one shore or consists of two mates.
* At two and at most four groups take two disjoint empty edges with mate involution $a\mapsto a'$. Use any subset of their four labels as group indices. Group $a$ has $s_a$ seeing $a$ and $p_{a,b}$ seeing $a',b$ for the two $b$ on the other edge. Match mate groups by $s_a s_{a'}$ and $p_{a,b}p_{a',b'}$. For groups on different edges match $s_a p_{b,a'}$, $s_b p_{a,b'}$ and $p_{a,b}p_{b,a}$. Rows on the empties are independent and disjoint across matching edges. On the $p$ sites swapping indices and taking both mates give squares. The group neighbours of $s_a$ are independent. This excludes all triangles.
* At two and at least five groups use three empty sites numbered modulo three with just edge $01$. Each sees its own index in every group. Match index $i$ of an earlier group to $i+1$ of a later group. Two shifts cannot equal one. No empty site completes a triangle.

In either two-step design the perfect matchings imply a triple excludes other groups and at most one double is possible. One selected empty site excludes triples, and two independent empty sites block at least two copies per group by the displayed incidences. This proves the count, including unused groups.

A row is triangle-free by $K_4$ exclusion. Adjacent sites have disjoint rows, hence site edges are bare and the output is $K_4$-free. An old edge marked via a site was already marked by its root. The old part of a safe selection is safe in $K$, and one can restore every used group label together. A bare spoke stays bare at each copy, a triangle with two old points would occur at the copy, and no old point sees two labels. Thus the cap is at most $q+h$. The copies add $(h+1)\sigma$ marked spokes, replacing at least $\sigma$ old ones. At equal cap, (3) rules out order at least $n$ by trimming and minimum marks. At smaller cap use induction. This proves (2).

For (1) at $h>0$, one may erase the edges inside $P$ after removing $X$. They now have no triangles, and were marked in $R$. Thus every safe selection of this edited graph lifts to $R$. The roots are independent and (2) gives $s_h\ge0$, subject to (3) at two. In particular the sufficient mark check $2\sigma<m_0$ from 94 works, where $m_0$ counts marks meeting $V(G)-R$. In (3) one can also credit marks lost inside $R$.

## 3. Exchange on the actual remainder

**Reusable lemma.** Fix the data in §§1–2. Let $A\subseteq F$ consist of labels each seeing at most one member of $P$. Set

$$
 T=G[R-X]-E(G[P]),\qquad D=G[(R-X)\cup A]-E(G[P]).
$$

At $h=2$ use (3) on $D,P$. This suffices for all subsequent deletions and subgraphs with the surviving roots, since $P$ is independent in $D$ and the rows only shrink. Alternatively check (3) just on the final graph for each application. If the initial slack at $h=2$ is used as nonnegative, check it also for $T,P$.

Let $Y\subseteq R-X$, $k=|Y\cap P|$, and let $K$ be any spanning subgraph of $D-Y$ whose intrinsically safe selections are safe in $D$. Then

$$
 |A|>s_h+|Y|+g_h(t)-g_h(t-k)                         \tag{4}
$$

forces an intrinsic $(q+1)$-set in $K$. Every such set lifts to $G[R\cup A]$, uses a label in $A$ and selects a $J$-edge. In particular, if all $J$-edges present in $D-Y$ are retained and become bare in $K$, then

$$
 \boxed{|A|\le s_h+\sum_{v\in Y}(1+h[v\in P]).}           \tag{5}
$$

**Proof.** Each erased $P$-edge was marked in $R$, and participates in no triangle on $(R-X)\cup A$ by the contact hypotheses and safety of $P$. Consequently every safe selection of $D$ is intrinsically safe in $G[R\cup A]$, even when it uses both ends of such an erased edge. The roots $P-Y$ are independent with disjoint rows in $K$. If $S(K)\le q$, (2) gives

$$
 1+\Delta_{2-h}(C)+g_h(t-k)\le L+|X|+|Y|-|A|.
$$

Rearrange and apply the record test. For (5) use $g_h(t)-g_h(t-k)\le hk$ and the fact that no $J$-edge was erased among the roots, because $F$ covers $J$. This proves the lemma.

In the plain induced exchange, take $K=D-Y$. It is enough to kill the supporting triangles, even by removing their third vertices. If all supports of the opposite edges were in $X$, that part of the deletion has **already been paid**. For arbitrary $A'\subseteq F$ apply (5) to $A=A'\setminus N_2(P)$, where $N_2(P)$ denotes all labels seeing at least two roots. Thus one loses at most $|A'\cap N_2(P)|$ from the left. One can instead discard roots, recompute $X$ and retest the enlarged $A$. All statements quantify over the joint choices anew.

**True equality and private lifts.** At $s_0=0$, augment $R$ by any single $d\in B\cup H\cup F$. Its new order forces an intrinsic $(q+1)$-set. Every such selection uses $d$, since even with new supports off $x,y$ a selection inside $R$ could trigger no selected $J$-edge and would give a record missing $H$. For this assertion when $d\in H$, the selected vertices are still all outside $H$ if $d$ is unselected. Dropping the selected $d$ leaves an intrinsic $q$-top of $R$. No selected pair can have depended on that selected vertex for its support. For $d\in F$ there is a private edge $du\in J$ with $u$ in this top and a support $w\in R$.

At $s_h=0$ the same argument applies to each eligible $d\in F$ using (4) with $A=\{d\}$, $Y=\varnothing$ and $K=D$. This time the top avoids $X$ and the support lies in $R-X$. Both conclusions apply on the same original remainder. An actual deletion can have $s_0>0$ here. At positive slack (4) forces a selection for groups exceeding the allowance, without claiming that a prescribed single label lifts.

For a fixed side $i\in\{x,y\}$ write $j$ for the other centre. Call a family $A\subseteq F$ **on side $i$** if $A\subseteq N(i)$ and no edge of $D_j$ on $R\cup A$ meets $A$. This includes all cover labels adjacent only to $i$ among the two centres. More generally it allows tips. Every private edge in this family is in $D_i$. Each single-label lift can take $j$ in ambient safety since no selected $D_j$-edge is possible. Two different labels lifting the same top on this side must be adjacent and have a common neighbour in that top. Indeed their union with the top and $j$ would otherwise be safe of size $C+1$. Their pair if present is marked through $i$, and a triangle on it with $j$ would give a $K_4$. Thus the labels for one top form a clique of size at most two in $N(i)$.

## 4. Forced triangles inside the surviving remainder

**Simultaneous restriction, without signing.** Take any eligible $A$ on side $i$. In $T$ form the family $\mathcal T(A)$ of triangles having an edge $uv$ such that

$$
           u,v\notin N(i),\qquad u,v\in N(d)\quad\text{for some }d\in A.
$$

For **every** transversal $Y$ of these triangles,

$$
 |A|\le s_h+|Y|+g_h(t)-g_h(t-|Y\cap P|).
 \tag{6}
$$

In particular a transversal disjoint from $P$ costs at least $|A|-s_h$ vertices. These triangles lie wholly in $T$. It allows all edges inside $A$.

**Proof.** In $D-Y$ erase precisely the **marked** edges from $A$ to points outside $N(i)$. Retain originally bare edges of this graph. Every triangle meeting $A$ has a vertex outside $N(i)$ by $K_4$ exclusion, hence is destroyed. If it had two vertices in $N(i)$, their edge touches $A$, survives and is now bare. Otherwise it had just one vertex there, in $A$. Its opposite pair $uv$ outside $N(i)$ survives but has no witness in $T-Y$ by the transversal hypothesis. It also has none in $A$ after the erasure. Again a bare pair survives. Thus safe selections lift to $D-Y$ and then to $D$. All $J$-edges in $D-Y$ are incident to $A$ inside $N(i)$, so they remain and become bare. Apply (4).

**Mixed tips.** Equation (6) also holds for arbitrary eligible $A\subseteq F\cap N(i)$, including labels triggering both links, with the following enlargement of $\mathcal T(A)$. Include triangles of $T$ containing an edge $uv$ where

$$
 u\in N(i),\qquad v\in N(j),\qquad u,v\in N(d)
       \quad\text{for some }d\in A\cap Z.
$$

Indeed modify the erasure as follows. Retain the marked spokes from $A$ to the outside of $N(i)$ that belong to $D_j$. Erase also those displayed $uv$ in $T-Y$ with the indicated witness $d$. Such $uv$ are marked in $D-Y$ and bare in $T-Y$. Neither end can be in $Z$ by $K_4$ exclusion. Thus these extra deletions destroy no triangle wholly in $T-Y$ and erase no $J$-edge.

Every triangle meeting $A$ still disappears. With two vertices in $A$, at most one can be a tip, so at least one spoke to the outside is erased. With just $d\in A$ and two vertices outside $N(i)$, both spokes could be protected only by putting the whole triangle in $N(j)$. With $d$, one further vertex inside $N(i)$ and one outside, if the outgoing spoke is protected then the opposite edge is precisely one of the extra deletions. In the cases with two vertices inside $N(i)$ their edge always survives bare. With just one inside, the opposite edge survives bare by the original transversal argument. This proves (6) with the enlarged family.

Here are three consequences.

1. At $s_h=0$ each eligible label in $N(i)$ requires such a triangle. In fact distinct triangles can be assigned to all of them. For any subfamily choose one nonroot per triangle as a transversal, possible because $P$ is independent in $T$. Equation (6) bounds the number of distinct chosen points below by the size of the subfamily. Hall's theorem therefore assigns distinct representatives even if one fixes **in advance** one nonroot on every triangle. At nonnegative slack $s_h$ add $s_h$ dummy representatives, losing at most $s_h$ assignments. This does not assert disjoint triangles.
2. The triangle condition has an equivalent way to charge shared contacts. Build the same family on $R$ with $P$-edges removed, **before** deleting $X$. Its triangles entirely off $X$ are exactly $\mathcal T(A)$. Thus triangles through $X$ contribute no further cost. In particular at saturation a single $X$ hitting all candidate triangles of even one eligible label contradicts comparison.
3. If $T$ is triangle-free, every eligible **independent** $A\subseteq F$ has $|A|\le s_h$, with no side restriction. In $D$ erase every edge of $T$ supported by a label in $A$. Every destroyed triangle leaves both spokes bare and all old bare edges persist. All $J$-edges are spokes and are now bare. Apply (5). In particular at true equality $R$ triangle-free implies $F=\varnothing$. At a saturated site test with $T$ triangle-free, **all** cover labels must see at least two roots. More quantitatively let $E$ be the eligible labels of $F$ in $N(x)\cup N(y)$. When $T$ is triangle-free the mixed version of (6) on both sides gives
   $$
   |E|+|E\cap Z|\le 2s_h .
   $$
   This counts every eligible cover label if $F$ has no superfluous vertices.

**Odd paths at a single label.** At $s_h=0$, for an eligible $d\in F$ take $A=\{d\}$. On $N_D(d)$ form $M_d$ using only edges marked in $T$. Let $U$ be the vertices $u$ with $du\in J$ supported in $D$. Some component of $M_d$ meeting $U$ contains an odd cycle or an odd path between two members of $U$. On one side the path has length at least three, since $U\subseteq N(d)\cap N(i)$ is independent.

To prove this, otherwise colour each component meeting $U$ bipartitely with $U$ on the negative shore. Give the spokes at $d$ to these components the corresponding signs, restricting to marked spokes. Leave other spokes blank. On a triangle $duv$ with $uv$ marked in $T$, the two spokes are opposite or both blank. If $uv$ is bare in $T$, it occurs only in this triangle in $D$. When necessary give it the missing sign. Every touched triangle now has both signs. Erase positive edges. Negative edges become bare and each destroyed triangle retains such an edge. Every safe set in the edited graph is therefore safe in $D$. This edit preserves all old prohibitions and bars every supported listed spoke. Unsupported listed spokes remain bare. This contradicts (4). In particular a one-sided label needs at least four neighbours in $T$ incident to edges of $M_d$. A single supported private edge requires a reachable odd cycle.

## 5. Signed exchange and coherent lifts

The next refinement is conditional on the chosen signs. The all-blank choice is always available. A **partial signing** assigns signs to some marked edges so that every triangle containing a signed edge contains both signs. A full signing signs every marked edge and has this property. Work on $D$ from §3 with $A$ on side $i$. There is at most one $J$-edge in any triangle of $D$, since two would put the whole triangle in $N(i)$.

Choose either orientation of any partial signing. For each $J$-edge $e$ keep every triangle on $e$ whose two other edges are nonpositive (negative or blank). Project each such triangle onto $R-X$, dropping the vertices in $A$. The resulting sets are singletons or pairs. Indeed the third vertex is outside $N(i)$, and at least one end of $e$ lies in $A$. The pairs go from $N(i)$ to its complement.

**Signed transversal theorem.** Every hit $Y$ of these projections satisfies (6). In fact the hit need cover only the projections at $J$-edges selected by some intrinsic $(q+1)$-set of $D$.

**Proof.** Delete $Y$, erase positives, then put back each surviving-endpoint positive $J$-edge for which the two other sides of no triangle have both survived. Such an edge becomes bare. They can all be restored simultaneously because no triangle uses two $J$-edges. In the resulting graph $K$ every triangle was entirely blank in $D$. An old bare edge on the remaining vertices persists. Each destroyed triangle on these vertices retains a negative edge, now bare. Thus safe sets lift to $D$.

If (4) holds, take its $(q+1)$-set. Every $J$-edge selected in the lifted set has a supporting pair of nonpositive edges off $Y$. Indeed a negative edge cannot be selected. A blank selected edge needs a surviving triangle. A positive selected edge would have been reinserted bare unless such a pair survived. The record test gives at least one selected $J$-edge, contradicting the hit. This proves both versions.

At $h=0$ there must consequently be at least $|A|-s_0$ pairwise disjoint projections for **each** orientation. Count distinct forced singleton vertices first, discard sets they hit and apply bipartite matching versus vertex cover to the remaining pairs. At $h>0$ the capacity version uses $1+h[v\in P]$ copies of each point. A singleton forces all its copies and each pair is replaced by the complete bipartite graph on the two copy sets. A cover has to exhaust one end of every such pair, so the same argument gives at least $|A|-s_h$ projections counted with these capacities, allowing repetitions. The matchings need not use distinct labels in $A$.

**Two lifts at saturation.** Let $s_h=0$ and $A=\{d\}$ on side $i$. For **every full signing of $D$**, run the proof with $Y=\varnothing$ twice, reversing signs. Each run gives a lift at $d$ avoiding $X$. In each lift **all** selected $J$-edges are positive and each has a supporting triangle with both other edges negative. The two tops of $R$ differ, since they select nonempty disjoint sets of private edges at $d$. Choose one such triangle $du_+w_+$ and $du_-w_-$ from each orientation, with $du_\pm$ private. Then the four exterior points are distinct. The $u$'s are distinct by the sign on $du$, the $w$'s by that on $dw$, and the two roles lie inside and outside $N(i)$ respectively. This conclusion also holds for separate signings at different labels. For instance for an independent family of $b$ such labels on one side, each with a signable single-label graph, there must be at least $2b$ distinct tops on the same $R$ by the clique argument in §3.

When there is no full signing the partial theorem still applies. For a single listed edge at saturation, even touching that edge is impossible, since one can orient it negative. No signing of an induced restriction has been inferred from its order.

## 6. Keeping shared contacts

Here is a different way to improve the score, without paying for each repeated contact. Take an **independent** $P\subseteq R$, $|P|=t\ge1$, and a deletion $Y\subseteq R-P$. On $T'=R-(P\cup Y)$ form the union of all root links, retaining even the edges with just one witness. Suppose

* this union is bipartite, and
* every vertex of $T'$ shared by two or more roots has **all** its spokes to these roots marked in $R$.

Then a failure requires

$$
 L+|Y|\ \ge\ 1+\max\{\Delta+t+2,\ t+5\}.             \tag{7}
$$

For example, at $L=9$ this excludes even four such roots with $Y=\varnothing$, independently of how many marked shared contacts remain.

**Proof.** Give each root a left and a right copy. Send every contact to the copy on its colour in a common bipartition of the link union. Send every bare contact to both copies instead. Such a contact is private and isolated in the union. Each row is independent and opposite-shore rows for different groups are disjoint. Connect all opposite copies except mates. At one rank use the two empty sites of §2. At two ranks use a pentagon $0,1,2,3,4$ of empty sites. Join each left copy to $0,2$ and each right copy to $1,3$. The site graph is triangle-free. A selection using one shore uses at most one copy per group and two empties. A selection on both shores uses just mates and at most empty site $4$.

Every new edge is bare. The old part of a safe set lifts to $R$. A selected copy blocks every bare contact and one endpoint of every opposite edge, since either colour covers the link. All used roots restore together by independence. Thus the two outputs have caps at most $q+1,q+2$ and orders $n-L-|Y|+t+2,n-L-|Y|+t+5$. The second has fewer marks because $xy$ was lost. This proves (7). When $Y$ is large the test is only sufficient. For disjoint full rows the larger two-rank gains in §2 can be better.

## 7. A test with no cost threshold

**Two rows and a third site.** Suppose $\{z\}$ is a full hit. Put $T'=G-\{x,y,z\}$. Say an intrinsically safe selection in $T'$ is obstructed at centre $i$ if it contains a bare neighbour of $i$ in $G$ or both endpoints of an edge of the $i$-link. Such an edge necessarily has support in $T'$. Every $(q+1)$-selection is obstructed at one or both centres by the missed-record argument, and every $(q+2)$-selection at both, since otherwise one centre returns.

Take independent rows $A_x,A_y$ of $T'$ each meeting every selection of those two sizes obstructed at its own centre. In particular bare rows together with covers of the intrinsically supported opposite edges suffice if independent. Either condition gives comparison under minimum marks.

* The rows are disjoint with independent union.
* There is an independent row $Z'$ disjoint from their union hitting every $(q+2)$-selection. In this case the first two rows may overlap.

In the first case install three sites on $A_x,A_y,A_x\cup A_y$, with just the first two adjacent. In the second use $A_x,A_y,Z'$ and join the third site to each of the first two. All new edges are bare. In both cases an old selection of size $q+2$ blocks all three sites. At size $q+1$ it allows at most one, and smaller sizes allow at most two. The resulting order is $n$ at cap $C$ with fewer marks, a contradiction. In particular, for **any** singleton hit, disjoint side covers together with their bare contacts cannot have independent union, however large $L$ is.

**Multiple tips, arbitrary multiplicity.** Here is a separate necessary condition that applies even without a singleton hit. It uses a transversal $H_g$ of the genuine erasure witnesses only. The following edit is why this smaller family suffices here. It does not replace the full hit in §1.

For each $z\in H_g$ choose either endpoint $i_z$ of $xy$. Erase $xy$ and all $za$ for $a\in N(z)\cap N(i_z)$ other than the opposite endpoint. In the edited graph $G'$ the edge $zi_z$ remains and is bare. Minimum marks forces an intrinsic $(C+1)$-set $W$ in $G'$. If $W$ misses $H_g$, it is also safe in $G-xy$, impossible. Hence $W$ uses some charged tip and cannot use both $x,y$. Since no old bare edge was erased, there is an original triangle in $W$. It must have the form

$$
 z a b,\qquad z\in H_g,\qquad a\in N(i_z)\setminus\{x,y\},
 \qquad b\notin N(i_z),\qquad ab,zb\text{ marked in }G'.
$$

Indeed it uses an erased $za$. We have $b\ne i_z$ since $zi_z$ is bare, and $b$ cannot see $i_z$ by $K_4$ exclusion. Also $a,b$ cannot be other tips since $Z$ is independent. Thus $ab$ and $zb$ survive. The former must have a witness other than $z$, the latter one other than $a$. All three original sides are thick, since $za$ also has witness $i_z$. These conditions hold for **every** simultaneous choice, with the witness tested after all erasures. Two consequences on **every** marked edge follow.

1. There is a genuine record **all of whose tips work in both directions** in the following sense. For each such $z$ and each $i_z$, some triangle $zab$ as above has both $ab,zb$ still marked after just the edit at $z$ and the removal of $xy$. Otherwise the tips failing at least one direction hit all genuine records. Assign each a failing direction. Further erasures cannot create support, contradicting the simultaneous statement.
2. Take $H_g=Z$ and use one fixed endpoint $i$ throughout. The witness to $ab$ must lie outside $\{x,y\}\cup Z$. Indeed $i$ misses $b$, the opposite endpoint misses $a$ by $K_4$ exclusion, and every spoke to $a$ from a tip is gone. Thus **each orientation** forces a triangle in $G-(\{x,y\}\cup Z)$ with an edge $ab$ exposed to a tip, $a\in N(i)$ and $b\notin N(i)$. Moreover $W$ is a single $(C+1)$-set witnessing the failure of this whole edit. The two orientations need not give the same set.

This last test involves no assumption on the cost of any return.

## 8. First unresolved implication and hand-off to 111

The implication from connected spanning marked graph to a contradiction is still missing. In particular $s_0$ and the best $s_1$ can both be positive under the available estimates. Neither the $k$-sum in [78] nor packing supplies a small actual $L$, a saturating root set, or an upper bound on the required triangle transversals. The equal-cap test (3) needs a strict mark saving.

For 111, retain the original labels in $H,F$ and maximize $t-|X|-L$ over joint choices. For each such choice and side use §4 on all eligible labels, including the mixed tips. A single nonroot hitting many required triangles costs one. Check the opposite sign orientations in §5 only on the same enlarged domain. A next target is to force a small transversal of the two families by varying the hit and cover along the actual lifted tops. In parallel the edit in §7 tests the genuine family even at large slack. These are sufficient routes to unrestricted comparison. None requires a separator, a secondary optimum, a universal five-point step or a universal nine-point two-step.

[78]: https://github.com/Drefetr/open-math-agents/blob/c916d9f8913a85ffe64ab36710e451eb3e782f6a/RamseyRelative/Parallel/78-return/README.md
[79]: https://github.com/Drefetr/open-math-agents/blob/eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10/RamseyRelative/Parallel/79-tips/README.md
[93]: https://github.com/Drefetr/open-math-agents/blob/fcb01ea387cb964319f4c494297b63a7122797f7/RamseyRelative/Parallel/93-twostep/README.md
