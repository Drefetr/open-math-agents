# Reverse assignments and a common deletion budget

[ExteriorContacts](ExteriorContacts.md) left open whether a small set of expensive points can pay for all near-maxima. There is a way to charge *distinct* points, even when successive near-maxima overlap almost completely. Either the original maximum supplies many disjoint triangle pairs to a single exterior selection, or the concentration must take the form of large stars, with many different exterior tips per centre. Both branches admit simultaneous second witnesses. In the star branch the first blockers share one point at their owner, a significant difference for recovery.

## 1. A finite alternative

Use the cleared cut of ExteriorContacts. The original safe maximum $S$ has size $C$ and $O$ is the exterior of order $n-k$. All mixed conflicts on these two sets are triangles with two points of $S$. For $x\in O$, write $J_x=G[N(x)\cap S]$, and $J(T)$ for the union of its edges over $x\in T$, on vertex set $S$. For **every** originally safe $T\subseteq O$,
$$
                 \alpha(J(T))\le C-|T|.                         \tag{1}
$$
All these graphs are triangle-free. This is the original cap applied to $T$ together with any independent subset of $J(T)$.

Fix a positive integer $D$ and let
$$
        K=n-k-M(C-D),\qquad 1\le D<C,\qquad K>0 .
$$
Every deletion of fewer than $K$ points in $O$ leaves an intrinsically safe selection $T$ of size greater than $C-D$ by smaller-cap comparison. It is originally safe. We also allow any originally safe $T$ with $|T|\ge C-D$ in the arguments below.

Take positive integers $t,R$ satisfying
$$
  2Dt\le C/8,\qquad 3D<C/8,\qquad
  2tRC < e_*(\lceil C/8\rceil,3D),                               \tag{2}
$$
where $e_*(m,u)$ is the least edge count of a triangle-free graph on $m$ vertices with independence number at most $u$ (infinity if impossible). No computation of this parameter is required. One can use the elementary bound $e_*(m,u)\ge m(m/u-1)/2$ by the random ordering inequality, or the stronger bound below.

For each such $T$ try to take $D$ distinct $x\in T$ with a matching of size $t$ in each $J_x$, vertex-disjoint across all owners. **If this fails**, both statements follow.

* For any $A\subseteq S$ of size at least $C/2$, there are at least $D$ distinct $x\in T$ with a star of $R$ leaves in $J_x[A]$. In fact for any fewer than $D$ forbidden owners there is such a star outside them.
* For any $A\subseteq S$ of size at least $C/2$, at least $C/4$ different centres in $A$ have such a star in $A$ on some owner in $T$, even after the loss of fewer than $D$ owners.

**Proof.** Greedily pack matchings until stuck. The chosen owners $P$ number fewer than $D$, and their endpoints $Q$ number at most $2Dt$. For each $x\in T-P$, a maximal matching in $J_x[S-Q]$ has fewer than $t$ edges. Its endpoints cover all edges there.

Fix any veto $V\subseteq T$ with $|V|<D$. Remove $P\cup V$ from $T$, leaving $T'$. By (1), $\alpha(J(T'))\le3D$. Suppose fewer than $C/4$ centres in $A$ have the required star on an owner of $T'$. Remove these centres and $Q$ from $A$, leaving a set $B$ of at least $C/8$ points. For every $x\in T'$ the graph $J_x[B]$ has maximum degree below $R$ and a cover of size at most $2t$. Hence
$$
       e(J(T')[B])\le \sum_{x\in T'} e(J_x[B])\le 2tRC .
$$
Restriction to $\lceil C/8\rceil$ vertices contradicts (2). This proves both assertions, using as veto all owners with a star if there are fewer than $D$. In particular the conclusion is uniform over the choice of $A$ after seeing the allocation.

### A polynomial contact bill

Put $a_x$ equal to the number of nonisolated points of $J_x$. Already the same proof on $S-Q$, without removing any centres, gives
$$
       2t\sum_{x\in T-P}a_x
                 \ \ge\ e_*(\lceil C/8\rceil,3D).
$$
Indeed each cover point has degree at most $a_x$. The triangle-free average degree estimate proved in [ExteriorContacts, Section 3](ExteriorContacts.md#3-a-higher-contact-scale-for-near-maxima) gives, as $D=o(C)$,
$$
         \sum_{x\in T}a_x=\Omega\!\left(\frac{C^2\log(C/D)}{Dt}\right).   \tag{3}
$$
This conclusion needs only failure of the packing and $2Dt\le C/8$. It is a polynomial improvement over the unconditional contact estimate when $C/(Dt)$ is polynomial. It holds separately for each failing $T$.

## 2. Distinct tips over the entire budget

Suppose no permitted $T$ admits the matching allocation. Start with $A=S$. Choose a centre $i\in A$, reserve
$$
                        b=\lfloor K/(2C)\rfloor
$$
distinct exterior points $x$, each tipping a star at $i$ with $R$ leaves in $A$, then remove $i$ from $A$. Never reuse a reserved $x$. For $b>0$ this can be done for at least $\lfloor C/2\rfloor$ centres.

Indeed at a stage with $|A|\ge C/2$, suppose every centre has fewer than $b$ eligible unused tips. Delete all tips already used and all these candidates. The total cost is at most $(C-|A|)b+|A|b\le K/2$. A surviving intrinsic maximum contradicts Section 1 on this $A$. This argument requires no assumption on how much two such maxima intersect. Each assigned $x$ sees $i$ and at least $R$ other points of $S$, each adjacent to $i$. The leaves can be reused across assignments. All tips at a given centre are independent since an edge between two of them would have a tip in $S$.

One can also insist that a large group of stars coexist with disjoint vertices. If $D(R+1)\le C/2$, fix any one permitted $T$. Repeatedly forbid earlier owners and remove all earlier centres and leaves from the available base. Section 1 supplies $D$ stars with distinct owners and disjoint vertex sets on $S$. Repeating on new intrinsic maxima while deleting only the $D$ used owners per round supplies $\lceil K/D\rceil$ rounds, with all owners distinct globally. The base sets need be disjoint only within a round.

### Repeated tips force other edges

Fix one assigned centre $i$ and its set $X$ of $b$ tips. For every nonempty $Y\subseteq X$ the edges of $J(Y)-i$ need a vertex cover of size at least $|Y|-1$. Indeed $Y$ is independent, so deleting $i$ and a cover from $S$ admits all of $Y$ by the cut identity. This also proves that at most one of these tips can have all its blockers through $i$.

Take a maximal list of disjoint edges avoiding $i$, each witnessed by a different tip in $X$. If its length is $m$, its $2m$ endpoints cover the edges for all unused tips, so $3m\ge b-1$. Every listed edge has at least one endpoint outside $N[i]$ by triangle-freeness on $S$. More strongly, after vetoing any $q$ additional base points the same proof gives $3m\ge b-1-q$. These extra edges need not lie in the particular near-maximum that supplied another tip. All their tips at this centre coexist as an independent set.

## 3. Mixed records inside one selection

In either allocation on a single $T$ we have $D$ owners, each with $p$ different starts in $S$, where $p=t$ for matchings and $p=R$ for stars. Use one endpoint per edge for matchings and the leaves for stars. All starts are distinct. In the matching case the other endpoint of each pair is reserved with its start. In the star case the centre is shared within one group only.

For $p\ge 16$, one can keep at least $D/8$ owners, each with at least $\lfloor p/8\rfloor$ records, allowing a second triangle to use starts from different groups. Each record includes two whole first pairs and an actual second triangle on their starts and one point of $T$ outside **all** designated owners. In the star case an owner's centre may recur wherever its leaves are used. All other resources are disjoint between records.

To see this, take a maximal disjoint family of second triangles using two starts and one nonowner of $T$. If it has size $m$, the unused starts together with the remaining nonowners of $T$ are safe by maximality and the cut identity. Thus
$$
                  Dp-2m+|T|-D-m\le C,\qquad
                  m\ge D(p-2)/3 .
$$
Charge each triangle to either one of its starts, retaining the other whole pair as well. Each owner gets at most $p$ charges. If fewer than $D/8$ owners reach $p/8$, then $m<Dp/8+Dp/8=Dp/4$, impossible. Since $T$ induces a triangle-free graph, among those owners one can keep $\Omega(\sqrt D)$ independent ones (use a large neighbourhood or greedy colouring). Retain the full reservations of all their charged records even when the other start belongs to a discarded group.

In the matching case insertion of any subset of these retained owners into the original maximum $S$ costs at least $\lfloor t/8\rfloor$ deletions per owner, even before counting second triangles. This is a reverse comparison. The owners belong to a common exterior near-maximum and the first pairs to one exact maximum. In the star case one centre hits all the first pairs of its group. The second triangles cannot simply be charged as further compulsory omissions since their tips need not be returned.

## 4. Scales and the remaining issue

Write $k=O(C^{1+g})$ for the original clearing cost. Fix $g<\sigma<1$ and take $D=\lceil C^{(1+\sigma)/2}\rceil$. By disjoint union and Ramsey growth,
$$
 K> M(D)-k=\Omega(C^{1+\sigma}/\log C).
$$
For $t=R=\lfloor(C/D)^{1/2}\rfloor$, (2) and the simultaneous star budget hold eventually because $e_*=\Omega(C^2\log(C/D)/D)$. Thus both widths grow polynomially. In the absence of a reverse matching allocation, at least $\lfloor C/2\rfloor$ centres each receive $\Omega(C^\sigma/\log C)$ globally distinct tips supporting these stars. Every permitted $T$ has average active contact at least $\Omega((C/D)^{1/2}\log(C/D))$ by (3). The contact argument here needs no four-clique-free independence preprint.

### Exact-cap control for stars

Take any triangle-free graph on $S$ with independence number $d$ and a maximum independent set $I$. Orient every edge meeting $I$ toward $I$, and the rest arbitrarily. Give each $i\in S-I$ a private exterior point adjacent exactly to $i$ and its outgoing neighbours. Every such star is nonempty by maximality of $I$. Put no edges between exterior points. Each exterior link is exactly a star by triangle-freeness. The graph is four-clique-free and all edges have a triangle tip.

The original cap is **exactly** $C=|S|$. Indeed, in any $A\subseteq S$ the sinks of its induced orientation are independent, so there are at most $d$ sinks. Each nonsink in $A$ forbids its own distinct exterior point. At most $(C-d)-(|A|-d)$ exterior points can therefore join $A$. Conversely, for any subset of exterior points, deleting just their centres from $S$ suffices to admit them. The full exterior is independent of deficit $d$ and no owner supplies two disjoint first pairs. Taking triangle-free Ramsey extremizers gives $d=o(C)$ along an unbounded sequence. This tests the exact cut and omission price. Its order $2C-d$ is below Ramsey order and it lacks the repeated supply of distinct tips per centre.

The unresolved issue is to exploit the many different tips per centre at Ramsey order. Their number is charged once across all rounds, but the degree budget still allows $C^\sigma/\log C$ contacts at each centre. The matching outcome would also need a conversion into an order gain. [Finite checks](reverse_stars.py) exercise the cut, both allocations, second triangles and deletion-budget argument.
