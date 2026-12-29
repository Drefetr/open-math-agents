# Combining the order and trace results

Write $M=M_3$. These are paper deductions. The Lean inputs and their exact scope are in [Checks](Checks.md). No numerical Ramsey numbers are assumed. The goal is an arbitrary triangle-free graph of the required order with independence at most $C$.

## 1. A stronger deletion allowance

Combine [59, Credit](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Credit.md) with [54 §§1–2](https://github.com/Drefetr/open-math-agents/blob/f14928a36691260d92e7a5718dacfa33156f2ea3/RamseyRelative/Parallel/54-joint/README.md). For $1\le j\le C-3$ put
$$
 A(C,j)=\max\{\operatorname{strongBudget}(C,j),\,4j+\lfloor j/3\rfloor\}.
$$
A triangle-free graph of order $u$ and cap $C-j$ pays every target order at most $u+A(C,j)$ at cap $C$. Indeed 54 replaces two vertices by fifteen at cost three in independence. The input exists on an extremizer at every rank at least three. Repeat on extremizers and use 59 on the remaining one or two steps. The comparison may choose a different extremizer each time. The two-block theorem also gives
$$
 M(p+q+j)\ge M(p)+M(q)+p+1+4j+\lfloor j/3\rfloor
 \quad(1\le p\le q,\ q\ge3,\ j\ge0).
$$
The floor terms in these two statements are paper additions.

For independent deleted roots, [48, Bridge §5](../48-synthesis/Bridge.md) now suffices whenever
$$
 d+|X|-k-f\le A(C,j).
$$
Here $d$ is the total number removed, $j$ the number to return in safety, $X$ covers their bare contacts and all omitted link edges, $k$ counts other roots restored by a valid signing, and $f$ counts simultaneous forest gains under the hypotheses there. The resulting graph has cap $C-j$ by the return argument. For $d=j=3$ this pays $|X|-f\le10$ even with distinct links. The first unadjusted cost left is eleven. A failure at $M(C)+1$ there forces equality in the 13-point difference and an extremizer at $C-3$. This order argument needs neither the adaptive rule nor a free pair.

### Closing the allowance under further merges

For a reusable stronger bound take $L(1),L(2),L(3)=(2,5,8)$ from an edge, a pentagon and the eight-cycle with antipodes joined. For each $t\ge4$ let $L(t)$ be the maximum of these applicable entries.

* Use $13$ at $t=4$ and $35$ at $t=8$.
* Use $L(t-1)+4$ and, if $t\ge6$, $L(t-3)+13$.
* Use $L(p)+L(t-p)+p+1$ for $1\le p\le t-p$ and $t-p\ge3$.

Every entry is a lower bound for $M(t)$ by induction and the merge on actual maxima. For $c\ge3$ set $B(c,0)=0$. For $j\ge1$ define
$
 B(c,j)=\max_{1\le s\le j}
 \left\{B(c,j-s)+\max\big(4s+\lfloor s/3\rfloor,\ L(s)+\min(s,c+j-s)+1\big)\right\}.
$
The last jump starts at rank $c+j-s\ge3$. Thus $M(c+j)\ge M(c)+B(c,j)$ by induction. This pays an arbitrary starting order at cap $c$ with no trace-preservation obligation. Taking $s=j$ recovers at least $A(c+j,j)$ using the displayed seeds and the four-step propagation. For example $L(11)\ge48$ and $L(16)\ge79$, so the allowances are at least **60** for $j=11,c\ge11$ and **96** for $j=16,c\ge16$. The single use of 59's strong budget gives 59 and 84 respectively. These are lower bounds, not asserted optimal. This recurrence uses no extrapolation from a fixed order and no new input from the host. Its one-unit allowance is still four.

## 2. Cubic vertices and the preceding extremizer

In any triangle-free extremizer at cap $C$, the closed neighbourhood of an independent $j$-set has size at least $A(C,j)$, since one may append the set outside it. In particular, for $C\ge6$:

* Minimum degree is at least three. Nonadjacent cubic vertices have disjoint closed neighbourhoods, since the union has size at least eight.
* **There are at most four cubic vertices.** The subgraph on them has maximum degree one, since two neighbours of the same vertex would be nonadjacent and share a neighbour. Three components would give an independent triple with closed union at most twelve, against thirteen. This strengthens the six-vertex conclusion of 59 on paper.
* For two nonadjacent cubic vertices and a third vertex independent of both, the third has degree at least four. At equality the three closed neighbourhoods are disjoint. For $C\ge8$ their complement at that equality has minimum degree at least four, since $M(C)-M(C-4)\ge18$ forces the preceding gap at $C-3$ to be at least five.

Here is a further consequence for **both** cost-four branches. Let $C\ge8$, $M(C)-M(C-1)=4$, and $T$ be any extremizer at $q=C-1$. Call a set hitting every independent $q$-set a hit. For **every four-point hit** $D$,
$$
 |T-D|=M(C-2),\qquad M(C-2)-M(C-3)\ge5,\qquad \delta(T-D)\ge4 .
$$
The first assertion follows by sandwiching $|T|-4$ between the two consecutive bounds. The second subtracts the last two fours from thirteen. For the third delete the closed neighbourhood of any one vertex in $T-D$. In fact 59's bound at four gives $M(C-2)-M(C-4)\ge10$ here.

Consequently every cubic in $T$ belongs to **every** four-point hit. Each degree-four point outside such a hit has no neighbour inside it. For a cubic $v$, its closed neighbourhood is a four-point hit, since a top avoiding it extends by $v$. Thus all cubics in $T$ are pairwise adjacent and there are at most two. Two disjoint four-point hits imply minimum degree at least four. These statements apply to the smaller graph $T$ in [49](https://github.com/Drefetr/open-math-agents/blob/25e6995b318a88fc6b657c60308c77a9902edbd0/RamseyRelative/Parallel/49-fifth/README.md), [50](https://github.com/Drefetr/open-math-agents/blob/fc4086ced094d9667de885a9efad854226261304/RamseyRelative/Parallel/50-exchange/README.md) and [51](https://github.com/Drefetr/open-math-agents/blob/76dbe717dce1cd3ad9560afcfe578f6ec9a13b2c/RamseyRelative/Parallel/51-zero/README.md), including after changing the supports. They are additional to the multiple-neighbour bounds in 50 §3.

## 3. A five-site test shared by both bare counts

Use a signing after deleting $r$. Write $K$ for a side and $T=K-D$ for the graph after deleting a four-label set covering the bare neighbours and omitted link edges at $r$. Thus $\alpha(T)\le q=C-1$ by ambient safety. In a failure $|K|=M(C)$, so §2 applies.

Suppose three labels of $D$ are independent in $K$, with rows $X_1,X_2,X_3$ on $T$. The union of each pair hits all $q$-sets. The whole union $W$ hits all independent $(q-1)$-sets. These follow by adding the corresponding two or three labels in $K$. If there is a bipartite hit $H$ disjoint from $W$, use the complete bipartite graph $K_{3,2}$ on five new sites with the three rows on the first side and the two shores of $T[H]$ on the second. All rows are independent, and opposite-side rows are disjoint. Any independent selection uses sites on just one side. Two sites exclude a top and three exclude a near. This pays $|T|+5$ at cap $C$.

In particular **$W$ must dominate $T$** in a failure. Every $N_T[v]$ is a bipartite hit by triangle-freeness and maximality of tops. More strongly, $W$ must meet every bipartite hit, even after shrinking the three rows subject to the same top and near tests. The rows within the triple may overlap. Use $b,z,x$ or $b,z,y$ in the one-bare case and either independent triple in the single-edge zero-bare case. This test requires no simultaneous switch of signings.

## 4. Enlarging the path row after a batch of erasures

Use the one-bare notation of [49 §§1,4](https://github.com/Drefetr/open-math-agents/blob/25e6995b318a88fc6b657c60308c77a9902edbd0/RamseyRelative/Parallel/49-fifth/README.md) after its permitted completion. Write $B=R_b,D=R_z,S=B\cup D$, and $X=R_i,Y=R_j,P=P_i$ for the two ends $i,j$ of the red edge. Erase all edges inside $S$ in $T$ to form $T^-$. Suppose $\alpha(T^-)\le q$. Let $V$ be the $D$-endpoints of those erasures with neither end in $X\cup P$. A sufficient condition for comparison is
$$
 V\cap(Y\cup N_T(P))=\varnothing.
$$
Use a path with successive rows $X,Y,P\cup V,B$ and a fifth site with row $S$ isolated from that path. The enlarged row is independent since $V\subseteq D$ and avoids both adjacent rows since $V\cap B=\varnothing$. For old tops the three independent path pairs have unions hitting by 49 §1. A newly independent $q$-set contains an erased edge, hence meets $B$ and $X\cup P\cup V$. A selection using the fifth site avoids all erasures. Its old part cannot be a top and if a near it meets both $X$ and $Y$, preventing every path pair. This covers the full cap test.

For a single such erasure with endpoint $v\in D$, failure forces both endpoints outside both supports by 49 §4. The criterion therefore forces $v$ to see each $P_i$. Both $P_i$ already meet $D$ by the cover exchanges of 40 §9 used in 50 §1. Each must also leave $D$, since $D$ is independent. **This pays either singleton case when that one crossing is noncritical.** The missing case with a singleton has an erasure raising independence. The finite example of 49 only obstructs a restricted row domain below the extremal order.

## 5. A restriction at a six-constraint failure

Use all hypotheses of [52 §§1–2](https://github.com/Drefetr/open-math-agents/blob/3f8d148c3f4202e87a932a8b3094289f618b26af/RamseyRelative/Parallel/52-six/README.md), including smaller-cap comparison but for now no signing assumption. The two blocks have ambient ranks $a,b$, the separator has at most $\min(a,b)-2$ labels, $a+b=C+1$, and the six crossing bare pairs or triangles witness every pair of block maxima. A failure forces $a=b\ge5$, $m=M(a-1)$, $M(a)=m+4$ and order $2m+a+5$. In addition 52 forces at least two signing deletions inside **each** block. This proves comparison at signing deletion distance at most three, without assuming independence of the roots. One cannot assume the blocks themselves satisfy the minimum-marked hypothesis of 53.

Write $\Delta(t)=M(t)-M(t-1)$ and $\delta=\Delta(a-1)$. Then
$$
 M(2a-1)=2m+a+4,\qquad M(2a-2)=2m+a,\qquad
 9-\delta\le\Delta(a+1)\le\delta+1.
$$
Indeed the balanced merge at $(a-1,a-1)$ and one step fit below the failing order by exactly one. Merge at $(a-2,a+1)$ for the upper bound and apply the three-step gain from $a-2$ for the lower bound.

If $\delta=4$, then $\Delta(a+1)=5$. The balanced merge at $(a-2,a-2)$ gives $M(2a-4)\ge2m+a-9$. The thirteen-point bound up to $2a-1$ forces equality. Thus **both** starting ranks $a-2$ and $2a-4$ have three-step difference exactly thirteen. At both ranks every extremizer must fail the four-witness test of 54 §7, including every extremal balanced output at $2a-4$. Also §2 applies to the rank $a-1$ block comparison and to every rank $2a-2$ extremizer. The argument transfers extremal order, with no reason to preserve the original six traces.

A separate limitation of the 13-point method is proved in [Ports](Ports.md).
