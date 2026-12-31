# A quadratic cost for the union of possible contacts

A perfect matching can meet the vertex-cover requirement of [SynchronizedContacts](SynchronizedContacts.md) and still leave a large family of excesses untouched. There is a stronger obstruction from smaller-cap comparison. It applies to the **union** of contacts, even when they cannot all be installed together.

There is also an application on the other side of the argument. A failed column forces a dense supply of **original** forbidden cliques across its concentration cut. This uses the actual near-maxima in the graph before installing any template.

## 1. Common excesses across a cut

Work at the least failing cap $C$. Thus any four-clique-free graph of intrinsic safe rank at most $i<C$ has order at most $M(i)$, the triangle-free Ramsey order, with $M(0)=0$. Safety excludes bare edges and triangles. Fix $1\le c<C$ and two four-clique-free graphs on $T,X$. Vary the crossing edges arbitrarily, keeping both induced graphs fixed. Consider any nonempty collection of four-clique-free outputs. For every crossing conflict of every output, pick **one crossing edge** of that conflict and let $E$ be the bipartite graph of all picked edges without multiplicity. The choices may vary by output and conflict.

Write $b=|T|+|X|-M(c)>0$. Use the stronger two-shore price
$$
   R=\min_{0\le i\le c}\big((|T|-M(i))_+ + (|X|-M(c-i))_+\big).
$$
It is the least deletion bill allowing a split of the cap under which both remaining shore orders fit. Disjoint union gives $R\ge b$. In fact $R>b$ when both orders are strictly below $M(c)$. For internal splits use $M(i)+M(c-i)+1\le M(c)$. To see this, take the two triangle-free extremizers with distinguished points $u,v$, add $uv$ and a fresh point seeing both old open neighbourhoods. There is no triangle. An independent set using the new point cannot reach both old maxima since avoiding the two neighbourhoods would then force both $u,v$. The two endpoint splits cost more than $b$ by the order hypothesis.

Let $\tau$ be the minimum number of vertices meeting every $(c+1)$-set safe in **all** outputs. An empty family has $\tau=0$. Define
$$
                 f_c(m)=\left\lfloor\frac{\sqrt{1+8cm}-1}{2}\right\rfloor .
$$
For every vertex set $Z$,
$$
 \boxed{\qquad
       \tau+|Z|+ f_c(e(E-Z))\ \ge\ R,\qquad
       \tau+|Z|+c\,\Delta(E-Z)\ \ge\ R .
       \qquad}                                                       \tag{1}
$$
Take the maximum degree of an empty graph to be zero. The old cover test is the case when $Z$ removes all contacts. The proof works with any larger edge list, in particular the union of all proposed contacts. It needs no closure under combining outputs.

**Proof.** A pair of intrinsically safe shore selections with no picked edge between them has a commonly safe union. A triangle on a shore is already a shore conflict, and an edge bare in an output was already bare on its shore. This implication continues to hold when the shore selections are intrinsically safe after extra vertex deletions.

Remove $Z$ and a transversal of size $\tau$, and call the remaining shore sizes $u,v$. No commonly safe excess remains. Let $B$ be the same two-shore price at orders $u,v$ and suppose $B>0$. Both sizes are at most $M(c)$, so $B\le\min(u,v)$. Order the remaining $T$-vertices by decreasing residual picked degree $d_1\ge\cdots\ge d_u$.

For $0\le a<B$, discard the first $a$ on this shore only. Take the least $j$ with $M(j)\ge u-a$. Then $1\le j\le c$ and the remaining shore contains an intrinsically safe $j$-set $J$ by comparison at $j-1$. Remove its picked neighbours on the other shore. If more than $M(c-j)$ points remain, they supply a compatible $(c-j+1)$-set, impossible. Hence
$$
       j d_{a+1}\ \ge\ |N_E(J)\cap X_{\rm remaining}|
            \ \ge\ v-M(c-j)
            \ \ge\ B-a.                                             \tag{2}
$$
Indeed the split at $j$ requires deleting at most $a$ points of the first shore, so the second must still cost at least $B-a$. There is no assumption on successive Ramsey jumps. In fact one may maximize $[v-M(c-j)]/j$ over all $1\le j\le c$ with $M(j-1)<u-a$. Both orientations of the cut work. Summing $d_{a+1}\ge (B-a)/c$ gives $2c\,e(E-Z)\ge B(B+1)$ and the first term gives $c\Delta(E-Z)\ge B$. Each removed vertex reduces the price by at most one, so $B\ge R-|Z|-\tau$, proving (1).

In particular when $b=\Omega(n)$ for $n=\Theta(C^2/\log C)$ and $c\le C$, even the union of $o(n/C)$ matchings leaves $\tau\ge b-o(n)$. To get $\tau=0$ requires $\Omega(n^2/C)$ distinct contacts. When $b$ is linear this requirement persists after an arbitrary deletion of a sufficiently small fixed fraction of the order.

### A core on both shores

For $\tau<R$ put $L=R-\tau$. Peel vertices whose current degree is less than
$$
                        L^2/(8c(|T|+|X|)).
$$
At most $L^2/(8c)$ edges disappear. Take $Z$ to be either remaining shore. Every edge of $E-Z$ disappeared in peeling. Formula (1) gives $|Z|\ge L/2$. Thus both sides of this minimum-degree subgraph are large, without an upper degree assumption.

### A matching formula at every multiplicity

Put $L=(R-\tau)_+$. For each positive integer $k$, the picked graph contains $k$ edge-disjoint matchings whose sizes differ by at most one and whose **total** size is at least
$$
                 \sum_{i=0}^{k-1}(L-ic)_+.                           \tag{3a}
$$
In particular one matching reaches $L$ exactly or better. To see this, the maximum number of edges with degrees capped at $k$ equals
$$
                 \min_Z \{k|Z|+e(E-Z)\}.
$$
Use integral maximum flow with source and sink capacities $k$ on the two shores and unit capacities across. A cut pays for first-shore points on the sink side and second-shore points on the source side, then all uncovered edges. By (2), with $s=(L-|Z|)_+$ the uncovered edges number at least
$\sum_{r=1}^s\lceil r/c\rceil=\sum_{i\ge0}(s-ic)_+$.
Each of the first $k$ terms can lose at most $|Z|$ relative to the sum in (3a). Finally edge-colour the bipartite subgraph with $k$ colours. If two sizes differ by at least two, switching on an alternating path with one more edge of the larger colour reduces the sum of squares of the sizes. This gives balance.

### Why even full coverage can fail

Take two disjoint triangle-free extremizers of cap $c$, both of size $M(c)$, and allow some fixed perfect matching between them, or any subset of it. Every installation is triangle-free. Here $b=M(c)$ and the union has vertex-cover number exactly $b$. Yet the common excesses have transversal number at least $M(c)-c$ by (1). This control uses genuine Ramsey order on both shores. It illustrates a limitation of the cover test and is not a proposed first failure.

## 2. The original concentration cut

Now take a single maximum-order graph $G$ of order $n=L(C)>M(C)$ at that least failure. Freeze its original conflicts. Suppose $V=N\sqcup T\sqcup X$ and
$$
  S\text{ originally safe},\quad S\cap N=\varnothing,\quad
             |S\cap T|\le h\quad\Longrightarrow\quad |S|\le c,       \tag{3}
$$
where $1\le h\le c<C$. This is [FractionalColumns, (2)](FractionalColumns.md) with $c=C-D-1$ and $h=r/8$. Use $b=|T|+|X|-M(c)>0$. Pick one crossing edge per original crossing conflict contained in $T\cup X$ to form $E$. No template is used here. When $|T|\le M(h)$, the picked graph satisfies (1) with $\tau=0$ and **$h$ replacing $c$ in the degree and edge bounds** (the price $R$ still uses cap $c$). Indeed the proof of (2) only needs $j\le h$ in the first shore, and its union would violate (3). The second shore has order at most $M(c)$ by (3). Thus (3a) holds with $L=R$ and decrements $h$. This extraction allows the matched labels to vary across matchings. The next estimates use the original large selections to do more.

For $1\le j\le h$ put
$$
                P_j=|X|-M(c-j).
$$
For any $A\subseteq T$, $Y\subseteq X$ with $|A|<b$ and $|Y|<P_j$,
$$
 \boxed{\quad e(E-(A\cup Y))\ \ge\
                 (b-|A|)\left\lceil (P_j-|Y|)/j\right\rceil .\quad}  \tag{4}
$$
In fact at least $b-|A|$ distinct remaining labels have at least the indicated degree into $X-Y$.

To see this, first take any originally safe $j$-set $J\subseteq T$. Every hitting set in $X$ for the outside portions of all original crossing conflicts in $J\cup X$ has size at least $P_j$. Otherwise smaller-cap comparison on the rest of $X$ gives a selection of size $c-j+1$ which together with $J$ violates (3). This applies to the union of the picked neighbourhoods of $J$.

Next, after removing **any** fewer than $b$ labels, the remaining graph on both shores still has order above $M(c)$. It supplies an originally safe $(c+1)$-set, necessarily using at least $h+1$ labels by (3). If fewer than $b-|A|$ remaining labels had the required degree, remove them and $A$. From this same surviving selection take $j$ labels. Their picked neighbours together with $Y$ number strictly fewer than $P_j$, a contradiction. The preliminary removal here is only on the label side. The exterior veto $Y$ is charged separately at the hitting step.

### Whole conflicts in simultaneous groups

Assume $|Y|<P_j$ and use any positive integer $q$ with
$$
                     2(hq-j)<P_j-|Y|.                              \tag{5}
$$
One can choose $\lceil b/h\rceil$ disjoint groups of $h$ labels, each contained in an actual original $(c+1)$-set avoiding $N$. In every group at least $h-j+1$ different labels can each be assigned $q$ original crossing conflicts containing that label. All label points of those conflicts belong to the group. Within a group the **entire exterior portions** of the assigned conflicts are pairwise disjoint and avoid $Y$. Different groups can reuse exterior points, but no conflict repeats.

Indeed remove the earlier groups on the label side and use the same surviving-selection argument. In one new group start every label at load zero. While at least $j$ labels have load below $q$, choose $j$ such labels. At most $hq-j$ conflicts have been assigned. Their exterior portions use at most $2(hq-j)$ points. Together with $Y$ this is too small to hit all crossing conflicts on the chosen $j$ labels. Take a fresh conflict and assign it to one of its labels. This terminates with the asserted loads. A second label in a triangle may recur as a partner, so the assertion does not imply disjointness of the label partners.

For $j=\lceil h/2\rceil$ and $h=\Theta(C)$ we can take the fixed column density small enough that $|T|\le M(j)/2$ by Ramsey growth. Then
$$
                     P_j\ge b+M(j)-|T|=\Omega(n).
$$
Thus even when $b$ is sublinear, each group supports $\Omega(n)$ different conflicts, distributed over $\Omega(C)$ designated labels at $\Omega(n/C)$ per label, after an arbitrary sufficiently small linear exterior veto. At $D=\Omega(C)$ one has $b=\Omega(n)$ by $|N|\le2(C+1)$ and disjoint union. There are then $\Omega(n/C)$ groups. The asymptotic application inherits the linear supply assumption from [ColumnLoads](ColumnLoads.md). The finite proofs need no independence estimate.

## 3. Parallel matchings at the full deletion budget

Here is a stronger allocation when $T$ is small compared with $P_j$. Fix the projection of each original crossing conflict in advance and write its chosen edge as $tx$, with $t\in T$, $x\in X$. For a positive integer $u$ assume
$$
                |Y|+16b+16ju\le P_j.                              \tag{6}
$$
Then there are **$4u$ edge-disjoint matchings of size $b$ on the same $b$ labels** in the picked graph $E$, avoiding $Y$. Within each matching the witnessing original conflicts have disjoint entire exterior portions. For each matched label all its witnessing conflicts have disjoint exterior portions even across matchings. Their label portions lie in a single $j$-set taken from a single originally safe $(c+1)$-set avoiding $N$, chosen for that label. A triangle's second label can recur. If also matched, that partner comes later in a common order of the labels.

**Proof.** Build $b$ lists consecutively. At each step remove only the earlier designated labels on the $T$ side and choose a surviving $(c+1)$-set as above. Fix any $j$ of its labels. In addition to $Y$ veto exterior points already used in $u$ lists. Each earlier list contains $8u$ conflicts using at most $16u$ exterior points, so fewer than $16b$ extra points are vetoed. The surviving crossing conflicts on the $j$ labels have exterior hitting number at least $16ju$. Greedily pack disjoint exterior portions. A maximal packing has at least $8ju$ members because each portion has size at most two. Some designated label of their picked edges occurs at least $8u$ times. Keep $8u$ such offers as its list, then remove this label for the next step. No conflict can be used in a later list because it contains this label.

Each exterior point is now in at most $u$ offers globally. Extract one disjoint choice per list and remove the chosen offers, repeating $4u$ times. Before each extraction every list still contains more than $4u$ offers. For any $k$ lists, a set hitting all their remaining offers has size greater than $4k$ by the load bound. Apply the [finite disjointness lemma](WitnessBundles.md#1-a-finite-disjointness-lemma) with resource size two, padding singletons with distinct private points. Thus every extraction succeeds. The chosen projected edges form matchings because the designated labels are distinct. No picked edge repeats since its label's list has disjoint exterior portions.

Each matching by itself can be installed as the entire crossing graph over **any** two four-clique-free shores. All its edges are bare. The union has cover number exactly $b$ by the matching lower bound and the common label cover. The assertion about installation does not require that the old triangles survive.

At the failed-column scale take $j=\lceil h/2\rceil$ and reduce the fixed column density further so $|T|\le M(j)/64$. Since $b\le |T|$ by (3) and comparison on $X$, condition (6) permits $|Y|\le M(j)/4$ and $u=\lfloor M(j)/(32j)\rfloor=\Theta(n/C)$. Thus one can actually attain full cover and the necessary order of magnitude of contacts in Section 1 when $b=\Omega(n)$.

### The residual obstruction even at full cover

The parallel matchings on $b$ fixed labels attain the old cover price. But if both shores have order strictly below $M(c)$, then $R>b$. The common label cover leaves a transversal lower bound $R-b$ for the common excesses by (1), irrespective of how many matchings use it. Equivalently, deleting these labels leaves two nonempty anticomplete shores of total order $M(c)$, which cannot both fit by strict gluing. To use the greater reach guaranteed by (3a), one must allow the supporting labels to change or enlarge the cover.

## 4. All partitions of the original graph

The price argument extends to the **original cap $C$**, independently of the failed column. Let $V_1,\ldots,V_m$ be an ordered partition of the same $G$, with each order at most $M(C)$. Define
$$
 R_{\mathcal V}=\min_{\sum_i a_i\le C}
                \sum_i (|V_i|-M(a_i))_+
$$
over nonnegative integers. For every original conflict meeting more than one part pick any one of its edges between parts. Orient the distinct picked edges forward in the given order and write $D^+$ for outdegree. For any set $Z$ and integer $q\ge0$,
$$
 |\{v\notin Z:D^+_{E-Z}(v)>q\}|\ \ge\ R_{\mathcal V}-|Z|-qC.        \tag{7}
$$
In particular $e(E-Z)\ge\sum_{q\ge0}(R_{\mathcal V}-|Z|-qC)_+$. No factor two is needed.

Remove $Z$ and the vertices counted on the left. Process the surviving parts in order. In each part choose an intrinsic maximum of what remains and discard its forward neighbours in unprocessed parts. The union of the choices is originally safe. No internal conflict survives, and a crossing conflict would contain a picked edge whose later end was discarded. Hence the sizes $a_i$ of the choices sum to at most $C$. At most $qC$ points were discarded along the way. Each part when processed had order at most $M(a_i)$ by smaller-cap comparison for $a_i<C$ and the initial size hypothesis for $a_i=C$. The total deletion bill must therefore reach $R_{\mathcal V}$, proving (7). For two parts the flow argument of (3a) now applies directly at $C$, with $L=R_{\mathcal V}$.

If $e(E)=o(n^2/C)$, then $R_{\mathcal V}=o(n)$. A minimizing split has
$$
 n-o(n)\le\sum_i \min(|V_i|,M(a_i))\le\sum_i M(a_i)\le M(C)<n.
$$
Thus sparse separation requires near equality in Ramsey addition and $\sum_i\big||V_i|-M(a_i)\big|=o(n)$. This uses no regularity of the jumps.

### A region expanding for every choice of crossing edges

There are absolute constants $\delta,\eta>0$ such that for sufficiently large $C$ one can find $U\subseteq V(G)$ of order at least $\delta n$ satisfying the following for **every** bipartition $U=A\sqcup B$. Delete any $Z\subseteq U$. Cover all original conflicts contained in $U-Z$ meeting both sides by crossing edges $E'$, using at least one of their own edges per conflict. Then
$$
               |Z|+(C/n)|E'|\ \ge\ \eta\min(|A|,|B|).                \tag{8}
$$
A bare edge costs itself. A single edge used for many triangles costs only once. Only conflicts inside $U-Z$ are tested, with their status frozen in $G$. The deletions and cover may be chosen afresh on each cut.

In particular, **every cut has at least $\eta\min(|A|,|B|)/3$ vertex-disjoint whole crossing conflicts**. Use the vertices of a maximal disjoint family as $Z$ and no edges. With no deletions the edge requirement is at least $\eta(n/C)\min(|A|,|B|)$. These conclusions hold on the same region.

First fix small $\delta$ so every partition into parts of order at most $\delta n$ has $R_{\mathcal V}\ge n/2$. Indeed $n=\Theta(C^2/\log C)$ by [Ramsey growth](RankLoss.md) and smaller-cap comparison (deleting a closed neighbourhood costs at most $C+1$ and reduces rank by at least one). For a small fixed $\epsilon>0$, pieces charged $a_i\le\epsilon C$ contribute in total at most
$C\max_{1\le j\le\epsilon C} M(j)/j=O(\epsilon n)$
to the sum of capped orders, uniformly for sufficiently large $C$ after fixing $\epsilon$. This follows from the upper bound $O(j^2/\log(2+j))$. Larger charges occur at most $1/\epsilon$ times, contributing at most $\delta n/\epsilon$. Choose $\epsilon$ then $\delta$ to make the sum at most $n/2$. Also $\delta n\le M(C)$.

If no such $U$ exists, split every piece of size greater than $\delta n$ along a violating nontrivial cut. Keep all vertices in the partition tree, recording the chosen deletions and cover at each split. The smaller sides of all splits have total size at most $n(1+\log_2(1/\delta))$, since a point's piece at least halves whenever charged. Take $\eta(1+\log_2(1/\delta))<1/32$. Then the union $Z_*$ of recorded deletions has size below $n/32$, and the covers together use fewer than $n^2/(32C)$ edges.

For every conflict crossing final pieces use the first split separating its vertices. If touched by that split's deletion, pick a crossing edge of the conflict incident to a deleted point, possible even for a triangle. Otherwise pick its edge from the recorded cover. These edges still cross final pieces. After removing $Z_*$ the picked graph therefore has fewer than $n^2/(32C)$ edges. But (7) requires at least $(n/2-n/32)^2/(2C)$, a contradiction.

The proof also works inside any prescribed region of order at least $\rho n$ for fixed $\rho>0$. Use the same original conflicts and $C$, choose the final capped sum at most $\rho n/2$, and choose $\eta(1+\log_2(1/\delta))<\rho^2/32$. Thus disjoint regions satisfying (8) with common constants depending on $\rho$ cover all but fewer than $\rho n$ vertices.

This complements [TwoScales](TwoScales.md). The degree scale here is smaller. In exchange, (8) holds across all cuts of one region against adaptive covers of actual conflicts and the proof requires only classical Ramsey growth.

## 5. What this leaves open

The first test rules out sparse unions even when their contacts jointly cover the budget. The second supplies real crossing conflicts at the relevant scale in the original graph, including those whose supports a replacement could destroy. The remaining problem is to turn this supply into compatible contacts. In particular, projecting a triangle onto one edge is valid for finding common safe selections by avoidance. Installing that edge as a bare contact requires a separate proof.

[Finite controls](contact_budget.py) check the common-survivor price, the matching example, repeated extraction on synthetic lists and the allocation using both kinds of triangles. They do not certify the asymptotic theorem.
