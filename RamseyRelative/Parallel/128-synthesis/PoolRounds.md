# Returning the unfinished part of a pool

**Theorem.** In one minimum-marked first failure, take any independent set $P$ of size $p$. Every label can be assigned two disjoint blocking contacts, including their supporting tips, in an ordering with the following properties.

* Every endpoint is outside $P$. The other tip of a triangle contact is either outside $P$ or a label in a strictly earlier round.
* In a round the contacts have disjoint resources (endpoints and other tips) across all labels and both choices. There are $O(\log\log(p+2))$ rounds as $p$ grows.
* For any fixed $0<\epsilon<1$, all but a bounded final segment of labels can simultaneously receive $\lfloor a^{1-\epsilon}\rfloor$ contacts each, where $a$ is the pool size at the start of their round. These resources are disjoint **across all those rounds**. The bound on the final segment depends only on $\epsilon$. A label used as a tip can still be a root in its own earlier round.

The proof gives a smaller-cap reduction whenever the round fails its price test. It changes which labels return while keeping every witness in the original graph or a specified induced remainder. The assignments do not assert simultaneous membership of the endpoints in one selection. They complement the [single-selection result](ReturnBudget.md).

## 1. One round with an exact stopping test

Use [the first-failure hypotheses](StructuralGuide.md), $M(k)=R(3,k+1)-1$ and $\Delta_k=M(C)-M(C-k)$. Start a round with the remaining labels $A\subseteq P$ of size $a>0$. Choose integers $b\ge1$ and $1\le d\le a$. Work in $G-A$, so earlier labels are again present. Keep a set $Y$ of spent resources, initially empty. A label $i\in A$ can use either of the following in the current graph $W=G-(A\cup Y)$.

* An original bare edge $ix$, spending $x$.
* An original triangle $ixy$ and an actual tip $z$ of $xy$ in $W$, spending $x,y,z$.

Require the endpoint or endpoints to lie in an intrinsic selection of $W$ of size at least $C-d+1$. In particular $z$ is outside that selection, and $iz$ is absent by four-clique exclusion. No endpoint can be in $P$ by independence. For a weaker version one may omit the size requirement, allowing a greedy scan of the bare edges and diamonds alone.

While possible, give such a contact to any label still below $b$ and add its resources to $Y$. No optimum is required. The selection used at each step may change. Stop with $r$ unfinished labels $U$ and remove all finished labels from the active pool for the next round. Keep their assignments. Release all spent resources before the next round, including those of unfinished labels.

If $r>0$, then
$$
 \boxed{\quad \Delta_{\min(r,d)}+1\le a+|Y|\le(1+3b)a-3r .\quad}        \tag{1}
$$

Indeed put $j=\min(r,d)$. Any intrinsic $(C-j+1)$-selection of the final $W$ is large enough for our test. Its union with $U$ exceeds the cap. The blocking original clique uses exactly one label of $U$. For a triangle the selected edge must still have a tip in $W$, or it would be bare there. Either kind of clique would permit another step. Thus $W$ has rank at most $C-j$. If $a+|Y|\le\Delta_j$, the very graph $W$ contradicts smaller-cap comparison. The upper bound counts at most $ba-r$ contacts. Each singleton saves two additional units in that bound. The proof also works when the selection requirement was omitted.

This pays for the **entire current pool**, even though only its unfinished part is returned. Unfinished labels need not be able to use their earlier partial assignments simultaneously with the final test.

## 2. Never getting stuck

For the elementary fallback take $b=2$ and $d=a$. The [uniform merge bound](RainbowContacts.md#1-paying-for-every-subpool) gives $\Delta_r\ge5r-2$ and $\Delta_1\ge4$. Thus
$$
                         8r\le7a+1
$$
when $r>0$. For $a>1$ this makes progress. For $a=1$, a stalled round costs at most four, also impossible. Consequently every label eventually receives both contacts. This version alone uses at most logarithmically many rounds.

In particular there is a simple constructive dichotomy even without selection tests. Each round either supplies the indicated fraction of labels with two disjoint contacts or exposes a specific smaller-cap graph. In this weaker version both alternatives can be found by scanning the original graph and updating deletions.

## 3. Accelerating large rounds

We use only $M(j)=\Omega(j^2/\log j)$, for example by the [triangle-free process lower bound of Fiz Pontiveros, Griffiths and Morris](https://arxiv.org/abs/1302.6279), and $\Delta_j\ge M(j)$ by disjoint union. For fixed $0<\epsilon<1$ take, at sufficiently large $a$,
$$
              b(a)=\lfloor a^{1-\epsilon/2}\rfloor,\qquad
              d(a)=\lceil a^{1-\epsilon/8}\rceil .
$$
Then $M(d(a))>(1+3b(a))a$, since $2-\epsilon/4>2-\epsilon/2$. By (1), $r<d(a)$, hence $r<a^{1-\epsilon/8}$. Each retained contact here is certified at deficit at most $d(a)-1$ with respect to the original cap. The certificate lives in the graph remaining at the moment the contact was picked. Only $o(p)$ labels can even require a tip in $P$ as $p$ grows, since every first-round tip lies outside $P$.

With $\theta=1-\epsilon/8$, the logarithm of the active size contracts by a factor at most $\theta$ in every large round. Stop these rounds below a fixed threshold $N_\epsilon$, then use section 2. This proves the round count. The finite test $M(d)>(1+3b)a$ suffices for any proposed large-round parameters. No asymptotic estimate is needed to check an individual application.

## 4. Enforcing disjoint resources across rounds

Write $a_j$ for the starting sizes of the large rounds and set $t_j=\lfloor a_j^{1-\epsilon}\rfloor$, choosing the threshold large enough that $t_j\ge2$. Enlarge the threshold once more so that
$$
                         \sum_j t_j/b(a_j)\le1/5 .                \tag{2}
$$
Indeed reading backwards, the $l$-th predecessor of the last large size is at least $N_\epsilon^{\theta^{-l}}$. The sum is bounded by $2\sum_{l\ge0} N_\epsilon^{-(\epsilon/2)\theta^{-l}}$, tending to zero by comparison with a geometric series using $\theta^{-l}\ge1+l(\theta^{-1}-1)$.

Use $t_j$ left copies of each label finished in large round $j$. Each copy can choose any of that label's $b(a_j)$ resource sets on the right. Use one right vertex per actual graph vertex, **including earlier labels** when used as tips. Pad singleton sets to size three with private dummy points per occurrence. This preserves the original disjointness restrictions.

For any nonempty subset of left copies let $n_j$ count the different labels represented from round $j$. Every right cover of the incident lists has size $w\ge b(a_j)n_j$ for each $j$, since all those resource sets in that round are disjoint (take one copy per represented label). The total number $u$ of left copies tested satisfies
$$
                  u\le\sum_j t_j n_j\le w\sum_j t_j/b(a_j)\le w/5 .
$$
Thus $w>5(u-1)$. Apply [Haxell's matching theorem, Theorem 1.1 here](https://arxiv.org/pdf/1509.07007#page=2) at uniformity four. A matching covers all left copies. Forgetting dummies gives the claimed simultaneous assignments. Condition (2) is a finite sufficient rule for arbitrary schedules too.

### What is disjoint in the original graph

For each chosen contact using an earlier label as tip, draw an arrow from its root to that tip. On the large rounds the indegree is at most one and arrows go strictly backwards. The underlying graph is a forest, since a cycle would give its earliest vertex two incoming arrows. In particular the many contacts can be split by a bipartition of the roots into two groups. Within either group even a root of one label cannot be a resource of a different label. Contacts of the same label still share that root.

Taking just one contact per large-round label gives directed paths ending at contacts supported entirely outside $P$ or at bare contacts. All paths are disjoint on their labels and on their exterior resources. The bounded tail has its own roundwise guarantee only. Combining the two forest colours with separate groups for each tail round gives a constant number of groups for **all** labels, each label having two options with no collisions inside its group except its own root.

## 5. Exact price of changing the pool

Here is a separate all-subsets formulation that leaves unused labels available as tips. For every $i\in P$ list all singletons and triples in $G-i$ from section 1 with **no** size test. This includes triples containing other labels. For each occurrence choose any one of its resources $x$ and draw $i\to x$. Call the resulting projection $\pi$. For $A\subseteq P$ write $\partial_\pi A$ for its distinct out-neighbours outside $A$, including labels outside $A$.

Let $c(A)$ be the minimum number of additional physical deletions after removing $A$ that allow every intrinsic selection of the remainder to take back $A$. Then
$$
                         c(A)=\min_\pi |\partial_\pi A| .           \tag{3}
$$
Indeed a projected boundary hits every resource set disjoint from $A$ at a root in $A$. Conversely a universal deletion must hit every such set, since a surviving singleton or supported pair is itself an intrinsic selection. Project to the deletion on these sets and to $A$ on the others. The choice may depend on $A$ for equality. Every fixed projection gives valid upper bounds simultaneously.

For nonnegative integer demands $w_i$ write $w(A)=\sum_{i\in A}w_i$. Split each vertex into an arrival and departure node with unit capacity from arrival to departure. Send supply at most $w_i$ from the source directly to the departure of $i$. Projected arcs run from departure to arrival with unbounded capacity. Connect departures outside $P$ to the sink with unbounded capacity. If $v_\pi$ is the maximum flow then
$$
          \min_\pi v_\pi=\min_{A\subseteq P}\big(w(P-A)+c(A)\big).  \tag{4}
$$
A finite cut with source-side departures $A$ pays $w(P-A)$ plus the split arcs of at least $\partial_\pi A$. Taking precisely the forced arrivals on the source side attains this. Now use (3). This is exact but does not claim polynomial minimization over projections.

**First-failure consequence.** For every projection and $w_i=4$ the flow is at least $4p-1$. In fact $|A|+c(A)\ge\Delta_{|A|}+1$ for nonempty $A$, so $c(A)\ge4|A|-1$. A cut of cost at most $4p-2$ would give a smaller-cap reduction immediately by deleting $A$ and its projected boundary. In an integral flow every vertex receives at most one unit through projected arcs, even when it originates other units. Thus at most $p$ units need an intermediate label, and at least $3p-1$ reach distinct exterior points directly. These are projected paths, with no claim of disjointness of unprojected triples.

If the one-unit shortfall occurs, every minimizing set of departures has $|A|+c(A)=\Delta_{|A|}+1=5|A|-1$. The remaining graph has order exactly $M(C-|A|)$ and rank exactly $C-|A|$ by strict growth and smaller-cap comparison. All minimizing sets for that projection have a common label. Indeed $|\partial_\pi A|$ is the coverage function $|A\cup N^+_\pi(A)|$ minus $|A|$, hence submodular. Intersections of minimizers still minimize and the empty set costs $4p$. Even across different projections two deficient sets cannot be disjoint. For disjoint sets their union can be returned by deleting the union of their two boundaries outside the combined pool, giving $c(A\cup B)\le c(A)+c(B)$ in violation of the bound above. This last argument uses the independence of the original pool.

## 6. Why the order of the labels matters

For the graph-only version without size tests take three independent labels $i,j_1,j_2$. Join $i$ to the ends of two disjoint edges. Join $j_s$ to both ends of edge $s$ and give it two private bare neighbours. There are no other edges. With all labels deleted neither edge can be selected as a pair. The two earlier labels can finish first on their private neighbours and then supply distinct tips for $i$. This graph is below first-failure order. It separates the ordered rule from requiring every tip outside the original pool, for the graph-only version.

[Checks](pool_rounds.py) test physical support, failed-round reductions, simultaneous thinning and the projected flow formula. It remains to force a cheap round or exploit the resulting ordered contacts to obtain descent. No conclusion identifies separately selected near-maxima.
