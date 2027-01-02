# Compressing only some anchor groups

The width test in [PaidTemplates §4](PaidTemplates.md) deletes all contacts. Large groups can make that expensive. We can instead remove **any subfamily**, recover most of its points with rows, and build a smaller Ramsey template on the remaining groups. The rank payment depends on which components are active together on one exterior selection. There is an exact transversal test for the last copy in each component.

This combines [HubForests](HubForests.md) and [CoverAnchors](CoverAnchors.md). We assume full group credit, which is a sufficient hypothesis for the anchor construction and need not follow from the cap of an arbitrary installation.

## 1. The comparison across depths

Let $H$ be four-clique-free of order $N$ with disjoint nonempty groups $D_1,\ldots,D_t$ whose union is independent. Safety excludes bare edges and triangles. Assume $t\le c$ and for every intrinsically safe $S$ of $H$
$$
               |S|+\#\{i:S\cap D_i=\varnothing\}\le c.            \tag{1}
$$
The full completion has order $N+M(t)-t$ at cap $c$, where $M(t)$ is triangle-free Ramsey order and $M(0)=0$. Use a triangle-free extremizer with $t$ independent anchors, replacing each anchor by its group for purposes of contacts to nonanchors. The sites are the nonanchors. A site selection avoids anchors of all hit groups and so has size at most the number of misses. Adjacent sites have disjoint rows and all new edges are bare.

Take any $h$ groups indexed by $J$, $1\le h\le t$. Put $D_J=\bigcup_{i\in J}D_i$. Also pay any common deletion $Y$ outside the whole group union. Suppose the procedure below replaces $D_J$ by $|D_J|-k$ vertices, retaining full credit for the remaining groups at cap $c-h$. Then with the smaller template the new order is
$$
              N-|Y|-k+M(t-h)-(t-h).                              \tag{2}
$$
Writing $\Delta_h(z)=M(z)-M(z-h)$, its excess over the Ramsey order at its own cap improves on that of the full completion by
$$
                 \Delta_h(c)-\Delta_h(t)+h-|Y|-k.                \tag{3}
$$
No jump monotonicity is used. If the full order is $M(c)+e$ with $e>0$, a smaller-cap contradiction follows already for $|Y|+k<e+\Delta_h(c)-\Delta_h(t)+h$, assuming comparison at $c-h$. This is also a dominance test before trying to prove existence of the full completion.

## 2. An exact test for the component copies

Work on $B=H-(D_J\cup Y)$. For $T\subseteq B$ safe with tests frozen in $H$, let $A_i(T)$ consist of points of $D_i$ individually insertible into $T$ in $H$, for $i\in J$. They all insert simultaneously, even across groups. Set $a_i=|A_i(T)|$, let $m(T)$ count missed groups outside $J$, and put
$$
 \sigma(T)=c-h-|T|-m(T)-\sum_{i\in J}(a_i-1)_+ \ \ge 0.            \tag{4}
$$
Indeed apply (1) after inserting all available labels, including the missing-group cost when $a_i=0$.

In each removed group take any forest on its labels, counting isolates. For each edge choose one row in $B$ disjoint from the retained groups. It must be safe in $H$ and passing it must allow **both** endpoints to return in $H$. Passing means missing every row isolate and containing no row edge. Check this on frozen-safe $T$. It suffices to check individual blockers at either endpoint by heredity. One sufficient row is the union of their neighbourhoods in $B$ when there is no edge between these neighbourhoods. Original bare contacts then stay isolated and every triangle blocker in $B$ is represented.

Install one site per forest edge seeing its row. For each tree choose a root label and optionally install one more site seeing precisely that label's neighbourhood in $B$. An original bare singleton in this neighbourhood is isolated and every original opposite pair contained in $B$ remains a row edge. Thus a passing root site certifies its label. All sites here are mutually nonadjacent. No new four-clique appears, since every row is triangle-free. No bare edge of $H$ acquires support, since each row is safe there. Every selected exterior is frozen-safe in $H$, even if sites restore tips lost in passing to $B$.

Let $\mathcal R$ be the set of roots and $K\subseteq\mathcal R$ those whose sites are omitted. There are exactly $|D_J|-|K|$ installed sites. For a frozen-safe $T$ put

* $b_i(T)$ equal to the number of components on $A_i(T)$ using just passing forest edges in group $i$, counting isolated available labels and using zero for the empty graph,
* $P(T)$ equal to the roots whose rows pass, whether installed or not,
* $g(T)=\#\{i\in J:a_i>0\}$.

The number of passing forest sites is $\sum_i(a_i-b_i)$. Each passing root belongs to a different active component. For $T$ intrinsically safe with the installed sites supplying tips, all passing sites can be selected at once. Consequently the remaining full-credit condition at $c-h$ holds **if and only if** every such $T$ satisfies
$$
 |K\cap P(T)|\ \ge\
 d(T):=\left[g(T)-\sigma(T)-\left(\sum_i b_i(T)-|P(T)|\right)\right]_+ .       \tag{5}
$$
This follows by adding the site count to $|T|+m(T)$ in (4). The later Ramsey template contributes no exterior support, so this credit suffices for (2). The equivalence concerns the credit condition, not the necessity of that condition for the final template cap.

**Exact installed cap.** For a particular smaller template replace $m(T)$ in (4) by the independence number of its sites having no neighbour in $T$. This only increases the slack. With that substitution (5) is equivalent to the actual cap bound: those independent sites can be taken alongside all passing forest and root sites, since there are no edges between installations. This uses just one template, fixed before seeing $T$.

**Removing the dependence on $K$.** First freeze exterior tests in the installation with all root sites present. For each frozen-safe $T$ there, either (5) must hold or some edge in $T$ must lose all support. For each edge having only root sites as tips, record its nonempty root list. The exact second option is that $K$ contains the entire list of at least one such edge of $T$. There is no other way to lose a previously safe selection by removing root sites. Thus (5) with this disjunction is a fixed finite optimization in $K$. In particular one cannot charge incompatible exterior choices as simultaneous. Dropping the second option gives an ordinary multicover sufficient test.

## 3. Consequences at first-failure order

Taking $K=\mathcal R$ always works. For each group one may therefore use a spanning forest of the graph of feasible pairs, at cost its component count $\kappa_i(Y)$. In a proposed strict full completion at a least failure the smaller-cap tests would force, for **every** common $Y$ and every depth,
$$
 |Y|+\sum_{i=1}^h\kappa_{(i)}(Y)
 \ \ge\ e+\Delta_h(c)-\Delta_h(t)+h,                              \tag{6}
$$
where the counts are sorted increasingly. Here use pair rows avoiding the entire group union, tested against frozen-safe subsets outside that union, with the additional requirement that they still certify returns when retained labels are present. This last requirement holds automatically for such rows since the group union is independent. Alternatively use just the sufficient neighbourhood rule above. The same pair graph then works regardless of which other groups are collapsed.

For $h=t$, $c-t\ge t$ and $c-t\ge3$, the [ordinary merge](../111-synthesis/Bridge.md) gives $\Delta_t(c)\ge M(t)+t+1$. Hence even a common deletion plus **two components per group on average** already suffices to dominate, regardless of the number of contacts in those components. For $h=1$ a connected group suffices whenever $\Delta_1(c)\ge\Delta_1(t)$ and $Y$ is empty. Intermediate depths need only their actual jumps.

There is a stricter simultaneous screen. For $h=t$, $Y=\varnothing$ in the same merge range, choose any forests and roots. For **every** set of at most $2t+1$ omitted roots, there must be one surviving exterior $T$ with
$$
            |K\cap P(T)|+\sigma(T)+\sum_i b_i(T)-|P(T)|<g(T).     \tag{7}
$$
Otherwise (2) proves the smaller-cap contradiction. All support lists of this witness survive the omission. Since every term on the left is nonnegative, $\sigma(T)<t$. At $h=1$ the corresponding violation requires zero slack, one active group and a passing root in every active component, none omitted. This need not be witnessed by the same selection for different $K$.

### A range where even the entire width is affordable

There is also a restriction on the cap at which the expensive case can matter. Use the score of [AnchorDominance §3](AnchorDominance.md#3-a-uniform-exclusion-at-record-caps),
$$
             f(z)=M(z)/z-64\log^3 z \qquad(z\ge1).
$$
There is an absolute constant $K_0$ such that for sufficiently large $c$, if $K_0\log c\le t\le c/2$ and $f(c)\ge\max(f(t),f(c-t))$, then
$$
                        M(c)-M(c-t)-M(t)>c.                      \tag{8}
$$
Indeed let $M(c)\ge b c^2/\log c$ for a fixed $b>0$ by [classical Ramsey growth](RankLoss.md). For $t\le c/\log^2 c$ the score comparison gives $\Delta_t(c)\ge tM(c)/c$. Since $M(t)=O(t^2)$, the gap is at least $bt c/(2\log c)$ eventually. Take $K_0>2/b$. For larger $t$ the two comparisons give a gap at least
$$
       64t(\log^3 c-\log^3 t)\ge64t\log^2 c\log(c/t)>c .
$$
This proves (8). In particular this applies at all sufficiently large running records of $f$, of which there are $\Omega(N_0/\log N_0)$ through $N_0$ by the count there.

The independent union has at most $c$ points. Thus at these caps deleting it dominates even without compression. This conclusion extends to **any** triangle-free template of independence $t$ with all contacts in a common independent set, whether or not (1) holds. Indeed the order gain is at most $M(t)$, and after deleting the contacts the exterior has cap at most $c-t$ by adjoining a maximum independent site set in the proposed output. For the anchor completion itself at $t>c/2$, the ordinary merge gives gap at least $c-t+1$ when $c>t$ and $t\ge3$, sufficient because the gain is only $M(t)-t$. At $c=t$ the same conclusion follows from $|D_J|\le t$ for the entire family. There is no reason currently that the least failing cap must be a score record.

## 4. What the selector obstruction actually needs

**Why recompute support?** Use the single group $\{x,y\}$ with edges $xa,xb,ab,aq,qy$, cap three and isolated roots in the forest. On the exterior $\{a,b,q\}$ the pair $b,q$ forces omission of $x$. With frozen tests the pair $a,b$ also forces omission of $y$. In fact omitting $x$ makes $ab$ bare, and the remaining path $b,a,q,y$ has rank two. The exact charge is one.

For arbitrary $w\ge2$ take one independent group $D=\{d_1,\ldots,d_w\}$. For each pair $i<j$ make a private edge $a_{ij}b_{ij}$, joining its first end to $d_i$ and second to $d_j$. Put $f=\binom w2$. For any $1\le r\le w$, add a private leaf to each $d_i$ with $i>r$. Use the triangle-free graph so obtained. Take $c=f+w-r+1$.

Selecting $k$ labels costs at least $\binom k2$ private edges' contributions and one leaf per selected label above $r$. This proves (1) with $t=1$, and equality is attained with any one of the first $r$ labels. The pair graph is empty for every $r$. A row certifying two labels would have to contain both ends of their private edge as isolates, by testing each singleton. Hence the forest-only price is always $w$.

The exact omission price in (5) is **$r$**. Each of the first $r$ labels can be the unique available one on a full exterior of size $c-1$. Choose all leaves and orient each incident private edge away from the designated label. All other labels are blocked, so that particular root must be omitted. Conversely keeping all last $w-r$ roots costs at most the number of missing leaves, already paid by the exterior deficit at $c-1$. Thus the price varies from one to the entire width on the very same pattern of pair incompatibilities.

The robust modules of [PaidTemplates §3](PaidTemplates.md) exhibit the expensive end even after the owner has been opened. For a prescribed index, take maxima through its designated endpoints in all incident copies and arbitrary maxima elsewhere. The other indices are blocked by the selected endpoints. Each such maximum of the exterior forces its root omission. No pair row is possible because the two opposite endpoints of the defining edge must be isolated contacts for the two labels. These modules are controls below comparison order.

The [checks](anchor_compression.py) verify the exact credit formula with recomputed tips, a case in which the support disjunction saves an omission, and the selector prices. The unresolved issue is whether an actual least failure can sustain (7) for every root choice together with the intermediate prices. The argument excludes a class of proposed recoveries, not a first failure itself.
