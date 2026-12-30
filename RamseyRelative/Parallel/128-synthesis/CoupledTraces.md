# Deletion robustness and simultaneous slots on the same traces

**Result.** A single family of supported near-maxima gives a transversal test for direct deletion, simultaneous colour classes, and every intermediate combination of deletion and recovery. The actual triangle witnesses matter even when they lie outside the selection. Sections 3–5 give a packing bound, an exact min–max result for connected supports on a tree, and a criterion reducing the colour constraints to two ordinary deletion tests. Section 6 shows what a first failure must preserve when any subset of already obtained colours is withdrawn.

This continues [Boundary gain](BoundaryGain.md). Throughout, a deletion can meet either side of the boundary. These are paper results with [finite checks](coupled_traces.py). They do not settle the unrestricted comparison.

## 1. Exact completion after a deletion

Let $G$ be a finite simple $K_4$-free graph at safe cap $C$, open a set $P$ of size $p$ touching a mark, and put $H=G-P$, partitioned into $W,R$. A safe set avoids bare edges and triangles. Fix $Y\subseteq V(H)$ and write $H_Y=H-Y$. A set safe in $H_Y$ is safe in $H$. The reverse can fail even on surviving points.

Use the original list of inclusion-maximal safe $S\subseteq R$ in $H$. For $B\subseteq W-Y$ safe in $H_Y$, start with the [crossing requirements](BoundaryGain.md#2-a-hall-certificate-for-all-deficits) on $S$ from $H$. These are the intersections with $S$ of forbidden sets in $B\cup S$ meeting both sides. Add the following requirements.

* Require $\{y\}$ for every $y\in Y\cap S$.
* For every edge of $H[B\cup S]$ with surviving ends whose nonempty set of common neighbours in **all of $H$** lies in $Y$, require its intersection with $S$. An empty intersection would already have excluded $B$.

Write $\tau_Y(B,S)$ for minimum hitting size. Then
$$
 s(H_Y)=\max_{B,S}\bigl(|B|+|S|-\tau_Y(B,S)\bigr).                  \tag{1}
$$
Indeed extend the outside part of any surviving selection to a maximal $S$ in $H$, ignoring $B$ while extending. The omitted points meet every requirement. Conversely removing a hitting set leaves a compatible selection since all new forbidden edges have been accounted for and no new triangle appears. The list of $S$ is fixed, while the maximizing pair may change completely.

The singleton rule alone, with $B$ also tested in the frozen graph, gives the frozen rank exactly. For instance deleting one point of a triangle leaves its opposite pair frozen-safe but intrinsically bare. The distinction also matters for a pair wholly inside $S$.

## 2. One family for all deletion budgets

Fix a depth $1\le b\le C$. For each $H$-safe $T$ of size greater than $C-b$ set
$$
                    r(T)=|T|-(C-b)\in[1,b].
$$
For every edge inside $T$ choose one actual common neighbour in $H$. A record consists of $T$ and these choices, with support $U$ the union of $T$ and the chosen witnesses. All choices are included. Shared witnesses are counted only once. The record survives exactly when $Y\cap U=\varnothing$. In particular $T$ survives in $H_Y$ exactly when **some** record for it survives. This is the support form of (1). Hitting an arbitrarily chosen record per $T$ would not suffice.

For $0\le k\le b$, assign labels $1,\ldots,k$ to some vertices, at most one per vertex, with the union of labelled points independent in $H$. Unlabelled points are allowed. One may restrict to a prescribed independent row $I$ or search all independent rows. A record requires at least $r(T)$ distinct labels on $T$ itself. Witnesses outside $T$ help the deletion side only.

Call a family of records incompatible if no one assignment satisfies them all. Form a hypergraph $\mathcal C_k$ on $V(H)$ with edges the unions of supports of inclusion-minimal incompatible families. One can drop duplicate and nonminimal edges. A single record with $r(T)>k$ is already incompatible. For $k=0$ all records are individually incompatible. The empty family of constraints is feasible.

**Exact deletion and recovery theorem.** The least deletion size admitting a simultaneous assignment to all surviving records is
$$
                             z_k=\tau(\mathcal C_k).                 \tag{2}
$$
An untouched obstruction remains incompatible. Conversely any failure after deletion contains a minimal incompatible surviving family. Its support union was missed. Independence remains the same on surviving labels because adjacency is induced, and labels on deleted points can be dropped. This proof lets the final assignment depend on the deletion.

With $d=b-k$ and $M(c)=R(3,c+1)-1$, $M(0)=0$, define
$$
                  B_k=\Delta_{b-k}(C)+M(k)-k-p,
 \qquad \Delta_j(C)=M(C)-M(C-j).
$$
In a minimum-marked first failure,
$$
                   \boxed{z_k\ge B_k+1\qquad(0\le k\le b).}          \tag{3}
$$
Indeed delete a transversal and reserve $k$ independent labels in one triangle-free graph of order $M(k)$ and independence number $k$. Install its other vertices as sites, each contacting precisely the classes of its adjacent labels. Empty classes cause no problem. All new edges are bare by independence of the union and disjointness across adjacent sites. For a safe exterior selection $T$ using $q(T)$ distinct labels, a compatible selection of sites can take at most $k-q(T)$ sites, since the $q(T)$ labels may be added to it in the auxiliary graph. Hence
$$
                     |T|+k-q(T)\le C-b+k=C-d.
$$
This also holds automatically below the recorded levels. Thus the output has order $M(C)+1-p-z_k+M(k)-k$ at cap $C-d$. If $z_k\le B_k$, smaller-cap comparison gives a contradiction for $d>0$. For $d=0$ restrict any excess order and use strict mark loss at the original cap.

At $k=0$ this is exactly a single deletion defeating **every** near-maximum, with budget $\Delta_b-p$. At $k=b$ it is simultaneous slot recovery, allowing the excess site count to pay for deletion. Intermediate $k$ spend some capacity on smaller-cap comparison and some on sites. The same records serve all $k$. The numbers $z_k$ are nonincreasing, though the budgets need not be. The criterion is exact for these label requirements, which can be stronger than the requirements of a particular auxiliary graph.

## 3. Packing versus one cross-boundary transversal

Write $n=|V(H)|$ and $l=C-b+1$. Give a finite tree nodes carrying bags $D_v\subseteq V(H)$ of size at most $w$. Suppose for every edge $E$ of $\mathcal C_k$ the nodes whose bags meet $E$ form a nonempty connected subtree $T_E$. The bags can mix $W$ and $R$. They need not be a tree decomposition of $H$. For instance, arrange all points once in a linear order and group consecutive points into bags, checking that no support skips an intermediate bag. The condition is on the obstructions, not just their separate constituent selections.

**Packing theorem.** There exist $m$ pairwise node-disjoint $T_E$ and $m$ nodes meeting every $T_E$. Their bags give one deletion of cost at most $wm$. If the bags cover $V(H)$, then
$$
             m\le\nu(\mathcal C_k)\le\lfloor n/l\rfloor,\qquad
             \boxed{z_k\le w\nu(\mathcal C_k)\le w\lfloor n/l\rfloor.}       \tag{4}
$$
Here $\nu$ denotes maximum disjoint edge packing. For the first inequality, intersecting supports share a node in a covering system. Each support contains at least one near-maximum, giving the second inequality.

Root the tree. Choose a remaining subtree whose nearest node to the root is deepest, record this subtree and mark that node. Every remaining subtree intersecting the chosen one contains the marked node, since their nearest nodes are both ancestors of an intersection point. Discard all subtrees hit and repeat. The recorded subtrees are disjoint, and the marked nodes hit all subtrees. Thus either the bags pay within $B_k$ or there are more than $B_k/w$ disjoint subtree witnesses. Under coverage these are disjoint obstruction supports in the actual graph. With singleton bags partitioning the ground set this proves the exact equality $z_k=\nu(\mathcal C_k)$.

A useful sufficient condition avoids listing the minimal families. Require the nodes meeting each individual record support to be connected and nonempty, and cover every point. For a fixed independent row, any minimal incompatible family is connected by shared eligible contact points between its records. Otherwise assignments on the separate parts combine. For variable rows, also join records when their eligible contact points are adjacent. Again separated parts combine. Thus in the variable case it suffices additionally to put both ends of each potential contact conflict in some common bag. These conditions imply the subtree condition on the support unions. At $k=0$ only individual records matter.

The bound is conditional. Arbitrary safe selections can be disconnected even in a graph of small treewidth. One cannot insert the treewidth of the ambient graph in (4) without a support argument.

## 4. A packing bound without a tree

For any nonempty obstruction family use nonnegative weights on its distinct minimal supports, with total weight through each point at most one. Let $\nu^*$ be the largest total weight, $f$ the largest number of supports through one point, and $H_f=\sum_{i=1}^f1/i$. Then
$$
                 \nu^*\le z_k\le H_f\nu^*\le H_f n/l.            \tag{5}
$$
The lower bound counts through a transversal. For the upper bound repeatedly delete a point meeting the largest number $j$ of unhit supports, charging each newly hit support $1/j$. The total charge is the deletion cost. At any point with $i$ remaining incident supports, the next charge there is at most $1/i$ per support. Ordering ties arbitrarily bounds all charges there by $H_f$. Hence dividing the charges by $H_f$ gives a feasible fractional packing. Summing point capacities proves the last inequality. In particular the algorithm either gives a paid deletion with the remaining slots, or exhibits a fractional packing of weight greater than $B_k/H_f$. This is an unconditional bound, but the harmonic loss may be large.

Both packing arguments apply again after any preliminary deletion $Y_0$. Keep just supports disjoint from it, use the remaining ground set and subtract $|Y_0|$ from the budget. This works because all witness choices were retained. One cannot instead require the same optimizing selection to survive each deletion.

**A packing that retains the deficit of a large selection.** Ordinary disjoint supports can give an arbitrarily weak lower bound, even fractionally (see §7). For a record $A$ on $T$ put $c_A(v)=1$ for $v\in T$. At a chosen witness $v$ put $c_A(v)$ equal to the minimum vertex cover size of the edges of $T$ assigned to it. Put zero elsewhere. The two roles are disjoint since $T$ contains no triangle.

After deleting $Y$ we can keep a safe subset of $T$ of size at least
$$
                          |T|-\sum_{v\in Y} c_A(v).
$$
Remove deleted points and the indicated covers for deleted witnesses. Every retained edge still has its chosen witness. Consequently every feasible $Y$ for $k$ labels must satisfy
$$
                \sum_{v\in Y} c_A(v)\ge (r(T)-k)_+.
$$
For a fixed assignment replace $k$ on the right by the number of colours used on $T$, since the surviving subset has no more. Thus any nonnegative record weights $x_A$ with $\sum_A x_A c_A(v)\le1$ at each point give the lower bound $z_k\ge\sum_A x_A(r(T_A)-k)_+$. In the fixed-assignment version use the least deletion cost for that assignment on the left. One may include record unions from (5) in the same packing with unit demand and unit cost on each point of the union. These certificates constrain the same deletion.

For triangle-free $H$ the direct case $k=0$ has an exact integer description on inclusion-maximal independent sets alone. Require $|Y\cap T|\ge r(T)$ at each such set of positive demand. This suffices because every surviving selection extends to an original maximal one. Dropping witness costs in a graph with triangles would invalidate even the lower bound. A single deleted witness can disable many edges at once.

### Exact compression on maximal selections

For a fixed assignment, take only inclusion-maximal safe $T$ in $H$ with $r(T)>0$. Build a graph $Q_T(Y)$ on $T-Y$ plus one auxiliary vertex for each colour. Add the newly bare edges within $T-Y$ and join every labelled point to its colour vertex. Define
$$
              F_T(Y)=|T\cap Y|+\tau_{\rm vc}(Q_T(Y)),
$$
where $\tau_{\rm vc}$ is minimum vertex cover. Then a deletion succeeds for this assignment **exactly** when $F_T(Y)\ge r(T)$ for every such $T$.

In fact the ordinary points of a cover are additional omissions needed to leave a safe set. Every colour still represented must pay one auxiliary vertex. Conversely any safe subset $U\subseteq T-Y$ gives a cover by omitting the rest and paying the represented colours. Thus $F_T(Y)=|T|-\max_U(|U|-q(U))$. Every surviving selection extends to a maximal $T$ in the original graph, so this covers all levels. One can search over assignments outside this test. Choosing a separate assignment at each $T$ would lose the equivalence.

**Greedy deletion for a triangle-free exterior.** Here $F_T(Y)=|T\cap Y|+q(T-Y)$. Every marginal gain is zero or one. A point in $T$ gives one unless it is the last surviving representative of its colour in $T$. Gains therefore decrease under larger deletions. Truncating each $F_T$ at $r(T)$ preserves this property. Greedily delete a point making the largest increase in the sum of the truncated scores. If the initial total unmet demand is $D_0>0$ and the optimum cost for this assignment is $z$, the result costs at most $H_{D_0}z$. Indeed at remaining demand $D$ the $z$ optimal points together finish the job, so their current individual gains sum to at least $D$. Charge the next step at most $z/D$ per unit it removes and sum. Zero initial demand needs no deletion. This rule chooses one cross-boundary deletion, and in the direct case it tests all maximal traces without choosing a row.

The marginal argument need not extend to witnesses. Take a diamond consisting of two triangles with common edge $uv$, and the maximal safe pair $T=\{u,v\}$. With no colours either tip alone gives zero gain for $T$, while deleting both gives one. The exact vertex-cover test and the supported-record bounds remain valid.

## 5. When the colour constraints reduce to two ordinary transversals

Fix an independent row $I$. Suppose its points admit an order in which every near-maximum trace $T\cap I$ is an interval, allowing the empty interval. For $k>0$, colour the row cyclically in this order. Each record sees exactly $\min(k,|T\cap I|)$ colours, which is the most any assignment on $I$ can give it. Surviving records contain no deleted points, so this simultaneous optimum is unchanged by arbitrary deletions. Consequently $z_k$ for this row is precisely the least cost of **one** $Y$ satisfying both
$$
 \begin{aligned}
  s(H_Y)&\le C-b+k,\\
  \max\{|T|:T\subseteq V(H_Y)-I,\ T\text{ safe in }H_Y\}&\le C-b.
 \end{aligned}                                                     \tag{6}
$$
Indeed the two possible shortfalls are $r(T)>k$ and $|T\cap I|<r(T)$. In the latter case $T-I$ is safe in $H_Y$ and exceeds $C-b$. The converse follows by taking the oversized row-avoiding selection itself. Keep witnesses in $H_Y$ for the second maximum, even witnesses belonging to the row. At $k=0$ the first inequality suffices.

Thus for this class it suffices to hit the supported $(C-b+k+1)$-sets and the supported row-avoiding $(C-b+1)$-sets simultaneously. Larger selections contain such subsets. This gives a smaller packing problem for (4) or (5). At $k=b$ with no deletion, simply losing at least $b-h$ on forbidding the row, where $h=C-s(H)$, suffices. No testing of additional deficit levels is needed under the interval hypothesis.

More generally it suffices that the incidence matrix of the row traces is totally unimodular. Here this means every square minor is $0,1$ or $-1$. For any $k>1$ and remaining point set, write $A$ for the restricted matrix and $m=A\mathbf1$. Choose one colour class by solving
$$
       0\le x\le1,\qquad
       \lfloor m/k\rfloor\le Ax\le\lceil m/k\rceil .
$$
The uniform vector $1/k$ is feasible. A vertex is integral by Cramer's rule, since negating and duplicating rows and appending signed unit rows preserve the minor condition by expansion. Give the points with $x=1$ the next colour and recurse on the others with $k-1$. Rows of size at least $k$ receive a point and retain at least $k-1$ points. Smaller rows receive at most one, so none ever repeats a colour while it is smaller than the number of colours remaining. The last colour takes all remaining points. This proves simultaneous attainment of $\min(k,|T\cap I|)$, hence (6). The condition is sufficient only.

## 6. Critical traces under withdrawal of colours

Suppose $Y$ and a valid $k$-label assignment have been found, even if $|Y|>B_k$. For any set $D$ of $j$ colours to withdraw, collect the supports disjoint from $Y$ whose selections have **fewer** than $r(T)$ colours after that withdrawal. Denote this family by $\mathcal F_D$. Its transversal number is exactly the least further deletion permitting the retained assignment unchanged. Indeed a surviving record keeps all its selected points. Its label count cannot change through a deletion that leaves its support untouched.

Thus in a first failure
$$
                 |Y|+\tau(\mathcal F_D)\ge z_{k-j}\ge B_{k-j}+1.   \tag{7}
$$
This applies simultaneously to every $D$ for the same initial assignment. For a single colour the family consists precisely of the tight surviving records with $q(T)=r(T)$ using that colour. No loose record matters. The minimum of the left side of (7) over all feasible $Y$ and assignments equals $z_{k-j}$, since an optimal $(k-j)$-assignment can leave the withdrawn labels empty from the start.

There are useful consequences even when $\mathcal F_D$ is large. The union of the withdrawn classes hits every member, so averaging (7) over $j$-subsets gives, for $1\le j\le k$,
$$
 \boxed{\frac jk\,|I_{\rm used}|\ge B_{k-j}+1-|Y|,}                \tag{8}
$$
where $I_{\rm used}$ is the set of surviving labelled points. In particular the right side cannot exceed $jC/k$. More sharply, after **any** further deletion of at most $B_{k-j}-|Y|$ points some deficient record for this withdrawal must survive with all its witnesses. When $j=k$ these are exactly all surviving near-maxima. Equations (4) and (5) apply to each withdrawal family, and permit points outside the withdrawn classes to pay for several requirements at once.

This yields a direct coupling with the Hall test. A successful row assignment that is too expensive to install at its current site count must either support the required critical families after every withdrawal, or give a cheaper mixed repair by hitting just the newly deficient traces. The hitting set is chosen jointly over the traces, never separately per outside state.

## 7. Regression on the sharp boundary family

Use the [connected family](BoundaryGain.md#3-a-family-with-only-boundary-gain) with $b$ blocks of width $t$. Open all $p=b$ marked sites, giving the triangle-free $H$ at $C=b(t+2)$. Assign one colour to each block row $X_i$. Every selection contributing $t+2$ in a block uses its colour, and other blocks contribute at most $t+1$ if they miss theirs. Thus all records pass for $k=b$.

Withdraw any $j$ colours. In each withdrawn block delete **both** $a_0\in W$ and $v_0\in R$. Its rank becomes $t+1$. Indeed replace $y$ by $z$ whenever needed. The [boundary assignment](BoundaryGain.md#3-a-family-with-only-boundary-gain) now has just $v_1,\ldots,v_{t-1},z$ and the single colour resource, as $a_0$ is gone. The remaining $v$ points, $z$ and $x_t$ attain the bound. Either endpoint alone leaves rank $t+2$, using all $v$ points with $z,x_t$ or replacing $v_0$ by $a_0$ in that maximum. Both choices avoid $y$, so they combine with maxima elsewhere. Consequently these $2j$ points form an inclusion-minimal cross-boundary transversal for the retained assignment. Omitting any one restores a withdrawn block to full size and violates the retained count by one.

The cost fits
$$
             B_{b-j}=\Delta_j+M(b-j)-(b-j)-b\ge 3j
$$
by disjoint edges and the [four-point step](../111-synthesis/Bridge.md#2-global-constructions-and-reusable-outputs) since $C-j\ge3$. At $j=b$ this is one affordable deletion defeating all near-maxima without any slots. For arbitrarily large widths, [no deletion confined to the old sites and $W$ pays](BoundaryGain.md#4-ruling-out-the-direct-price-and-all-nested-deletions). The crossing set here need not be minimum. In fact every full block maximum contains $z$, since without $z$ a maximum using $y$ could use neither $v_0$ nor $v_1$ and the original block argument excludes full size. Deleting $z$ in each withdrawn block also works.

**Exact costs and a packing gap.** In fact for all $0\le j\le b$,
$$
                       z_{b-j}=\tau(\mathcal F_D)=j
                       \qquad (|D|=j).
$$
The $z$ deletions give the upper bound. For the lower bound a full exterior maximum is independent, so deleting fewer than $j$ points leaves more than $C-j$ points of it. No reassignment of $b-j$ labels suffices. This is exactly the one-record weighted certificate of §4.

Yet $n=b(3t+2)$ and every obstruction support has size at least $l=b(t+1)+1$. Even a fractional packing with unit demands has total weight at most $n/l<3$, and an integral disjoint packing has size at most two. At $j=b$ the ratio between deletion cost and ordinary fractional packing is unbounded. Thus a universal constant-factor converse to unit-demand packing fails on connected fully sharp inputs. Keeping the deficit of a single maximum closes this entire gap here. The affordable deletions exclude these graphs from first failure.

**Scope.** The unrestricted package gives the exact obstruction family and a fractional packing bound. The integral min–max equality needs a support structure, and the two-test reduction needs a simultaneous colouring property. I do not prove either property in every minimum-marked first failure, nor that the surviving packings contradict one another.

**Checks.** Run [coupled_traces.py](coupled_traces.py) with assertions enabled and [boundary_gain.py](boundary_gain.py) alongside it. The script tests 36,177 completions, 10,560 record cost bounds, 8,000 obstruction tests and 12,896 augmented vertex-cover tests on labelled four-vertex $K_4$-free graphs. It checks withdrawals in blocks of widths three through seven. The general statements are separate from these finite computations.
