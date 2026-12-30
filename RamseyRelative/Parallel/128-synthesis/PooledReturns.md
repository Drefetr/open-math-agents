# Pooling returns at the full refinement price

**Main result.** For an independent pool the relevant count is the transversal number of a hypergraph on the pivots, conditional on the missing colours. Separate groups are unnecessary. A second transversal, on actual exterior vertices, prices a common deletion. The two transversals have different roles.

At the exact Ramsey opening price there are connected examples with the following properties for unbounded label counts.

* Every pair **in the pool** resists every independent row, with a common surviving maximum.
* Pooling gives strict mark descent. Opening the same pool alone drops no rank.
* No permanent grouping of these pivots into the required number of labels passes the individual return test, even after changing the rows and restricting to the relevant deficits.

A second family resists even the pooled test throughout its designated pool. Both families have paid deletions elsewhere. The examples distinguish the local hypotheses from the global zero-label case, where the pair condition holds throughout the graph. This continues [Depth refinement](DepthRefinement.md). All unbounded statements are paper arguments with [local checks](pooled_returns.py).

## 1. Counting available returns

Use a state of [§1 of Depth refinement](DepthRefinement.md#1-moving-on-the-full-surface) on a finite simple $K_4$-free exterior $F$. The old labels lie on an independent set $I$, with $q(T)$ labels represented in a safe selection $T$ and $d(T)=l-|T|+q(T)\ge0$. Safety means containing no bare edge and no triangle. Choose independent unlabelled pivots $X$, $r=|X|$, and put $H=F-X$. Choose $j$ disjoint new rows $U_i$ in $H$ disjoint from $I$, with their union together with $I$ independent. Allow a common further deletion $Y\subseteq V(H)$. All rows restrict to survivors.

For a selection $T$ safe in $H-Y$ let
$$
 A(T)=\{x\in X:T\cup\{x\}\text{ is safe in }F\},\qquad
 B(T)=X-A(T).
$$
The return test uses the old witnesses in $F$. No forbidden set contains two pivots, so $T\cup A(T)$ is safe in $F$ and $|A(T)|\le d(T)$. Let $D(T)$ be the set of missing new labels. The proposed sufficient criterion is
$$
                   |A(T)|\ge |D(T)|\qquad(d(T)<j).                \tag{1}
$$
Indeed it gives $d(T)+q_{\rm new}(T)\ge j$, the exact refinement inequality. Keeping the deficit filter matters. Failure of (1) alone does not imply failure of the actual refinement.

For each nonempty $D\subseteq[j]$, consider only surviving selections of deficit below $j$ avoiding all rows indexed by $D$. If there are any, call $Z\subseteq X$ a conflict for $D$ if none of these selections blocks every member of $Z$. Let $\mathcal K_D$ consist of the minimal conflicts. Then
$$
       \boxed{\tau(\mathcal K_D)=\min_{T:D\subseteq D(T),\ d(T)<j}|A(T)|.}   \tag{2}
$$
In fact a subset of $X$ contains no conflict exactly when it lies inside a single $B(T)$, and the complement of such a subset meets every conflict. This also covers $\mathcal K_D=\varnothing$, when some selection blocks the whole pool. Skip an empty selection family. Consequently (1) is equivalent to $\tau(\mathcal K_D)\ge |D|$ for every tested $D$.

For a sufficient test any collection of proved conflicts works. One can use conflicts proved for smaller missing sets as well, since missing more colours only removes selections. In particular, if each colour has a collection of conflicts, it suffices that the union for any $D$ has transversal number at least $|D|$. A matching of disjoint conflicts is sufficient but can seriously underestimate that number.

## 2. Pricing the exterior deletion and the surviving obstruction

Each blocked $x$ requires a bare neighbour in $T$ or two points of $T$ forming a triangle with $x$ in $F$. To disprove simultaneous blockage it suffices to rule out safe unions of these blockers, with the witnesses for surviving edges now taken in $H-Y$. In particular a witness deleted together with the pool cannot support an exterior edge.

For an exact price for (1), before deleting $Y$ collect every $H$-safe $T$ with $d(T)<j$ and $|A(T)|<|D(T)|$. For each one attach one actual common neighbour in $H$ per selected edge, in all possible ways. Let $\mathcal L$ be the family of resulting supports, including $T$ itself. Then $\tau(\mathcal L)$ is the minimum further cost for this pooled criterion. An unhit support gives a surviving violation and every surviving violation retains some support. This transversal is on $V(H)$, whereas (2) is on $X$.

There is also a local sufficient cover. For each nonempty $D$, choose $r-|D|+1$ distinct pivots and one blocker per chosen pivot avoiding the rows in $D$. Retain only safe unions in $H$ and attach all witness choices for every edge in the union. A common cover of all these supports suffices, since any failure for $D$ blocks at least that many pivots. One may prune unions that cannot extend to deficit below $j$ avoiding $D$. Here take $r\ge j$, as in the applications.

In a minimum-marked first failure suppose the largest proper full-cap index at excess one is zero, as in [§5 of Depth refinement](DepthRefinement.md#5-what-a-zero-label-maximum-would-force). Start directly with $F=G$, $l=C$, and no labels. Every vertex is marked. For $1\le j<C$ and $r\ge j$ every proposed system must satisfy
$$
                      r+\tau(\mathcal L)\ge M(j)-j+2,               \tag{3}
$$
where $M(j)=R(3,j+1)-1$. Indeed a cost at most $M(j)-j$ gives descent by the [Ramsey construction](ReturnSlots.md#2-a-recovery-theorem), and one more gives a forbidden positive-label tie. In a general first failure without the zero-index hypothesis the lower bound is $M(j)-j+1$.

More precisely, for **every** $Y$ within the tie budget there must be some nonempty $D$ and one surviving selection $T$ missing all of $D$ with
$$
      |T|\ge C-|D|+1,\qquad |B(T)|\ge r-|D|+1.                     \tag{4}
$$
Use failure of the actual refinement and take $D=D(T)$. Thus even at $r=M(j)-j+1$ almost the entire pool must be blocked in one near-maximum, with actual supports outside the pool. The fraction of exceptions is at most $(j-1)/r$, tending to zero as $j$ grows by [the elementary Ramsey construction](ReturnSlots.md#2-a-recovery-theorem) and disjoint union. This is conditional on such a pool existing. In particular when testing a given pool one must check $r\le C$ since it is independent. The colour plan and $Y$ are arbitrary, but $D,T$ may depend on both. At $j=1,r=2$ this recovers the pair condition.

### Searching over all subpools before opening

Fix the old $F$, a proposed set of new rows and a master independent set $Z$ of unlabelled points disjoint from those rows. Now choose $X\subseteq Z$ rather than assuming it. A chosen point of $Z$ is a pivot. Other points can optionally be purchased as further deletions. Treating a deleted point of $Z$ as a pivot never hurts this test. Denote the purchasable ground set by $V'$, either $Z$ alone or any superset in $V(F)$.

Make records in **$F$ before opening** for every old safe $T$ with $d(T)<j$ and $h_T=|D(T)|>0$. Use all witness choices as in §2, writing $S$ for a record's support. For this record $a=(T,S)$ give each purchasable point $v$ weight
$$
 w_a(v)=
 \begin{cases}
 h_T & v\in S,\\
 1 & v\in Z-S,\ T\cup\{v\}\text{ safe in }F,\\
 0 & \text{otherwise}.
 \end{cases}
$$
For a purchase $P'$ use $X=P'\cap Z$ and $Y=P'-Z$. Then (1) holds **if and only if**
$$
                   \sum_{v\in P'} w_a(v)\ge h_T
                   \qquad\text{for every record }a.              \tag{5}
$$
A hit disposes of this witness choice. If a record survives, the sum is exactly $|A(T)|$. Every surviving selection has at least one surviving record, including when it originally had several possible tips. Thus one optimization chooses both the pool and a common deletion across the boundary.

Here is a constructive upper bound. Define the remaining demand $D_a(P')=(h_T-\sum_{v\in P'}w_a(v))_+$ and $D_0=\sum_a h_T$. Take nonnegative fractional purchases $x_v$ common to all records satisfying
$$
                     \sum_{v\in V'} w_a(v)x_v\ge h_T.
$$
If no such vector exists then buying every point fails. For the following bound use the stronger condition
$$
 \sum_{v\notin P'}\min(w_a(v),D_a(P'))x_v\ge D_a(P')
 \qquad\text{for every }P'\subseteq V'\text{ and every }a.        \tag{6}
$$
Every integral solution satisfies (6), since points already bought contribute no more than the amount deducted from the demand. One only needs (6) along the greedy run. At each step buy a point giving the largest decrease in total remaining demand. If $D_0>0$, the resulting cost is at most
$$
                       H_{D_0}\sum_v x_v,
             \qquad H_n=\sum_{i=1}^n1/i.                          \tag{7}
$$
Indeed at remaining total $D>0$, summing (6) shows that one point decreases it by at least $D/\sum x_v$. Charge at most $\sum x_v/D$ per removed unit and sum. When $D_0=0$ no purchase is needed. This gives an upper bound rather than using a lower packing price as if it funded a move.

Condition (6) can be checked without enumerating preliminary purchases. For one record put $p_a=(1-\sum_{v\in S\cap V'}x_v)_+$ and let $A_a$ be the unit return points of $Z-S$. Then (6) is equivalent to
$$
                      \sum_{v\in A_a}\min(x_v,p_a)\ge h_Tp_a.
$$
Indeed after hitting $S$ there is no condition. Otherwise removing $q<h_T$ unit points reduces the left side by at most $qp_a$, enough for the residual test. Conversely remove the unit points with $x_v>p_a$. If at least $h_T$ were removed the inequality already holds, and otherwise (6) gives it on adding back $p_a$ per removed point. This also yields a linear formulation by bounding one auxiliary contribution per unit point by both $x_v$ and $p_a$ and allowing $p_a\ge0$ with $p_a\ge1-\sum_{S\cap V'}x_v$. Decreasing $p_a$ to its minimum only helps after normalizing by $p_a$.

A simpler necessary inequality uses only subpools. In the global zero-label case let $V'=Z$, $s=|Z|\ge n=M(j)-j+1$ and choose an $n$-subset uniformly. For a record let $u_a=|S\cap Z|$ and $v_a$ count its unit return points in $Z-S$. Then
$$
 \boxed{\sum_a\sum_{i=0}^{h_T-1}\binom{v_a}{i}
              \binom{s-u_a-v_a}{n-i}\ge\binom{s}{n}.              \tag{8}
$$
Use zero for impossible binomial coefficients. The left side counts failures of (5) with multiplicity. Every subpool must have a failure by (3). If the inequality is reversed strictly, taking successive include/exclude choices minimizing the conditional expected number of failures yields a successful subpool. The same necessary inequality holds with only records satisfying $d(T)<h_T$, by (4). For that restricted sum the converse certifies the exact refinement, not necessarily the stronger pooled test. The master set can be much smaller than the required price, in which case (8) gives no test.

## 3. A reusable overlapping-conflict certificate

For a batch of colours give each colour $i$ its own disjoint bundle $P_i$ of pivots and use a further common pivot $z$. Suppose the following conflicts are certified.

* When $i$ is missing, $P_i\cup\{z\}$ cannot all be blocked.
* When $i,h$ are missing, $P_i\cup P_h$ cannot all be blocked.

Then all missing colours in the batch are paid. At most one missing bundle can be fully blocked. Each other missing bundle supplies a different available point. If there is a fully blocked one, $z$ is available. Different batches on disjoint pools add, with no restriction on the number of batches. This is (2) applied to intersecting conflicts. No splitting of a pivot or independent selection of incompatible witnesses is involved.

## 4. Realization with pairwise resistance

Use copies of the [icosahedral graph](ForcedShores.md#6-a-connected-family-resistant-to-every-single-opening) with the numbering in [the local check](forced_shores.py). A module has cap six, independence number three, and two tips for each edge. Given any independent local row and any one omitted point, a six-set avoiding both exists. Thus deleting vertex 0 leaves all surviving internal edges supported, and every six-set avoiding 0 blocks its return.

Use $g$ disjoint batches of three colours, $j=3g$. Each batch has one central module and eighteen arm modules. The pivot of every module in a batch is its point 0. Index the colours within a batch cyclically by $i=0,1,2$. In the centre let $(v_0,v_1,v_2)=(1,8,11)$, a vertex cover of the link pentagon $1,5,11,7,8,1$ of its pivot.

For each colour $i$ and position $s=0,1,2$ use two arms, whose respective points 1 are called $a_{is},b_{is}$. Add the triangle on $v_s,a_{is},b_{is}$. Write $c_i=a_{ii}$ and $e_i=a_{i,i+2}$ with indices modulo three. Add the three triangles
$$
                           c_i,e_i,c_{i+1}.
$$
The three $c_i$ also form a triangle. These four triangles among the arms are pairwise intersecting. There are no further triangles among the arms since each $e_i$ sees only its two indicated $c$ points there, apart from its private partner. Each displayed mixed triangle uses three distinct positions, so no new triangle with a central point is introduced by its edges. Each arm port sees only one central point. It follows also that the graph is $K_4$-free. No new edge is incident to a pivot.

Take a further hub module without a pivot in the pool. Join its point 1 by a bare edge to point 2 of each central module. Optionally add $f$ filler modules, each with pivot 0 and a bare bridge from its point 2 to the same hub point 1. These bridges create no triangles. The graph is connected, the pool is independent and has size $r=19g+f$. With $N=19g+f+1$ modules the cap is $C=6N$. The separate module bounds apply, and simultaneous maxima exist even after opening the whole pool. Use six-sets avoiding 0 and port 1 in the arms, avoid 0 in the centres and fillers, and omit port 1 in the hub. Thus opening the pool alone loses no rank.

**Every pair in the pool resists every independent row.** Open two pivots and prescribe any independent row on the remainder. In their modules take six-sets avoiding the local row and the pivot. In all other arms avoid the local row and port 1. In the hub avoid the local row and port 1. At most two arm ports are selected. If they form a private pair, the corresponding centre is unopened and can omit $v_s$ as well as its local row. All other unopened modules just avoid their local row. This gives a common maximum missing the row with all witnesses retained. In particular both pivots are blocked in the same maximum. The argument applies to any pair in the designated pool, even across batches.

**Pooled recovery.** Open the whole pool. For each colour use points $8,11$ in its six arms. These rows are disjoint with independent union. A missing colour whose entire bundle is blocked forces all six arm ports into the selection, since the only edge of the pivot link avoiding $8,11$ is $1,5$. Its three private pairs exclude all $v_s$, so the central pivot is available. Two fully blocked missing bundles force a mixed triangle. These are exactly the sufficient conditions of §3. They hold on every safe selection, even without filtering by deficit. The fillers are never needed to pay a missing colour.

For every sufficiently large $g$ take $f=M(j)-j-19g\ge0$. This is the **full strict price**. The recovery installs exactly as many sites as deleted and removes marks. Taking one extra filler realizes the full tie price instead. Neither choice assumes a particular Ramsey jump. The same proof already works with no fillers when the budget exceeds $19g$.

## 5. Why changing the permanent groups or rows does not suffice

Keep exactly the opening of §4 and no further deletions. Allow **any** disjoint nonempty pivot groups and any disjoint contact rows with independent union, one per label. The [individual return test](DepthRefinement.md#4-buying-several-alternative-pivots-per-new-label) requires that whenever a row is missed at deficit below $j$, at least one pivot of its own group can return.

At most $g$ groups contain a central pivot. At most $g$ more contain all three arm pivots of some mixed triangle, since the four mixed triangles within a batch intersect pairwise. Here the three arm pivots mean point 0 in the three modules supplying the triangle, not the ports themselves. Thus at least $g$ groups have neither property.

For such a group $Q$ with row $U$ charge one for each of its arm pivots and one for each arm in which $U$ is nonempty. Summed over those groups the first charge is at most $18g$ and the second at most $54g$, since the independent union of all rows uses at most three points per arm. Choose one such group of charge at most 72. This estimate is independent of the number of fillers.

Construct a single selection avoiding $U$ after the entire opening.

* In each arm of $Q$ take a six-set missing 0 and the local row. In each other arm take a six-set missing 0 and the local row and remove port 1 if present. When the local row is empty, choose the six-set missing 0 and 1 to begin with. Thus the loss is at most the second charge.
* The selected ports contain no mixed triangle. In each centre take a six-set missing 0 and the local row. Remove $v_s$ whenever both ports of some corresponding private pair were selected. This costs at most the first charge, since only arms of $Q$ can supply selected ports.
* In every filler take a six-set missing 0 and the local row. In the hub take a six-set missing its port 1 and the local row.

No crossing triangle or bare bridge is selected. All surviving edges used inside the selection retain their witnesses. Each pivot of $Q$ is in an arm or filler still contributing six, so none can return even individually. The total deficit is at most 72, strictly below $j$ for all sufficiently large $g$. This defeats the individual test with its deficit filter, without insisting on the rows used for the pooled proof.

The distinction is between sufficient tests on the **same** opening. This argument does not rule out a different arrangement verified by the exact rank test, or a different opening. In fact the pooled rows themselves pass the exact rank test.

## 6. Resistance can also persist throughout a designated pool

For contrast use just a hub and $r$ leaf modules, each joined by a bare bridge from its point 2 to the hub's point 1. Designate all leaf points 0 as the independent pool. For **any** subset opened and any independent union of rows, avoid the local row and point 0 in every leaf and the local row and point 1 in the hub. The resulting maximum misses every row and blocks every opened pivot in the same graph. Thus the pure pooled opening fails for every positive number of labels, even with $r=M(j)-j+1$ at the full tie price. With a smaller opening this statement does not quantify over additional deletions off the pool.

Both families admit an opening elsewhere. In any one module open 0 and 1. Use two adjacent sites with the disjoint independent rows $\{2,5\}$ and $\{8,6\}$ in that module. By the [module table](ForcedShores.md#6-a-connected-family-resistant-to-every-single-opening), every original six-set avoiding 0 and 1 hits each row. Every surviving selection of full size would have to attain six in that module. Hence selecting either site costs a unit and the two sites cannot be taken together. This is strict mark descent. It also shows directly why the all-pairs hypothesis of the zero-label state fails outside the designated pool. For a deletion check one may remove a leaf or filler and the hub port for cost 13 and drop six, paid by two pentagons and two edges as in the earlier example. Fillers are present at the stated full prices for sufficiently large $g$.

There is another limitation. In §4 the crossing triangles are not sharp. Even ignoring all crossing constraints, the separate internal bounds still sum to $C$. More generally, in any graph partition with frozen piece ranks summing to the cap, a triangle meeting multiple pieces cannot be the only triangle on a bare-edge-free set of size $C+1$. Such a selection would be safe in each piece. Thus this realization cannot be imported unchanged into a fully sharp first failure.

## 7. Remaining question

For a global zero-label state, (4) requires near-total simultaneous blockage for **every** affordable independent pool and every row design. Pairwise resistance inside one pool does not imply this, and the star shows that cardinality and the Ramsey price alone do not exclude it. The unresolved step is to exploit the same resistance at alternative pivots of the original graph, or the ownership of sharp crossing triangles, to rule out (4) somewhere. No assertion of a first failure follows from either example.

**Checks.** Run [pooled_returns.py](pooled_returns.py) with assertions enabled alongside [forced_shores.py](forced_shores.py), [boundary_gain.py](boundary_gain.py) and [coupled_traces.py](coupled_traces.py). It verifies the module facts and the port triangles, then checks 180,224 blocked-arm masks consistent with the mixed triangles. In that count only blocked arms of missing colours are recorded. A missing bundle with no blocked arms already contributes six available points. The script compares (5) with direct evaluation for 43,216 choices on labelled four-vertex $K_4$-free graphs and checks the compact form of (6) in 15,625 finite cases. These are regressions, independent of the symbolic size and price arguments.
