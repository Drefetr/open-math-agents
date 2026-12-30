# Recovery from changes in boundary incompatibility

**Main result.** A Hall condition on the actual boundary gives simultaneous slots even when forbidding the entire row costs nothing inside the region. There is a connected, fully triangle-sharp family with an arbitrary number of opened sites in which **all** the recovered rank comes from increases in $\gamma$. For each number of sites there are arbitrarily large examples in which no positive-drop deletion contained in the opening and its region pays, including deletion of the region itself.

This separates the recovery from the [fixed-packing deletion bound](ForbiddenPackings.md#4-the-price-of-deleting-the-region). The examples do admit cheap deletions reaching into the other side. They are excluded from first failure. The general results are paper proofs, with [local checks](boundary_gain.py).

## 1. An exact test on the boundary

Open $P$ of size $p$ touching a mark in a finite simple $K_4$-free graph $G$ at safe cap $C$. In $H=G-P$ freeze the bare edges and triangles once. Write $s(U)$ for the maximum size of a subset of $U$ avoiding those forbidden sets. Partition $V(H)=W\sqcup R$. Put $a=s(V(H))$, $h=C-a$, $D=a-s(R)$. For an independent row $I\subseteq W$ and $J\subseteq I$ write
$$
 \gamma(J)=s(W-J)+s(R)-s(V(H)-J),\qquad L(J)=a-s(V(H)-J).
$$
Then
$$
 L(J)=s(W)-s(W-J)+\gamma(J)-\gamma(\varnothing).                \tag{1}
$$
Each $\gamma$ is nonnegative. Its change can be negative. On the bare path $x,y,z$ take $W=\{x,z\}$ and $R=\{y\}$. Forbidding both ends drops the internal rank by two and the total rank by one.

For safe $B\subseteq W$ define
$$
 c(B)=s(R)-\max\{|T|:T\subseteq R,\ B\cup T\text{ safe in }H\}.
$$
This uses the *same* $B$ for every crossing requirement. In particular it retains triangles with two vertices on either side. Taking the best outside completion gives
$$
 D=\max_B (|B|-c(B)),\qquad
 L(J)=D-\max_{B\cap J=\varnothing}(|B|-c(B)).                   \tag{2}
$$
All maxima over $B$ here and below require safety in $H$.

Colour the row with $b$ nonempty classes and let $q(B)$ count the colours used by $B$. These classes are simultaneous slots exactly when
$$
                   |B|-c(B)\le D-b+q(B)\quad\text{for all }B.    \tag{3}
$$
Indeed forbid every colour missed by $B$ for necessity. Conversely, forbidding any $j$ colours gives $q(B)\le b-j$ in (2). In particular $D\ge b$ is necessary. Equivalently the boundary increase for each union $J$ of $j$ classes must cover the shortfall $j-[s(W)-s(W-J)]$. This need not follow from looking only at the original maximizers.

Given (3), the [Ramsey construction](ReturnSlots.md#2-a-recovery-theorem) recovers at least
$$
                       M(h+b)-b+L(I)-b                            \tag{4}
$$
sites, where $M(c)=R(3,c+1)-1$. In brief, reserve $b$ independent labels in a triangle-free graph of order $M(h+b)$ and independence number $h+b$. Install the rest with contacts in the classes of their adjacent labels. Adjacent sites have disjoint rows, so all new edges are bare. A selection seeing $j$ labels uses at most $h+j$ sites by adding the unseen labels. It loses at least $j$ exterior points. A further $L(I)-b$ sites with the whole row and no site edges are paid whenever any is selected by the full loss $L(I)$. In a minimum-marked first failure (4) must be less than $p$.

## 2. A Hall certificate for all deficits

Here is a sufficient condition using crossing forbidden sets instead of the optimization in (2). Assume $D\ge b$. Take a safe maximum $S\subseteq R$ with the following property. Every safe selection in $H$ can keep its $W$ part unchanged and move its $R$ part into $S$ without loss of size.

One way to prove this property is to replace points $v\in R-S$ by distinct partners $v'\in S$ with $vv'$ bare, such that replacing $v$ by $v'$ in any safe selection preserves safety. Sequential replacement works since a partner cannot already be present. In particular a partner whose only incident forbidden set is $vv'$ works. If $R$ is safe take $S=R$.

For each safe $B\subseteq W$ take a matching from its vertices to resources of the following kinds.

* There are $D-b$ universal resources and one resource for each colour. A colour resource is usable only by a point of that colour.
* A point $x\in B$ can use $v\in S$ if $xv$ is bare or if $x,y,v$ form a triangle with $y\in B$.
* One may also charge $x$ to a pair $v,w\in S$ forming a triangle with $x$. Such a charge consumes both points and counts only once. All consumed points must be disjoint across the charges.

If all points of each $B$ can be assigned, (3) holds. Indeed move a maximum completion into $S$. Every single or pair charged there forces at least one distinct omission. At most $D-b+q(B)$ assignments can use the other resources. Assignments may depend on $B$ because they prove losses, while the installed colour classes stay fixed.

For bare crossings alone this is an ordinary Hall test and, under the stated property of $S$, it is exact. In that case $c(B)=|N(B)\cap S|$ since $S$ is safe and all non-neighbours can be taken. Hall's inequalities on all subsets of all safe $B$ are precisely (3). If pair charges are allowed they are only sufficient. The exact price in $S$ is the minimum number of points meeting all required singletons and pairs. A triangle involving a point of $R-S$ cannot be silently discarded without proving the replacement property.

**Removing the common-maximum hypothesis.** Let $S$ now range over every inclusion-maximal safe subset of $R$, including those of size below $s(R)$. Put $\delta_S=s(R)-|S|$. For each $B,S$ form the family of nonempty intersections with $S$ of forbidden sets contained in $B\cup S$ and meeting both sides. These intersections are singletons or pairs. Write $\tau_S(B)$ for their minimum hitting size. Then
$$
                 c(B)=\min_S\bigl(\delta_S+\tau_S(B)\bigr).
$$
Indeed a best completion extends within $R$ to a maximal safe $S$ when $B$ is temporarily ignored. Restoring $B$ requires removing a hitting set. Conversely every such hitting set leaves a legal completion. Thus in the assignment test one can use a different matching for each $B,S$, with $D-b+\delta_S$ universal resources. No common maximum is required. With bare crossings this is again exact by Hall, applied separately at each $S$ to all safe $B$. With triangles use the hitting numbers for exactness. In particular a failure of (3) always has a witness consisting of a safe $B$, one maximal $S$ and an actual hitting set of size less than $|B|-D+b-q(B)-\delta_S$. These objects can be checked in a single frozen graph.

The distinction from a disjoint packing on the full region is important. Different safe choices in $W$ may charge the same outside point to different vertices. They never need to realize those charges together.

## 3. A family with only boundary gain

Take any $b\ge1$ and $t\ge3$. Use $b$ copies of the following block. Indices inside a block are local.

* Put $x_1,\ldots,x_t$ and $a_0,\ldots,a_{t-1}$ in $W$. Put $v_0,\ldots,v_{t-1},y,z$ in $R$. The $x$ points form one colour class $X$.
* Add the $t$ edges $a_jv_j$. Join $x_j$ to $v_j$ for $1\le j<t$. Join $a_j$ to every $x_k$ with $k>j$ for $1\le j<t$. Add $x_1a_0$.
* Add $yv_0,yv_1,yz$. Join the $y$ points of consecutive blocks by a path. This finishes $H$.
* To form $G$, add one old site $p_i$ per block, adjacent exactly to its own $X$, $y$ and $z$. Open these $b$ sites together.

There are no edges within the row $I=\bigcup_i X_i$. The exterior is triangle-free. Indeed a triangle through a matched pair $a_jv_j$ would need a common neighbour, which the strict inequality in the construction prevents. The remaining edges have no triangle either. In $G$ the only triangles are $p_i y_i z_i$. The graph is connected and $K_4$-free.

**Internal and outside ranks.** In each $W$ block the edges $a_0x_1$ and $a_jx_{j+1}$ for $1\le j<t$ form a perfect matching. All $a$ points can be kept. Thus $s(W-J)=bt$ for every $J\subseteq I$. All $v$ points and all $z$ points form an outside maximum $S$ of size $b(t+1)$, since $y$ can be replaced by $z$ in $H$. So $s(R)=b(t+1)$.

**Boundary assignment.** In each safe $B$ charge each $a_j$ present to $v_j$. Charge each present $x_j$ with $j<t$ to $v_j$ if free. A conflict requires $a_j$ present, which excludes every higher-indexed $x$. Therefore only the largest present $x$ can require the colour resource, including the case $x_t$. This gives the §2 assignment with no universal resources. Hence a block contributes at most $t+1$ plus one if any of its row points is used. One can take all $v$ points and $z$ together with $x_t$, attaining $t+2$. A block with its entire row forbidden attains $t+1$ on $S$. All these choices avoid the connecting $y$ points.

The assignment must be allowed to depend on $B$ in this certificate. A fixed choice for each $a_j$ would have to use $v_j$. Since $a_j,x_j$ can occur together for $1\le j<t$, a fixed assignment for $x_j$ could then only use the colour. But all the $x$ points can occur together. This prevents even a static assignment that is required to be disjoint only on coexisting points.

More strongly, each $x_j$ is the sole row point in some full block maximum. For $j<t$ replace $v_j$ in $S$ by $a_j$ and add $x_j$. For $j=t$ simply add $x_t$. Consequently, writing $j(J)$ for the number of complete classes contained in $J$,
$$
 \begin{aligned}
 a&=b(t+2),\qquad D=b,\\
 L(J)&=j(J),\qquad
 \gamma(J)=b(t-1)+j(J).                                      \tag{5}
 \end{aligned}
$$
Thus each class is necessary in its entirety. All slot losses are increases in boundary incompatibility. In particular no internal loss calculation on $W$ could have supplied even one of these slots.

**Check the original cap and marks.** In $G$, $yz$ is marked, so the argument in $H$ alone would not prove the cap. If the old site is selected, all $x$ points are excluded by bare edges and at most one of $y,z$ can occur. The $t$ pairs $a_jv_j$ bound the rest by $t$. Without the old site, the only new possibility relative to $H$ is taking both $y,z$. This excludes $v_0,v_1$. With no $x$ the bound is immediate. With $x_1$ present replace $y$ by $v_0$ since $a_0$ is absent. With some $x$ but no $x_1$, replace $y$ by $v_1$ since $a_1$ is absent. These replacements give equally large selections safe in the block of $H$. Hence $C=b(t+2)$ is exact and $h=0$.

Every triangle is sharp. Use its three points and all $a$ points in that block, and in every other block use all $v$ points with $z,x_t$. This gives $C+1$ points avoiding all bare edges and containing just the specified triangle. The construction uses the same marked graph for all witnesses.

**Recovery.** Reinstall one site per block contacting just its row. Any subset of sites is paid by (5). This gives equal order, cap $C$ and zero marks. Alternatively (4) gives $M(b)-b$ sites with these same colour classes, at least $b$ by disjoint edges. For $b\ge2$ the latter is a strict order gain by using a pentagon and $b-2$ edges as a lower bound for $M(b)$. All losses for both designs come from the boundary.

## 4. Ruling out the direct price and all nested deletions

Write $\Delta_d(C)=M(C)-M(C-d)$. Deleting $P\cup W$ costs $b(2t+1)$ and leaves the triangle-free $R$ of rank $C-b$. Thus its true drop is exactly $b$, including recomputation of witnesses. More generally for **any** deletion $U\subseteq P\cup W$ let $d$ be its actual drop from $C$. Then
$$
                       0\le d\le b,\qquad |U|\ge(t+1)d.         \tag{6}
$$
To see this, the $v$ points and $z$ survive in each block. If the old site survives, add it to these points. This is safe because $p_i z_i$ still has witness $y_i$. If the site is gone, the block still attains $t+2$ whenever $x_t$ survives or some pair $x_j,a_j$ for $1\le j<t$ survives, by the explicit maxima above. Losing a unit therefore requires deletion of the site, $x_t$ and at least one point of every one of those $t-1$ disjoint pairs. All exhibited selections combine since no $y$ is selected. This proves (6), even if the deletion changes the status of $yz$.

For a single site, the full region price already fails for every $t\ge3$. Indeed $\Delta_1(C)\le C+1$ by removing a vertex and its independent neighbourhood from a triangle-free extremizer. Here $2t+1>t+3=C+1$.

For every fixed positive $b$ there are arbitrarily large $t$ for which
$$
                    \Delta_b\bigl(b(t+2)\bigr)<t+1.             \tag{7}
$$
Then every $U$ in (6) with $d>0$ costs strictly more than $\Delta_d(C)$. This includes the whole region, the row alone and every intervening subset, with or without the old sites.

Here is a self-contained proof avoiding any assumption on individual Ramsey jumps. First $M(c)=o(c^2)$. Take a triangle-free graph of independence number at most $c$ on $n>0$ vertices and a uniformly random independent set $Z$. Put $p=\mathbb E|Z|/n$. At any vertex $v$ condition on $Z$ outside its closed neighbourhood. If $k$ neighbours remain available, they are independent, so there are $1+2^k$ completions. The conditional probability of selecting $v$ is $1/(1+2^k)$ and the expected selected neighbour count is $k2^{k-1}/(1+2^k)\ge k/4$. Average also over uniform $v$. Degrees are at most $c$, so the latter expectation is at most $cp$. For any fixed positive integer $K$, the probability of $k<K$ is at most $(1+2^K)p$. Consequently
$$
                cp\ge \tfrac K4(1-(1+2^K)p).
$$
Since $p\le c/n$, this gives $n\le4c^2/K+(1+2^K)c$. Letting $c$ grow and then $K$ grow proves the claim. If (7) failed eventually, summing the successive $b$-step differences would instead give $M(b(T+2))\ge T^2/2-O(T)$ as $T$ grows, a contradiction.

**Limit of the experiment.** The region has been fixed throughout. A deletion that crosses into $R$ can pay. For instance deleting $p_i,y_i,z_i$ in one block costs three and drops the cap by one. The remaining block without these points has rank $t+1$ by the same assignment with just the $v$ resources, attained using $x_t$. Other blocks retain their maxima. The [ordinary four-point step](../111-synthesis/Bridge.md#2-global-constructions-and-reusable-outputs) pays this at $C\ge5$. Thus the family cannot occur as a minimum-marked first failure. It separates recovery from the specified region deletion, without claiming that every possible region is expensive.

## 5. Remaining first-failure question

For each opening, partition and independent row in a first failure, either (4) is too small or some safe $B$ violates (3). With bare crossings, a violation has a Hall witness at one maximal outside selection, with its own rank deficit included. This witness counts excess inside $W$ after all available outside charges. The argument gives no guarantee that a different choice of boundary will convert that excess into an affordable deletion. The universal existence problem remains open.

**Checks.** Run [boundary_gain.py](boundary_gain.py) with assertions enabled. It compares the maximal-selection formula with direct completion on 182,517 safe boundary choices across all labelled five-vertex $K_4$-free graphs and partitions. It also checks the block ranks, triangle sharpness, row losses, repairs and 10,880 nested deletions for widths three through six. The unbounded proofs and the Ramsey jump argument are separate from these computations.
