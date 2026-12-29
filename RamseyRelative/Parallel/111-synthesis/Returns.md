# Returns and marked descent in Round 8

These are paper arguments combining 95–101. The new deductions are the exchange with a site budget in §2, the owner and density bounds in §§3–5, and the last-unit test in §6. They apply to the actual surviving graph. None guarantees a cheap return from a spanning marked component.

## 1. Choose a return and keep its witnesses

Mark an edge of a finite simple $K_4$-free graph when it lies in a triangle. All other edges are bare. A safe selection contains neither a bare edge nor a triangle. Write $S$ for maximum safe size and $\mu$ for the number of marked edges. Recompute both after changing a graph. Intrinsic safety in an induced restriction implies safety in the original graph.

Write $M(r)=R(3,r+1)-1$, $M(0)=0$ and $\Delta_i(C)=M(C)-M(C-i)$. Suppose $C$ is the least failing cap for the $K_4$-free comparison. Take $G$ at order $n=M(C)+1$, with $S(G)\le C$. Smaller-cap induction transfers order only. When using minimum marks, minimize $\mu(G)$ over **all** graphs at this order and cap at most $C$. No bare-edge tie-break enters these arguments. Connectedness and spanning of the marked graph are extra hypotheses in §5.

Let $R$ be any induced remainder of order $n-L$ and intrinsic cap at most $q=C-j$, $1\le j\le C$. Then $L\ge1+\Delta_j(C)$. There are several ways to supply $R$.

* For a safe set of $j$ centres, remove the centres and their bare neighbours. On the remaining domain $U$ consider every triangle-free $(q+1)$-set $E$ without an ambient bare edge. Expand it by choosing in $U$ one witness for **each** edge of $E$, allowing repetitions. A missing witness gives no expansion. A further deletion gives cap at most $q$ exactly when it hits all expansions. This is [99 §§1–3](https://github.com/Drefetr/open-math-agents/blob/1b27b1d5e1ced88a07cbbd53766802ee28a90a96/RamseyRelative/Parallel/99-support/README.md). One may instead hit the expansions for records with no triangle through just one centre, together with all surviving triangles supporting a centre-link edge. The latter joint test suffices. Every excluded broader expansion contains such a triangle.
* For a marked pair $x,y$, a tip record lists the common neighbours selected in a bare-free $(C+1)$-set with all triangles through $xy$. After deleting the pair and its bare neighbours, delete a full hit of these records and a joint cover of the remaining link edges with a second witness, as in [95 §1](https://github.com/Drefetr/open-math-agents/blob/4a55c30ecdc6f58d852e331f7c9072d86f6b59ec/RamseyRelative/Parallel/95-spanning/README.md). The full hit includes records at thin spokes even when they cannot survive erasure of $xy$. In this construction, at actual order equality $|R|=M(C-2)$, reopening a cover label $d$ forces every intrinsic $(C-1)$-set on $R+d$ to use $d$ and a supported private link edge at $d$. Otherwise returning both ends gives a record missing the hit. At equality for an expansion hit alone the reopened label may instead be an **unselected sole witness**. The two kinds of lift require different bookkeeping.
* [99 §4](https://github.com/Drefetr/open-math-agents/blob/1b27b1d5e1ced88a07cbbd53766802ee28a90a96/RamseyRelative/Parallel/99-support/README.md) separates expansion hits from tip hits by unbounded amounts even with a connected spanning marked graph. [99, Rigid](https://github.com/Drefetr/open-math-agents/blob/1b27b1d5e1ced88a07cbbd53766802ee28a90a96/RamseyRelative/Parallel/99-support/Rigid.md) gives a separate construction with critical rigid marks and bare attachments. Neither supplies a minimum-marked first failure.

At minimum marks, the stronger pair equality $8=\Delta_2(C)=\omega_x+\omega_y+h_*-1$ of [96, Equality §§1–4](https://github.com/Drefetr/open-math-agents/blob/89d869220e95574c8cf13ca54e847231ba08fdf4/RamseyRelative/Parallel/96-split/Equality.md) uses the minimum full hit size $h_*$ and the two full costs $\omega_s$ for bare neighbours and a minimum supported-link cover. It forces a singleton hit and, at every residual cover label, an odd walk supported in the same $R$. If both full covers can be taken through the opposite endpoint, [96, Pentagons §§1–3](https://github.com/Drefetr/open-math-agents/blob/89d869220e95574c8cf13ca54e847231ba08fdf4/RamseyRelative/Parallel/96-split/Pentagons.md) obtains two supported five-cycles and two unsignable one-end domains of order $M(C-1)$ and cap at most $C-1$. Thus this case requires **$C\ge14$** by [104](https://github.com/Drefetr/open-math-agents/blob/d2b64b32bedccd8a65608d0287894ad26fda9eeb/RamseyRelative/Parallel/104-deficit/README.md), since at twelve the ceiling is 59 and $M(12)\ge60$. An actual loss of nine alone does not give the cover hypotheses.

## 2. Exchange with a site budget

The following combines [95 §§2–4](https://github.com/Drefetr/open-math-agents/blob/4a55c30ecdc6f58d852e331f7c9072d86f6b59ec/RamseyRelative/Parallel/95-spanning/README.md) with [99 §5](https://github.com/Drefetr/open-math-agents/blob/1b27b1d5e1ced88a07cbbd53766802ee28a90a96/RamseyRelative/Parallel/99-support/README.md). Let $P\subseteq R$ be intrinsically safe, $t=|P|$, and delete $X\subseteq R-P$ containing all exterior multiple contacts of $P$, $x=|X|$. Use a triangle-free site graph with $t$ nonempty independent groups and an empty-row part. Every independent selection of sites must have size at most $h$ plus the number of groups it uses. Write $g_h(t)$ for its order minus $t$. At $h=0$ use $P=X=\varnothing$, no sites and $g_0(0)=0$. At $h>0$ the examples in §3 suffice.

Assume $0\le h<j$. Take **any** set $A$ of labels outside $R$ seeing at most one root each. Form
$$
 D=G[(R-X)\cup A]-E(G[P]),\qquad
 s_h=L+x-1-\Delta_{j-h}(C)-g_h(t).
$$
Expand each triangle-free $(q+1)$-set in $D$ by choosing a witness **in $D$** for each of its edges. Form a family on $R-X$ by removing $A$ from every expansion. An empty member cannot be hit. For every transversal $Y\subseteq R-X$, put $u=|Y\cap P|$. With a site construction at $t-u$ as well,
$$
 \boxed{|A|\le s_h+|Y|+g_h(t)-g_h(t-u).} \tag{1}
$$

Indeed a missed expansion is equivalent to an intrinsic $(q+1)$-set in $D-Y$. Thus $S(D-Y)\le q$. The remaining roots are independent there, with disjoint exterior rows. Copy those rows on the $t-u$ groups. Projection as in §3 gives cap at most $q+h$ and order $n-L-x+|A|-|Y|+g_h(t-u)$. Apply smaller-cap comparison and rearrange. Taking $A=Y=\varnothing$ gives $s_h\ge0$ since the erased root edges were marked in $R$, and none belongs to a surviving triangle. For the latter reason each safe selection of $D$ also lifts to $G[R\cup A]$.

At $h=0$ this recovers the ordinary simultaneous expansion exchange. At positive $h$ it matters that the test is on $D$. A previously marked pair of roots whose supports were all deleted can now be selected together without any witness. For a full-hit link cover the smaller triangle families of [95 §4](https://github.com/Drefetr/open-math-agents/blob/4a55c30ecdc6f58d852e331f7c9072d86f6b59ec/RamseyRelative/Parallel/95-spanning/README.md) and the two orientations of [95 §5](https://github.com/Drefetr/open-math-agents/blob/4a55c30ecdc6f58d852e331f7c9072d86f6b59ec/RamseyRelative/Parallel/95-spanning/README.md) give more targeted tests. These require their own side and signing hypotheses. Equation (1) uses no signing. At $h=j$ the same order calculation requires an additional strict marked saving as in §4, including on the reopened graph.

## 3. Exact owners on a fixed old graph

Return to the original $R,P$. Now $X\subseteq R-P$ is **arbitrary**. Put $T=R-(P\cup X)$ and $N_i=N_R(i)\cap T$ for $i\in P$. Assign each old point to at most one root. Its assigned rows $U_i\subseteq N_i$ define a graph $J$ on $T\cup P$ with old graph $G[T]$, independent roots and just these spokes. Require the following three conditions.

1. Each row keeps every contact in $T$ bare at its root in $R$.
2. For every edge of $T[N_i]$ marked in $J$, row $i$ contains both ends or contains an end on a bare spoke of $J$.
3. For adjacent roots in $R$, each common point in $T$ has a bare spoke of $J$ to at least one of them.

These are exactly the repeated-owner conditions of [97 §§3–4](https://github.com/Drefetr/open-math-agents/blob/4984940d2c0b6cc1d03b408ca6f78d06e093b15a/RamseyRelative/Parallel/97-owners/README.md). Every safe selection in $J$ restores the same labels safely in $R$. Selected old edges marked in $J$ have witnesses in $R$. Conditions 1–3 block respectively bare conflicts, one-root triangles and two-root triangles. Safety of $P$ excludes the remaining conflicts. Conversely each failure gives a two- or three-label counterexample to this restoration. Mere coverage at a marked spoke is insufficient, even to guarantee the cap in general, as [96, Examples](https://github.com/Drefetr/open-math-agents/blob/89d869220e95574c8cf13ca54e847231ba08fdf4/RamseyRelative/Parallel/96-split/Examples.md) and [97, Controls](https://github.com/Drefetr/open-math-agents/blob/4984940d2c0b6cc1d03b408ca6f78d06e093b15a/RamseyRelative/Parallel/97-owners/Controls.md) show.

For the three-copy designs of 97, existence of even **unequal** rows satisfying universal restoration and disjointness on site edges implies such an assignment. Lemma 3 there rounds without introducing marks and Theorem 4 finds the least marked set by implication paths. We may run the bounds below on any valid assignment, in particular that optimum. Two-copy split rows can additionally use [96 §2](https://github.com/Drefetr/open-math-agents/blob/89d869220e95574c8cf13ca54e847231ba08fdf4/RamseyRelative/Parallel/96-split/README.md) directly for a one-rank return. We do not infer an owner assignment from an arbitrary split solution or from the cap alone.

Take any spanning edge subgraph $H\subseteq J$ whose safe selections are safe in $J$. Replace each root by its group in the site graph, each copy receiving the actual row of $H$. Install no contacts at the empty sites. All site edges stay bare by disjointness and triangle freedom. Rows are triangle-free since they are subsets of old neighbourhoods. Hence the result is $K_4$-free. Every old edge has exactly its status in $H$ since each group is nonempty. A spoke has the status of its representative. Every safe selection projects to a safe selection of $H$ on keeping one root for each occupied group. The profile gives output cap at most $q+h$ and order $n-L-x+g_h(t)$.

Here are the uniform-copy inputs used below. In each row there are $h+1$ copies per root.

| $h$ | Roots | $g_h(t)$ | Source |
|---:|---|---|---|
| 1 | $t\ge1$ | $t+2$ | [95 §2](https://github.com/Drefetr/open-math-agents/blob/4a55c30ecdc6f58d852e331f7c9072d86f6b59ec/RamseyRelative/Parallel/95-spanning/README.md) |
| 2 | $0\le t\le4$ | $2t+4$ | [95 §2](https://github.com/Drefetr/open-math-agents/blob/4a55c30ecdc6f58d852e331f7c9072d86f6b59ec/RamseyRelative/Parallel/95-spanning/README.md) |
| 2 | $t\ge5$ | $2t+3$ | [97 §1](https://github.com/Drefetr/open-math-agents/blob/4984940d2c0b6cc1d03b408ca6f78d06e093b15a/RamseyRelative/Parallel/97-owners/README.md) |
| 3 | $1\le t\le5$ | $11,13,15,17,20$ respectively | [100 §§1–2](https://github.com/Drefetr/open-math-agents/blob/dfee4061f029d061bbf950d27d60b5597b1ca2b0/RamseyRelative/Parallel/100-sites/README.md) |

The one-rank construction also works at zero roots with just an empty edge. In (1) a profile on fewer groups can always be obtained by restricting a larger profile and recomputing its gain. The order argument applies also to the mixed multiplicities of 100.

**If $j>h$**, smaller-cap comparison gives
$$
 L+x\ge1+\Delta_{j-h}(C)+g_h(t). \tag{2}
$$
This uses no marked optimization. The same owner rows can be used with different site profiles, including for the four-copy transfer from a successful three-copy test.

## 4. Equal-cap descent and shared contacts

**If $j=h$**, impose minimum marks at the original order and suppose $s=g_h(t)-L-x\ge0$. Use [97, Descent §§1–2](https://github.com/Drefetr/open-math-agents/blob/4984940d2c0b6cc1d03b408ca6f78d06e093b15a/RamseyRelative/Parallel/97-owners/Descent.md) on the single representative graph $J$. Partially sign marked edges so every triangle touched has both signs. Erasing positives leaves negatives bare and every destroyed triangle has a surviving bare pair. Thus safe selections lift. Take a signing with largest support. The unsigned marked edges form $K(J)$, the set no partial signing can touch. Indeed a second signing can fill blanks while previously touched triangles remain split. Each remaining marked edge lies in an all-blank triangle, since otherwise it could be added to the support alone. The erased graph $H$ has exactly these marks and every nontrivial marked component is rigid, meaning no nonempty partial signing is possible on it.

Write $k_i$ for the marked degree of root $i$ in $H$, $k=\sum k_i$, $r=|\{i:k_i>0\}|$ and $\lambda=\mu(G)-\mu(H)$. Before trimming there are exactly $\mu(H)+hk$ marks for uniform groups. More generally the extra count is $\sum_i (|A_i|-1)k_i$ for groups $A_i$. This counts a multiply witnessed old edge only once.

For any $Y\subseteq T$ with $|Y|\le s$, remove $Y$ from $H$ and allow further partial-signing erasures, obtaining $H'$ with counts $k'_i,k'$. Put $\ell=\mu(H)-\mu(H')$. Trim the remaining $s-|Y|$ vertices from sites in any feasible way, deleting $c_i$ copies of root $i$. Let $z$ count the lost marks of this site trim. It is $\sum c_i k'_i$ plus each row edge with no old witness in $H'$ whose last copy disappears. The latter edges have only one owner. By minimum marks at order $n$,
$$
 \boxed{\lambda+\ell+h(k-k')+z\le hk.} \tag{3}
$$
This is [98 §3](https://github.com/Drefetr/open-math-agents/blob/c01821ebf4fa5b40f9980694602665ee383622a9/RamseyRelative/Parallel/98-trim/README.md) applied **after** ownership. A strict reverse for even one trim and erasure sequence contradicts minimality. Equality does not suffice.

Let $A=(V(G)\setminus R)\cup X\cup\{i\in P:k_i=0\}$ and $a=L+x+t-r$. Write $m_G(A)$ for the original marks meeting $A$. All disappeared. Beyond $m_G(A)$, charge every original mark between active roots, every original marked active-root contact in $T$ absent from $K(J)$, and every original mark internal to $T$ lost from $K(J)$. These disjoint terms sum with $m_G(A)$ to exactly $\lambda$. In particular a retained point of $T$ with $b>0$ active original root incidences costs at least $b-1$ extra losses. If a bare incidence exists it is compulsory and has sole ownership. Otherwise all $b$ incidences were marked and at most one survives. This charge uses the same $R,P,X$ throughout.

## 5. Density on the original host

Assume now that the original marked graph is connected and spanning. It is rigid by the same erasure argument and minimum marks. The bounds of [98, Density](https://github.com/Drefetr/open-math-agents/blob/c01821ebf4fa5b40f9980694602665ee383622a9/RamseyRelative/Parallel/98-trim/Density.md) give $m_G(A)\ge f(a)$ for every nonempty proper $A$, with the following entries. We extend the last four here.

| $a$ | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $f(a)$ | 41 | 45 | 48 | 51 | 55 | 58 | **61** | **64** | **67** | **70** |

**Extension proof.** Work entirely in the marked graph. Induct from 17 through 20, setting $B=3a+9=f(a)-1$. Suppose $m=m_G(A)\le B$. A degree-five member could be removed preserving connectedness and rigidity by 98, Density §1, yielding $m\ge5+f(a-1)>B$. Thus all degrees on $A$ are at least six. Each member has at most $B-f(a-1)=2$ exterior neighbours by applying induction to the set omitting it in the same graph. Write $b$ for the size of the cut. We have $b\ge5$. By the degree-six lemma of 98, Density §2, at least $u=a-\lfloor B/5\rfloor$ members have degree at least seven. Set
$$
 Q(d)=1+\lfloor(d-1)^2/4\rfloor,\qquad p=2B-6a-u.
$$
The actual excess above six is $2m-6a-b\ge u$. In particular $5\le b\le p$.

Write $t_i$ for the number of triangles with exactly $i$ vertices in $A$. Incidence rank gives $t_1+t_2+t_3\ge m$. Indeed any nonzero kernel vector on the columns for edges meeting $A$ would give a forbidden partial signing by its signs. Every link and the graph on crossing edges joined by a common triangle are triangle-free and nonbipartite by rigidity. Their edge counts are bounded by $Q$ of their orders as in 98, Density §3. The sum of link edge counts on $A$ is $t_1+2t_2+3t_3$. Since $Q$ is discretely convex, distributing one excess to each of $u$ vertices and concentrating the rest on one of these gives the upper bound
$$
 7a+3u-10+Q(7+2m-6a-u-b).
$$
Here $Q(6)=7$ and $Q(7)=10$. Also $t_1+t_2\le Q(b)$ and $t_1\le b/2$ by the two-neighbour bound. When $b\ge8$ and $t_1\ge4$, let $w$ be the largest cut degree on the exterior. At least $w$ members of $A$ meet the cut, so $t_1\le b-w$. Mantel in the groups at exterior endpoints gives $t_2\le bw/4$. Hence $2t_1+t_2\le b^2/4+(2-b/4)t_1\le Q(b)+4$. The same final bound holds directly when $t_1\le4$.

At $b=5$ we can omit the extra four. The crossing graph must be a five-cycle. Following the endpoints of its five edges of the cut around the cycle, each step changes one coordinate. If both coordinates change, the two closed walks have lengths two and three. Two consecutive steps of the three-step walk occur with the other endpoint fixed, giving a $K_4$. Thus the cut is a star, necessarily centred outside $A$ by the two-neighbour bound. Hence $t_1=0$.

Add $2t_1+t_2$ to the link sum. Increasing $m$ to $B$ preserves the necessary inequality, since $Q(d+2)-Q(d)=d\ge7$ while $3m$ increases by three. We obtain
$$
 3B\le 7a+3u-10+Q(7+p-b)+Q(b)+4[b\ge6].
$$
For $6\le b\le p$ the right side is largest at six by convexity, since the other argument is at least seven. Direct substitution gives the contradiction in every row.

| $a$ | $B$ | $u$ | $p$ | Right side at 5 | Right side at 6 | $3B$ |
|---:|---:|---:|---:|---:|---:|---:|
| 17 | 60 | 5 | 13 | 179 | 178 | 180 |
| 18 | 63 | 6 | 12 | 182 | 182 | 189 |
| 19 | 66 | 6 | 12 | 189 | 189 | 198 |
| 20 | 69 | 7 | 11 | 193 | 193 | 207 |

### Four and five roots

In each row below take any induced remainder of the specified loss and cap, any intrinsically safe roots there, and any $X$ of the specified size passing the owner test in §3. Use the representative graph and erasure of §4. The entries bound $k$ from below. Since owners are disjoint these are distinct old contacts. In particular a successful three-copy restoration on the fixed old graph, even with unequal rows, yields these bounds on its optimal repeated assignment.

| $j$ | $L$ | $t$ | $x$ | $s$ | $r=1$ | $r=2$ | $r=3$ | $r=4$ | $r=5$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 9 | 4 | 2 | 1 | 51 | 32 | 28 | 31 | — |
| 2 | 9 | 4 | 3 | 0 | 28 | 26 | 24 | 23 | — |
| 3 | 14 | 4 | 3 | 0 | 24 | 23 | 22 | 21 | — |
| 3 | 14 | 5 | 6 | 0 | 24 | 24 | 24 | 24 | 24 |

Indeed $r=0$ is impossible in all four cases since $\lambda>0$ and (3) would give $\lambda\le0$. At $j=2,t=4$ inequality (2) with $h=1$ forces $x\ge2$. At $j=3,t=4$ it forces $x\ge3$ using $h=2$. For $s=0$, apply $jk\ge\lambda\ge f(L+x+t-r)$, using $f(20)$ on any 20-element subset if the argument is larger. All the sets used are proper since the active roots are outside them. For example $L=14,t=4,x=3$ gives $a=21-r$. Even at four active roots $3k\ge61$.

At $j=2,x=2$ a single copy trim gives $2k\ge f(15-r)+\max k_i$. This yields the first two entries. For $r=3,k\le27$ there is a row of size at most nine. The ten-mark debit of [98 §4](https://github.com/Drefetr/open-math-agents/blob/c01821ebf4fa5b40f9980694602665ee383622a9/RamseyRelative/Parallel/98-trim/README.md) yields $2k\ge45+10$, impossible. For $r=4,k\le31$ there is a row of size at most seven, giving $2k\ge41+20$. These single old deletions apply on $H$ because the marked components are rigid, roots are independent, and each contact belongs to only one root. No full-row assumption remains. All nonempty rows here have at least five marked spokes by the reinforced link test of [97, Descent §1](https://github.com/Drefetr/open-math-agents/blob/4984940d2c0b6cc1d03b408ca6f78d06e093b15a/RamseyRelative/Parallel/97-owners/Descent.md). At $x=3,j=2,k=23$, there is room for at most one lost mark beyond $f(12)=45$. Thus even retained shared contacts can exclude this boundary via §4.

The profile of [100 §2](https://github.com/Drefetr/open-math-agents/blob/dfee4061f029d061bbf950d27d60b5597b1ca2b0/RamseyRelative/Parallel/100-sites/README.md) proves the three-rank bounds with no need for its optimality claim. A signable $R$ has $K(J)=\varnothing$ since its signing restricts to $J$, so none of these four rows can occur on a signable remainder. This argument attaches no signing to an arbitrary remainder by its order.

## 6. Bare insertions and the balanced pair

Again take minimum marks. For a marked edge $xy$, [101 §§1–4](https://github.com/Drefetr/open-math-agents/blob/e935f464c152b6a3ce83615ce058c4e3ea31f6c3/RamseyRelative/Parallel/101-exchange/README.md) first adds one common legal batch of bare pairs, keeping the marked graph unchanged. Write $G^*$ for this enlarged minimizer. A genuine witness is an intrinsic safe $(C+1)$-set after erasing $xy$. A far pair consists of two nonadjacent points without a common neighbour. In a surviving witness, any remaining far pair must join a centre to a target in its row. These two target rows are disjoint and anticomplete. On fixing the exterior off the two centres, tips and rows, all individually admissible tips occur together and the available targets in each row contribute an arbitrary maximum independent set. For a constant available graph with independence number plus matching number equal to its order, an independent hit exists unless the graph is a disjoint union of balanced complete bipartite graphs. In the latter case each component needs an exterior-supported perfect matching in every genuine fibre. [101, Chains §3](https://github.com/Drefetr/open-math-agents/blob/e935f464c152b6a3ce83615ce058c4e3ea31f6c3/RamseyRelative/Parallel/101-exchange/Chains.md) handles varying fibres by grouping traces by omitted matching slots.

Use the notation of [101, Balanced §§1–4](https://github.com/Drefetr/open-math-agents/blob/e935f464c152b6a3ce83615ce058c4e3ea31f6c3/RamseyRelative/Parallel/101-exchange/Balanced.md) for a fixed available component $ab$ in the row of targets far from $x$ after erasure. Insertions on this component preserve the literal family of surviving tip records since either target can replace its mate. But a full cover at $y$ pays for at least one end of $ab$. If exactly one end remains, every returning witness takes it. In this way the **return price** of the tip hit drops to at most one in (12) there. The endpoint discounts and any overlap must still be counted on the actual cover union.

**At the last unit.** Suppose $a$ is covered, $b$ survives, and use the case $d=0$, $\Delta_2(C)=2+c$ of that paper. Thus $p=C-2$ and the domain $Q$ after removing the ends, bare contacts, thin tips, other installed targets and both covers has order $n-2-c=M(p)+1$. Suppose also that one tip $z$ hits every surviving genuine record after the other insertions. In $Q+a$ let $\Gamma_a$ contain the pairs $vw$ from triangles $avw$ with $v$ seeing $y$ and $w$ outside both closed neighbourhoods. Assume **$\{b\}$ covers $\Gamma_a$**. This includes the exceptional unique-cover case in Balanced §3.

Then $ab\in K(J_*)$ for $J_*=G^*[(Q+a)-z]$. In particular $J_*$ contains an unsignable rigid marked subgraph containing $ab$. Indeed its order is at least $M(p)+1$, forcing an intrinsic $(p+1)$-set by smaller-cap comparison. Every such selection must use a supported one-centre link edge. Otherwise returning $x,y$ gives a genuine witness avoiding the installed targets and $z$, since the thin tips and bare contacts were removed. The old link edges were covered, and the only new possible conflict involves $a$ at $y$. Its supporting triangle gives a pair of $\Gamma_a$ by farness at $x$ and $K_4$ exclusion at $y$. Thus **every** such selection uses $a,b$. If a partial signing touched $ab$, orient that edge negative and erase positives. At the same order a $(p+1)$-set is still forced, lifts safely to $J_*$ and cannot use both ends. This contradiction proves the claim by [97, Descent §1](https://github.com/Drefetr/open-math-agents/blob/4984940d2c0b6cc1d03b408ca6f78d06e093b15a/RamseyRelative/Parallel/97-owners/Descent.md). It also gives $S(J_*)=p+1$, since a larger selection would have a $(p+1)$-subset missing $a$.

The marked obstruction concerns $J_*$ with the tip removed. The residual odd links of Balanced §4 are tested on $Q$ with the covered vertex absent. Neither transfers automatically to the other domain. Saving the last unit in general and forcing a return that meets (2) or violates (3) remain open. These are sufficient tests for the $K_4$-free comparison. No finite-order price certificate or reduction of graphs containing a $K_4$ enters them.
