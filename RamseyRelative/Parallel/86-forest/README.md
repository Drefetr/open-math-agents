# 86 · Many pieces at a first failure

**For any choice of one top on each of $k\ge2$ mutually anticomplete nontrivial marked components, the number of distinct outside neighbours of the chosen tops satisfies**

$$
 \boxed{|X|\ \ge\ k+1+\sum_{i=0}^{k-1}
 \big[11w_i-2(w_i-3)_+\big]+\lfloor k/2\rfloor-1+\mathbf1_{k\ge5}.} \tag{1}
$$

Here $w_i$ is the number of ones in the binary expansion of $i$. This is a necessary condition on a **minimum-marked** least-cap failure of order $M(C)+1$. Neither secondary bare-count optimization is used.

| $k$ | 2 | 4 | 8 | 16 |
|---|---:|---:|---:|---:|
| [77, Bridge §3 (4)](../77-synthesis/Bridge.md) | 14 | 49 | 141 | 367 |
| New Ramsey merge alone | 14 | 50 | 144 | 374 |
| Including the shared outside labels | **14** | **50** | **145** | **375** |

For example, four components of rank 11 with jointly at most 49 such labels are excluded. The old optimized bonus of 63 including 65 is 47 on these four ranks at zero spare rank, giving only 49 after the obligatory deficit and the strict order inequality. The new bonus is 48. In fact **51** labels are necessary at those ranks by the equality test in §3. Another application is eight rank-11 components with at most 144 distinct contacts. Here the extra point uses the same outside labels across all pieces.

* [Merge.md](Merge.md) gives a triangle-free construction preserving two exposed edges, special vertices and anchors under iteration. Each node with two internal children earns an additional point **without spending a rank**. This is an unconditional paper bound on $M$.
* [Tops.md](Tops.md) treats cuts at excess two, with a projection lemma and a test of the whole parts forced at equality at excess one. For two equal ranks $a\ge5$, $s$ deletions and $m$ crossings covering all singly-near tuples, $s+m\le a+4$ suffices. At $m\ge13$ so does $a+5$. For three equal ranks and triangles touching all three, the corresponding thresholds are $2a+8$ and $2a+9$ (the latter for $m\ge9$). These comparisons require only smaller-cap induction.
* [Forest86.lean](Forest86.lean) checks local facts of the construction, the abstract tree theorem and two scalar deductions. The graph constructions, covering lemma and host arguments are paper results.

## 1. Setting and rank-dependent bound

A bare edge lies in no triangle. All other edges are marked. A safe set avoids bare edges and triangles. Write $\rho(D)$ for its maximum size on $D$ using the original markings, a top for an attaining set, and $M(r)=R(3,r+1)-1$, $M(0)=0$. Assume a finite $K_4$-free host of cap $C$ failing the order comparison, with $C$ least. Restrict to $n=M(C)+1$ and minimize the number of marked edges. Intrinsic safety on a restriction implies ambient safety. At any cap $r<C$ use comparison only for **order**, including on newly constructed graphs after recomputing all markings.

Take the components in (1) ordered by decreasing $a_i=\rho(A_i)$, put $R=\sum a_i$, $h=C-R$, and let $Z$ be **all** labels off the pieces. All contacts from a piece to $Z$ are bare since the pieces are whole components of the marked graph. The pieces are unsignable. Otherwise delete one sign of a good signing on the marked edges of such a component. Each lost triangle has a retained edge now bare, old bare edges survive and the cap cannot increase. This reduces marks. No minimality of a restricted piece is assumed.

Use the intrinsic witness bound and small ranks of [77, Bridge §1](../77-synthesis/Bridge.md), including [61, Rank](https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/Rank.md). In particular $a_i\ge9$ and for an unsignable graph at budget $9\le r<C$ the order is at most $M(r)-d(r)$, where

$$
 d(9)=6,\qquad d(10)=3,\qquad d(r)=0\quad(r\ge11).
$$

This applies also after attaching sites while retaining the unsignable subgraph. At 9 and 10 the bounds are intrinsic small-rank estimates, and above them the only input is order induction. Set

$$
 e_i=M(a_i)-|A_i|,\qquad s_i=e_i-d(a_i)\ge0,\qquad b(k)=\lfloor k/2\rfloor-1 .
$$

The pieces are anticomplete so $R\le C$ and each $a_i<C$. For **any** tops $U_i$, let $X\subseteq Z$ consist of labels adjacent to at least one $U_i$, and $W=Z\setminus X$. Every ambient-safe subset of $W$ can take all the tops. Thus $\rho(W)\le h$. At $h>0$, $W$ may still have edges to unused labels of the pieces. In particular we do not use anticompleteness of $W$ to the pieces. At $h=0$, $W$ is empty for **every** tuple.

Write $F_{86}$ for the extended recursion in [Merge §4](Merge.md). Use the leaves $a_i$ and, only if positive, $h$. Then

$$
\begin{aligned}
 |X|&=1+M(C)-\sum_i M(a_i)-M(h)+\sum_i e_i+M(h)-|W|\\
    &\ge 1+F_{86}+\sum_i e_i+M(h)-|W|\\
    &\ge k+b(k)+\sum_i(w_i a_i+e_i)+M(h)-|W|+
           \begin{cases}0 &h=0,\\\min(R,h)+1 &h>0.\end{cases}       \tag{2}
\end{aligned}
$$

The last line uses (2) of Merge on the pieces, then the ordinary merge with $h$ if positive. With $h$ as a leaf it cannot also be spent as a promotion. Alternatively discard all of $Z$ and run the recursion on just the pieces at budget $C$, then subtract $|W|$ to bound $|X|$. These are alternative lower bounds. All labels in $X$ are counted once.

## 2. Which piece blocks a set of labels?

For $Y\subseteq Z$ put

$$
 P_i(x)=N(x)\cap A_i,\quad P_i(Y)=\bigcup_{x\in Y}P_i(x),\qquad
 f_i(Y)=a_i-\rho(A_i\setminus P_i(Y)).
$$

Every single row $P_i(x)$ is independent, since contacts are bare. Say $i$ blocks $Y$ if $f_i(Y)>0$, equivalently no one top there avoids the entire union. Choices of tops on different pieces are independent. Thus for **ambient-safe** $Y$,

$$
                         \sum_i f_i(Y)\ge |Y|-h.                    \tag{3}
$$

Choose optimal avoiding sets in all pieces and adjoin $Y$. For general $Y$ this argument applies to every safe subset.

**Exchanges.** If $s_i=0$, every independent row on $A_i$ misses some top. Otherwise add a fresh vertex with that row to the induced piece. Its edges are bare, no old marking changes in the induced graph and the cap stays at $a_i$. The same unsignable subgraph remains, exceeding its strengthened order bound. Thus on such a piece one can switch to a single top avoiding $Y$ whenever $P_i(Y)$ is independent, even if the initially chosen top met many of its rows.

A second useful test keeps all the original labels. Take any nonempty set $I$ of pieces. Suppose on each piece off $I$ there is a safe selection of size $a_j-c_j$ avoiding $P_j(Y)$, with $c_j\ge0$. These selections can be appended to *any* safe subset of $\bigcup_{i\in I} A_i\cup Y$. Put $r_I=\sum_{i\in I}a_i+h+\sum_{j\notin I}c_j$. Whenever $r_I<C$,

$$
        |Y|\le M(r_I)-d(r_I)-\sum_{i\in I}|A_i|.                   \tag{4}
$$

This allows arbitrary edges in $Y$, since only a safe subset of it needs to be returned. In particular at $h=0$, if all pieces except $i$ admit avoiding tops then $|Y|\le s_i$. For multiple deficient pieces, take $I$ to be all those with $s_i>0$ when this is nonempty and proper. Any $Y$ whose row unions are independent everywhere else satisfies (4). The rank on $I$ is paid jointly. Summing several overlapping instances as if their outside labels were disjoint would be invalid.

For the rest of §§2–3 suppose $R=C$. Equation (2) makes $Z=X$ nonempty. Every $x\in Z$ must be blocked on at least one piece by (3), and every blocking piece has $s_i\ge1$. In particular $\sum e_i=1$ forces all $d(a_i)=0$ and exactly one deficient piece $D$. All outside labels are blocked there. In fact the next assertions work for $\sum s_i=1$ and extend locally when there are several positive slacks.

**Two ends on the same piece.** Fix $i$ with $s_i=1$. Let $B_i$ be the set of labels it blocks singly. For distinct $x,y\in B_i$ the following hold.

1. They cannot be adjacent. In the induced restriction to $A_i+x+y$ an edge $xy$ would be bare. A common neighbour in $A_i$ would contradict bareness of the contacts, and a third outside witness, even if it marked $xy$ in the host, is now absent. Every safe selection could use at most one end, and either one hits every old top. This leaves cap at most $a_i$ and order $M(a_i)-d(a_i)+1$, impossible.
2. Their rows on $i$ intersect. If disjoint, insert just the bare edge $xy$ in that restriction, with exactly the same contradiction. This does not insert a triangle.
3. $f_i(\{x,y\})=1$. Without the added edge the induced order forces an intrinsic safe set of size at least $a_i+1$. Both ends are necessary. Its old part avoids both rows and has size at least $a_i-1$. The singleton hits give the opposite inequality.
4. Some **other** piece $j$ blocks the pair by (3). If $s_j=0$, the union of its two rows must contain an edge by the exchange test.

For $\sum s_i=1$, take $B_D=Z$. On each other piece draw the graph $L_j$ on $Z$ joining two labels if their joint row contains an edge. **These graphs cover every pair of $Z$**. The subgraphs defined by $f_j(\{x,y\})>0$ already cover every pair. For $\sum e_i=1$ these are all full pieces. Equivalently, any tuple of tops on the full pieces misses at most one outside label jointly, and every specified label can be that exception by switching all those tops at once.

**An exchange test on the same tops.** Still assume $\sum s_j=1$. For $i\ne D$ put
$
 g^*_i(Y)=|Y|-\sum_{j\ne i}f_j(Y)\qquad (Y\subseteq Z).
$
Off $A_i$ the largest safe size using exactly $Y$ in $Z$ is $C-a_i+g^*_i(Y)$ by independence of $Z$ and the independent choices on the other pieces. Either some $g^*_i(Y)\ge2$, or the family with $g^*_i(Y)=1$ admits **no** two-colouring in which every member sees both colours. On pairs, membership in that family means precisely that $i$ is the only piece other than $D$ blocking the pair.

Indeed, given such a colouring and $g^*_i\le1$, replace $A_i$ by a fresh triangle-free extremizer at $a_i$. Choose an edge $uv$ there and give each label of $Z$ the new row $N(u)$ or $N(v)$ according to its colour. Keep all other pieces anticomplete to the replacement. All new contacts are bare and no outside triangle is changed. If $g^*_i(Y)=1$, any internal selection must miss both rows. It then misses $u$ itself and can add it, giving at most $a_i-1$ selected inside. For smaller excess the original $a_i$ bound suffices. This preserves the cap, weakly increases order and strictly decreases marked count, even after trimming to $n$. This contradicts minimum marked count. The test uses every outside subset, so colouring only the exclusive pairs does not in general suffice.

**Several deficient pieces.** The statements above hold on each $B_i$ of unit slack even when they overlap. Another deficient piece may pay (3) by a singleton hit, with no edge in its union of rows. The cover by zero-slack conflicts is guaranteed only for pairs for which the total drop on positive-slack pieces is at most one. If all $s_i\le1$, assign each label to one blocking piece. The resulting classes are independent by the two-end argument. Writing $b=\sum s_i$ now gives

$$
  |X|\le b C,\qquad b(C-1)\ge 1+F_{86}+\sum_i d(a_i).
$$

This can be used directly in (2). No such assignment to independent classes is asserted for an arbitrary larger slack.

For $s_i=t\ge1$, choose $t+1$ distinct singly blocked labels and any triangle-free graph $J$ on them whose adjacent rows on $i$ are disjoint. Rebuild their mutual edges as $J$ over the induced piece, keeping exactly those rows. No new triangle is formed. Order forces an intrinsic safe set larger than $a_i$, so for some $J$-independent $T$ of at least two labels, $f_i(T)\le |T|-1$. If all such $T$ are ambient-safe in the original host, (3) forces a second piece to block at least one such $T$. At $t=2$ use a path when its middle row misses both end rows. Its ends alone have drop one on $i$. For an actual outside two-edge path the ends are ambient-safe even if joined, since that edge then had a triangle. This argument does not require the original outside graph to be triangle-free.

## 3. Excluding equality in the rank-free bound

For $w=w_i$ minimize $w a_i+d(a_i)$ over the three regimes $9,10,\ge11$. The result is $g_i=11w_i-2(w_i-3)_+$. If $i>0$, equality forces $a_i\le11$. Set

$$
                        B=k+1+\sum_{i<k}g_i+b(k).
$$

For $h>0$ equation (2) already gives $|X|\ge B+1$. For $h=0$ at least one $s_i$ is positive, so $|X|\ge B$. Equality requires $\sum s_i=1$ and termwise equality in the minimization. The two-end argument then gives $X$ independent, hence $B\le C$.

Take $k\ge5$, $a=a_0$, $T=\sum_{i>0}a_i$ and $g=g_{k-1}$. Regroup the very same pieces, first applying the tree of Merge to the last $k-1$ ranks with their indices restarted at zero, then adding $a$ by an ordinary merge. At equality,

$$
 B=|X|\ge B-g+\min(a,T)-[b(k)-b(k-1)].
$$

Indeed the restarted weighted sum including the small-rank deficits on those leaves is at least $\sum_{i<k-1}g_i$. This is one new tree, without adding its gain to the earlier one. Now $b(k)-b(k-1)\le1$ and $T\ge9(k-1)>g+1$, since an integer $j$ with $w$ ones has $j\ge2^w-1\ge2w-1$. Thus $a\le g+1$. On the other hand $T\le11(k-1)$ by equality on the original leaves, and $\sum_{i<k-1}g_i\ge11(k-1)$ since the first four terms sum to 44 and each subsequent term is at least 11. Consequently

$$
 B\le C=a+T\le g+1+11(k-1)< B,
$$

a contradiction proving (1).

At $k=4$, equality at 50 also requires $h=0$, $\sum s_i=1$, and the three smaller ranks must all be 11 (their weights are $1,1,2$). Independence gives $a_0\ge17$. The regrouped bound above gives $\min(a_0,33)\le 22+1$, so $17\le a_0\le23$. In particular the four equal ranks 11 need at least 51. This classification is necessary only.

## 4. Hand-off to 94

The first open implication for this method is to force a useful family of cuts or a replacement in a spanning unsignable component. Even with a cut the two-piece value 14 survives. Its full piece must block every pair while admitting every single label separately, against the same deficient piece. No inference here rules out such a row system on an actual host. The general $K_4$-free comparison remains open.

For synthesis, include (1) and the two-state recursion of [Merge §4](Merge.md). A useful Lean interface is the following implication. **If prepared graphs at budgets $2\le p\le q$ have orders $u,v$, then a prepared graph at $p+q$ has order $u+v+p+2$**. The ten disjoint sets, exact rows and returned anchors in Merge specify the witness. In particular keep $U,V$ exclusive to the first pair and use the conditional return proved locally by `Forest86.forced`. Formalising this graph interface, the single merge and the one-rank expansion would supply the graph hypotheses of `Forest86.Tree.iterate`. For crossing lists use [Tops §1](Tops.md) with projected covers, or §§2–3 directly.

## 5. Verification and provenance

The refreshed source `research/rr-77-synthesis` was [2769369847204c86047042aa5c5c99864268f210](https://github.com/Drefetr/open-math-agents/commit/2769369847204c86047042aa5c5c99864268f210), identical to the published reference and actual base. Git transport failed certificate verification. I used the GitHub connector, created the absent `research/rr-86-forest` at that SHA and used an isolated sparse copy of the named source files, checked by Git blob hash. A separate pre-publication refresh showed the same source SHA. Earlier inputs were read separately at the pins below.

| Input | Pin |
|---|---|
| [39, README](https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/README.md) | `3fe814e16894b2e9281cd7eca29f9af336de1719` |
| [61, README and Rank](https://github.com/Drefetr/open-math-agents/tree/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical) | `65c7c0d59dff685cf7f57bc167385a6d3b358608` |
| [63, README, Cuts and Tops](https://github.com/Drefetr/open-math-agents/tree/d14140d844702593c9aad92b248ca8e4cbdc2b38/RamseyRelative/Parallel/63-cuts) | `d14140d844702593c9aad92b248ca8e4cbdc2b38` |
| [65, README](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md) | `47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb` |

From the repository root with Python 3.11+ and Lean 4.33.1, run

~~~bash
set -eu
cd RamseyRelative/Parallel/86-forest
python3 -B check.py
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
lean -o "$build/Forest86.olean" Forest86.lean
export LEAN_PATH="$build"
lean -o "$build/Audit86.olean" Audit86.lean
leanchecker -v Forest86 Audit86
leanchecker -v --fresh Audit86
~~~

**Finite controls.** [check.py](check.py) enumerates all 4,096 site masks (independent counts $1,12,48,80,56,12$), tests the forced opposite row and constructs the graphs from the inputs in its source. Ordered extensions and a separate include/exclude recursion agree on all nine independence numbers through order 48, cap 12. Four further iterations check triangle freedom, exact rows and anchors through order 1,182 at budget 192, without enumerating independence there. The small scalar replay compares the old recursion at four equal ranks, and the four displayed contact calculations are direct arithmetic. No graph nonexistence or proof step rests on a search.

**Lean scope.** [Audit86.lean](Audit86.lean) reports 12 results with no dependencies beyond `propext`, `Classical.choice`, `Quot.sound`. The local contribution, matching exclusions, conditional restoration and pointwise right-row checks are unconditional. The general binary-tree result takes the graph operations as explicit hypotheses. The paired-tree corollary additionally takes its sibling-pair count. The regrouping and excess-two scalar theorems take the indicated inequalities. No graph interface is postulated as an axiom. The previous Lean builds were left untouched.
