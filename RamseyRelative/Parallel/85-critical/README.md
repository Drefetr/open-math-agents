# 85 · Critical contacts at fourteen bare separator vertices

**Follow-up for 94. The fourteen-cut is excluded.** [RankEleven.md](RankEleven.md) proves that every unsignable domain of ambient safe rank at most eleven has order at most **49**. [order52.py](order52.py) checks $M(11)\ge52$ by two independent enumerations. The deficit is at least three, contradicting both the full shore at $b=11$ and the deficient shore at $a=11$. This includes the all-pairs case and gives comparison through cap eleven. In the least-failure setting of 77 the uniform two-unsignable-shore separator bound rises to **15**, and the lesser-rank-eleven case requires **17**. The unrestricted bridge remains open.

The new proof uses isolated exchanges on full and unextendible neighborhoods and then counts bare paths from a common set of centers. [RankEleven85.lean](RankEleven85.lean) verifies the arithmetic from the graph inequalities. [RankEleven §7](RankEleven.md#7-what-the-eight-label-and-pair-tests-give-directly) separately gives a simultaneous lift for the eight-label case. The original contact results below are conditional tools for other budgets and possible cuts.

**Paper theorem.** In the tight cut below, every safe $(a-1)$-set of the deficient shore misses at most **eight** rows. More strongly, every nine labels contain a subset $D$ with
$$
 f_B(D)=|D|-2,\qquad f_B(D-y)=f_B(D)\quad(y\in D),\qquad f_A(D)\ge2.
$$
One can take $3\le |D|\le9$, or **at most eight if $b=11$**. No union of two independent hits of the $A$-tops covers the $A$-rows of $D$. In particular the bipartite bound in [77 §4](../77-synthesis/Bridge.md) improves from nine to eight. If $b=11$, every eight-set avoiding such a $D$ has prescribed intersection sizes with neighborhoods of the high-degree witness vertices in $B$.

For **every** contact on either shore, its inclusion-minimal witness sets lie on explicit levels of the *opposite* shore. Every deletion on such a set preserves the opposite loss. Section 3 bounds their sizes by order. Section 4 forces witnesses back into specified families when a contact-union bound is tight. [Contacts](Contacts.md) gives joint trace tests, including repeated pairs, shared contacts and simultaneous row changes.

Section 5 gives an actual edge-critical graph with ranks $11,11$, fourteen labels, all 54 opposite contacts witnessed on pairs, and 31 deficient-side contacts requiring four labels. It separates these local tests from the order and unsignability requirements.

## 1. Setting and the exact test

Use a finite simple $K_4$-free host. Bare edges are in no triangle, all other edges are marked, and safety forbids bare pairs and triangles. Write $\rho$ for maximum safe size with ambient markings, top for a maximizer, and near for a safe set one smaller. Intrinsic safety on an induced restriction implies ambient safety. Write $M(r)=R(3,r+1)-1$, $M(0)=0$, $\Delta_j(r)=M(r)-M(r-j)$ and $\Delta=\Delta_1$.

Take the least failing cap $C$, order $M(C)+1$, minimum marked count and then **minimum bare count**, over all hosts of this order and cap at most $C$. Smaller-cap comparison is used only for order. There is no diameter, affordable deletion or signing assumption. We analyze the following subcase of [77 §4](../77-synthesis/Bridge.md).

* The partition is $A,Z,B$, with $A,B$ anticomplete and both unsignable. A good signing would split every triangle between the two signs. $Z$ is independent of size fourteen with only bare incidences.
* The actual shore ranks satisfy $a+b=C$, $\min(a,b)=11$. The orders are $M(a)-1,M(b)$ respectively and $M(C)=M(a)+M(b)+12$.
* Write $R_x=N_A(x)$, $P_x=N_B(x)$, with subscripts on sets denoting unions. Each row is host-independent. A hit meets every top on its shore.

For a shore $H$ of rank $r$ set
$$
 f_H(Y)=r-\rho(H-N_H(Y)),\qquad
 h_H(Y)=|Y|-f_H(Y),\qquad F_H(W)=\max_{Y\subseteq W} h_H(Y).
$$
Here $h$ is signed. The loss $f$ is monotone. All triangles of the two shores are internal and the markings within each shore are intrinsic. Thus $\rho(H\cup W)=r+F_H(W)$. For a fixed selection $Y$ of labels the two avoiding maxima can be combined freely. The exact cap test is
$$
 g(Y)=f_A(Y)+f_B(Y)-|Y|\ge0 \quad\text{for every }Y\subseteq Z. \tag{1}
$$
The same equivalence holds after simultaneous replacement of rows by any independent rows in their respective shores. It also holds with new shores of cap at most $a,b$, using the original budgets in the loss definitions and the **new intrinsic** shore graphs. The rows introduce no triangles. One must realize every inequality on the same pair of graphs.

The order of $B+x$ forces rank $b+1$, so $P_x$ misses a top and $R_x$ hits every top. If $I,J$ are **any** independent hits in $A$, they intersect. Otherwise install two adjacent points on those rows over $A$, giving order $M(a)+1$ at cap $a$ with all new edges bare. Installing two nonadjacent points instead forces a common near off $I\cup J$, even for $I=J$. Indeed only a selection of both sites could exceed $a$. Hence $f_A=1$ on all singletons and pairs. By (1), every pair of $B$-rows hits the $B$-tops. Their union contains an edge, since an independent hit could be added as a bare row over full-order $B$. In particular no $B$-row contains another.

## 2. Descent with the actual contact

Let $H$ be the shore containing $u$, and $K$ the other shore, with ranks $r,s$. For a contact $xu$, let $\mathcal W(x,u)$ be the sets of labels used by safe $(C+1)$-sets after erasing just $xu$ and recomputing marks. No triangle changes. The family is nonempty by the second minimum, and each witness contains both ends. Deleting either endpoint leaves a top of the original host.

**Exact representation.** A set $Y$ belongs to this family exactly when $x\in Y$, $u$ sees no other label of $Y$, $g(Y)=0$, and there exists a safe selection $S$ in $H$ with
$$
 |S|=r-f_H(Y)+1,\qquad S\cap N_H(Y)=\{u\}. \tag{2}
$$
Indeed dropping $u$ from the witness attains (1), so both remaining shore parts are maximizing. Conversely combine $S$, $Y$ and any maximizing selection on $K-N_K(Y)$. Dropping $x$ now shows
$$
 g(Y-x)=0,\qquad f_H(Y-x)=f_H(Y)-1,\qquad f_K(Y-x)=f_K(Y).
$$
The $H$ part gains at least one, the $K$ part loses nothing and the total gain can be only one. This gives the requested orientation for $u\in B$ and its reverse for $u\in A$. The scalar equalities alone do not specify $u$.

**Containment lemma.** Set $k=f_H(Y)=h_K(Y)\ge1$. On every $U\subseteq Y$, $S-u$ remains available, so $h_K(U)\le f_H(U)\le k$. If $x\notin U$, all of $S$ is available and the upper bound improves to $k-1$. Whenever $h_K(U)=k$, the same $S$ witnesses $xu$ on $U$, with any new opposite maximizer. Consequently any inclusion-minimal member of $\mathcal W(x,u)$ is globally minimal for $h_K\ge k$. More precisely, holding $S$ fixed, the minimal restrictions are exactly the minimal subsets attaining this threshold. For such a $D$,
$$
 h_K(D-y)=k-1,\qquad f_K(D-y)=f_K(D)\quad(y\in D). \tag{3}
$$
This follows by monotonicity of $f_K$ and strict threshold minimality. In particular every safe $(s+k)$-set of $K\cup D$ uses all of $D$. No contact to $K$ can be witnessed on that exact label set. Across all contacts on a fixed shore, the minimal members at each level form an antichain after duplicates are removed. Strict containment of minimal members requires strictly increasing levels.

For $H=A$, level one descends to the singleton. It occurs iff an $A$-top meets $R_x$ just at $u$, equivalently $R_x-u$ fails to hit. For $H=B$ no singleton is possible. Level one descends to a pair containing $x$ since $h_A$ equals one there. This is exactly a $B$-top missing $P_y$ and meeting $P_x$ just at $u$ for some $y\ne x$. See [Contacts §§1–3](Contacts.md) for simultaneous choices.

Let $L$ join labels whose two $A$-rows jointly contain an edge. If $L[W]$ is bipartite, the two color classes yield independent hits by row union, duplicating one if needed. Thus $f_A(W)=1$ for nonempty $W$. Every $A$-witness at level at least two requires an odd cycle. For a minimal $B$-witness with $f_A(D)\ge2$, (3) requires an odd cycle **after every one-label deletion**. The same conclusions hold with failure of the more general two-hit cover test.

## 3. Orders of all the minimal families

Write $H$ for either shore, $r$ for its rank and $e=M(r)-|H|$. Use [77 §1](../77-synthesis/Bridge.md) to fix **one** $q\in H$ with at least nine marked neighbors there, four of them independent. This is the earlier intrinsic witness input. Everything below works for each such $q$ separately. Put $d=d_H(q)$, so $9\le d\le r$, since neighborhoods are safe.

**Padding.** If $F_H(W)\le j$ with $1\le j<C-r$, add $j$ independent vertices to $H\cup W$, each adjacent precisely to all of $W$. There are no new triangles. A set using any new vertex avoids $W$ and otherwise the old cap applies. The new cap is at most $r+j$. With $z=|W\cap N(q)|$ we have
$$
\begin{aligned}
 |W|+j &\le e+M(r+j)-M(r),\\
 |W|+j+3 &\le e+M(r+j-1)-M(r)+d+z, \qquad d+z\le r+j. \tag{4}
\end{aligned}
$$
For the second line delete $q$ and all but the four independent marked neighbors from its neighborhood. An intrinsically safe set on the remainder is safe in the augmented graph and can take $q$. The deleted count is $d+z-3$, giving the claim by order alone.

For $j=1$ the order and degree bounds give
$$
\begin{array}{ll}
 F_B(W)\le1 &\Longrightarrow |W|\le\min\{\Delta(b+1)-1,b-3\}\le8,\\
 F_A(W)\le1 &\Longrightarrow |W|\le\min\{\Delta(a+1),a-2\}\le9.
\end{array} \tag{5}
$$
Indeed the return of [77 §1](../77-synthesis/Bridge.md) in the full-order unsignable graphs $A+x,B$ gives $\Delta(a)\le a-3,\Delta(b)\le b-3$. The two-block merge at $(a-1,b+1)$ gives $\Delta(b+1)\le\Delta(a)+11-\min(a-1,b+1)\le a-2$. Interchanging the budgets gives $\Delta(a+1)\le b-2$. No consecutive gap of five is used.

Any $A$-near avoiding all rows of $W$ forces $F_B(W)\le1$ by (1), and the order bound itself only needs $F_B(W)\le1$ without finding a common near. The analogous implication works from a $B$-near to $F_A(W)\le1$. In particular (5) tests every union of rows covered by two independent $A$-hits, even if the individual rows straddle the hits. If $b=11$ and $|W|=8$ in the first line, (4) forces
$$
 |W\cap N(q)|=12-d_B(q)
$$
for every indicated $q$ in $B$. Thus a single swap between such eight-sets preserves incidence at each of these vertices.

**Minimal demands.** Let $D$ be inclusion-minimal for $h_H(D)\ge k$, where $2\le k\le C-r$. Then
$$
\boxed{|D|\le e+\min\{M(r+k-1)-M(r)-k+2,\ M(r+k-2)-M(r)+r-3\}.} \tag{6}
$$
Apply (4) to each $W=D-y$ with $j=k-1$. This gives the first bound and initially the second with $r-2$ in place of $r-3$. At equality in the latter, $d+|(D-y)\cap N(q)|=r+k-1$ for **every** $y$. Since $d\le r$ and $k\ge2$, the count is positive. Constancy forces every label of $D$ adjacent to $q$. Thus $|D|-1\le r+k-10$. Equality would give $|D|-1=e+M(r+k-2)-M(r)+r-3\ge r+k-5$, impossible even using just one extra vertex per unit of rank. This proves (6). For $k=1$ the constancy argument is unnecessary and the minimal sets were identified in §2 for contact witnesses.

In particular every nine-set contains a minimal $h_B\ge2$ demand by (5). Its demand is exactly two by one-step monotonicity of $f_B$, and (3) holds by the same proof. Equation (6) gives $|D|\le\min\{\Delta(b+1),b-3\}$, proving the opening theorem. Every such $D$ must defeat the two-hit test. At level two for a $B$-contact use $H=A$ instead, giving $|D|\le\min\{1+\Delta(a+1),a-2\}$. In general (6) uses the shore **opposite** the contact. Also, any witness at all with $f_A(Y)=1$ has $|Y|\le8$ by (5).

## 4. Specifying where witnesses must occur

Let a common $A$-near avoid $R_W$. For each nonempty $X\subseteq W$ return $X$ to a safe set of
$$
 J=(B-P_X)\cup(W-X).
$$
In $B\cup W$ the cap is at most $b+1$, so $\rho(J)\le b+1-|X|$. All incidences of the returned labels are bare and avoided. Therefore
$$
 |P_X|\ge \Delta_{|X|-1}(b)+|W|-|X|. \tag{7}
$$
For a singleton this forces at least $|W|-1$ contacts. For a pair the usual lower bound $\Delta(b)$ gains $|W|-2$ extra points. The symmetric formula from a common $B$-near has right side $\Delta_{|X|-1}(a)+|W|-|X|-1$ for $|R_X|$.

Let $\ell$ be the slack in (7). For **any** $\ell+1$ vertices of $P_X$ reinstated in $J$, the order now exceeds $M(b+1-|X|)$. There is an intrinsically safe set of size $b+2-|X|$ there, which must use a reinstated vertex. Take it in the original host, together with $X$ and the specified $A$-near. This is a $(C+1)$-set whose only defects are the bare edges between $X$ and the selected reinstatements. In particular at equality, for each $u\in P_X$ private to $x\in X$, this gives an actual witness for $xu$ with
$$
 X\subseteq Y\subseteq W .
$$
The near is fixed in all these witnesses. A shared reinstatement yields several defects and does not by itself witness any one erasure. For $X=\{x\}$ at equality, every contact on that row is witnessed inside **every** applicable $W$ of size $|P_x|+1$. These are order-forced witnesses, independent of the second optimization.

**At eight labels.** If $F_B(W)\le1$ and $|W|=8$, the case $b=11$ gives the prescribed intersections in §3. If $a=11$, (4) and the shift force $\Delta(b+1)=9$, $\Delta(a)=8$. In this case every $q$ in $A$ having four independent marked neighbors in $A$ has $d_A(q)=11$ and no separator contact. Indeed returning $q$ in each $A+x$ gives $11\ge d_{A+x}(q)\ge\Delta(a)+3=11$. Any contact would force all fourteen, leaving $N_A(q)$ an $A$-near missing every row, impossible by (5). Now (4) on $A$ with this $q$ and $j=1$ improves the opposite bound to $|U|\le8$ whenever $F_A(U)\le1$. In particular no $B$-near can miss nine rows in that case.

[Contacts §4](Contacts.md) gives a minimum independent transversal test for every row, a simultaneous replacement test and an edit trading all contacts of one vertex for an opposite row.

## 5. What pair witnesses can do

Here is a finite **local** control. Every edge, even inside a shore, is critical. The graph is triangle-free, so all its edges are bare. Both ranks are eleven. It attains eight for the bipartite test and has non-singleton $A$-witnesses, while every $B$-contact has a pair witness.

Use cells $i=0,\ldots,7$ with labels $(i,0),(i,1)$ for $i<6$ and just $(i,0)$ otherwise. On $B$ take eleven independent edges. For each label take the endpoints indexed by the three bits of $i$ on the first three edges, one per edge. For $i<6$ also take endpoint $j$ on the private edge of cell $i$ for label $(i,j)$. Two edges are unused by the rows. On $A$ take one isolated point in all rows and five disjoint pentagons. Use the following entries in the first four pentagons, numbered consecutively from 1 to 5 on each, with 0 meaning no contact. The fifth is untouched.

| Pentagon / cell | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| 1 | 0 | 2 | 0 | 2 | 3 | 1 | 3 | 1 |
| 2 | 0 | 0 | 0 | 0 | 0 | 3 | 1 | 2 |
| 3 | 0 | 2 | 1 | 3 | 0 | 0 | 0 | 0 |
| 4 | 1 | 1 | 2 | 2 | 0 | 3 | 3 | 0 |

On a nonempty selection meeting $t$ cells, let $d$ count bit positions taking both values and $p$ count pentagons seeing all of $1,2,3$. Then
$$
 f_A=1+p,\qquad f_B=d+|Y|-t.
$$
Only the three consecutive deletions drop a pentagon rank, and only a matching edge with both ends forbidden drops a matching rank. The finite check below verifies $1+p+d\ge t$ and the individual erasures. A $B$-contact on a bit has a pair partner in the cell differing only in that bit. A private-edge contact has the other label of its cell. In either case a matching top can avoid the partner row while meeting the original row only in the prescribed endpoint. Cells $0,1$ against $2,4$ give the bipartition on eight labels.

This model has orders $26,22$ and signable shores. It fails (7) already at $|W|=8$ with singleton $X$, where four contacts fall short of seven. It shows why scalar tests, actual pair witnesses, edge criticality and the eight-label bound together do not replace the order hypotheses. No sharpness at first-failure order is claimed.

## 6. Comparison consequence and hand-off to 94

The row tests alone exclude any bipartite nine labels, or even nine rows covered by two independent hits. The follow-up excludes both orientations using the rank-eleven order bound, without needing a bipartite nine-set. There is no assertion of an available separator. The first open deficit question for the same argument is rank twelve.

For 94, use $d(11)=3$ in the deficit table of 77. For future budgets the inclusion-minimal $h_B\ge2$ sets give a hypergraph on the labels. Test its independent sets against (4) and the order part of (7), which only need $F_B(W)\le1$, recalculating the numerical thresholds at the new budgets. Use an actual common $A$-near for the lift in §4. For each row use [the single transversal family](Contacts.md#4-joint-changes) through **all** demand levels before assuming a cheaper row can be installed. The level-one $B$-contact question alone has a positive local model.

## 7. Scope and reproduction

The following checks cover the initial contact results. See [RankEleven §8](RankEleven.md#8-verification-scope-and-commands) for the additional proof and control.

**Lean.** [Critical85.lean](Critical85.lean) imports only `Std`. In `Erdos151.RamseyRelative.Critical85` take `Profile.left` and `right` to be the contacted and opposite avoiding ranks, and `n` to count labels. A `Lift` records the total and the two availability inequalities supplied by the actual selection (2). The reusable implication `all_deletions` says that if this lift admits no proper restriction with the same contacted selection size then every one-label deletion preserves the opposite avoiding rank. A restricted lift of the same size is realized by the original selection by §2. The module also proves the exact step, descent, minimality, singleton reduction and `threshold_test` for one common antitone replacement rank. The last four theorems check the order arithmetic, including the strict improvement in (6), given the stated degree, return and shift inequalities. Graph constructions, the identification of the rank inputs, the intrinsic witness theorem and Ramsey merges remain paper steps or prior inputs.

Compiled with Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). All ten axiom reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`. No finite result enters Lean.

**Finite control.** [check.py](check.py) uses only standard Python and constructs all 135 edges. It computes optima by include/exclude recursion and checks the cell formulas on all 16,384 subsets. It verifies actual witnesses for every erasure, checks the minimum $A$-witness sizes independently by disappearance of a color or the common point, and separately tests the $B$-pair criterion over all $2^{11}$ matching tops. Counts by minimum label size are 14 singletons and 31 fours on $A$, 54 pairs on $B$. This is an existence control, with no solver premise or computational exclusion of first failures.

From the repository root use the following commands with the compiler and `leanchecker` on `PATH`.

~~~bash
set -eu
p=RamseyRelative/Parallel/85-critical
python3 -B "$p/check.py"
tmp=$(mktemp -d)
(cd "$p" && lean -o "$tmp/Critical85.olean" Critical85.lean)
(cd "$tmp" && LEAN_PATH="$tmp" leanchecker --verbose Critical85)
(cd "$tmp" && LEAN_PATH="$tmp" leanchecker --fresh --verbose Critical85)
~~~

**Provenance.** Source `research/rr-77-synthesis` refreshed at `2769369847204c86047042aa5c5c99864268f210`, the published reference and actual base. No later source change was present at the publication check. Direct Git transport failed TLS verification. The GitHub connector supplied the commit, trees and blobs for an isolated path checkout and the new branch `research/rr-85-critical` at that exact commit. There was no existing branch or destination directory. The only additions are here. Earlier material was read at separate pins without merging.

| Directory under `RamseyRelative/Parallel/` | Pin | Reads |
|---|---|---|
| 77-synthesis | `2769369847204c86047042aa5c5c99864268f210` | README, Bridge, Checks, Cut77 |
| 37-descent | `79be93ee8aaaa694c942c6a3cce9547424869259` | README |
| 61-critical | `65c7c0d59dff685cf7f57bc167385a6d3b358608` | README, Double, Rank |
| 62-component | `ceac67b2c8108d0a61ed51ccf066d4833bc597e2` | README |
| 63-cuts | `d14140d844702593c9aad92b248ca8e4cbdc2b38` | Cuts |

~~~bash
base=2769369847204c86047042aa5c5c99864268f210
git fetch --no-tags origin refs/heads/research/rr-85-critical
tip=$(git rev-parse FETCH_HEAD)
git log --format='%H %P' "$base..$tip"
git diff --check "$base" "$tip"
git diff --name-status "$base" "$tip"
git diff "$base" "$tip"
~~~
