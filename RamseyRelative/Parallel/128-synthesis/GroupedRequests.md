# Using all Ramsey vertices for grouped requests

**Theorem.** A group of $b$ paired requests can supply **$M(b)$ sites** when one row per pair can be combined and the other rows avoid those combined rows. The other rows may intersect each other and have edges between them. No label vertices have to be reserved outside the output. Nested groups give an exact matching formula for the best net gain from a hierarchy. It forces representatives for failures of joint compatibility at every scale simultaneously.

The construction strengthens the [reserved-label bound](ReturnSlots.md#2-a-recovery-theorem) under a second-row hypothesis and the [joint pool bound](JointPool.md) under a compatibility hypothesis. The last section separates the prices on one designated pool, with all edges marked.

## 1. Full order for one group

Use one four-clique-free graph $G$ of safe rank $C$, with $M(b)=R(3,b+1)-1$. Fix an independent pool $I$ of size $p$ and $1\le h\le C-p+1$. Open a set $O$ of vertices, leaving $H=G-O$. A test is an intrinsically safe $T$ in $H$ of size at least $h$. A label $i\in I\cap O$ blocks $T$ if $T+i$ is unsafe in the original graph.

For $B\subseteq I\cap O$ of size $b>0$ require two independent rows $P_i,S_i$ in $H$ per label. Each row must meet every test blocked at its label. Require
$$
 P_i\cap P_j=\varnothing\ (i\ne j),\qquad
 P=\bigcup_{i\in B}P_i\ \text{independent},\qquad
 P\cap S_i=\varnothing\ (i\in B).                                    \tag{1}
$$
Call this group feasible. Restriction to any subfamily is feasible on the same exterior. At size one this is exactly the paired test. A label blocking no test can use empty rows.

Take **one** triangle-free graph $Q$ on $M(b)$ vertices with independence number $b$, and a maximum independent set $L=\{l_i:i\in B\}$. Install every vertex of $Q$ with these contacts into $H$:

* $l_i$ sees $S_i$.
* Each $v\notin L$ sees the union of the $P_i$ with $l_i$ adjacent to $v$ in $Q$.

All new edges are bare. Every row is independent. Adjacent sites outside $L$ have no common label neighbour and their rows are disjoint. Across an edge to $L$ use the last part of (1). Thus old safety is unchanged. In fact (1) can be relaxed for a fixed $Q$ whenever the individual site rows are independent and disjoint across site edges.

For an independent selection $J$ in $Q$, let $D(J)$ consist of the indices of the labels in $J$ or adjacent to $J$. All labels outside $D(J)$ may join $J$, giving
$$
                  |J|+b-|D(J)|\le b.
$$
When $J$ accompanies a test $T$, every index in $D(J)$ is unblocked. A selected label avoids its second row on $T$ and a selected nonlabel avoids every primary row it uses. Hence $|J|$ distinct old labels can return. This is the extra step that permits keeping all the vertices of $L$. The count is optimal among triangle-free site graphs required to have independence number at most $b$.

## 2. Price for an arbitrary partition

Take disjoint feasible groups $B_j$ of sizes $b_j$ and a disjoint set $A$ of $a$ unconditionally returnable pool labels, all in $O$. Here returnable means blocking no test. Use the same $H$ for everything. Write $X=O-(A\cup\bigcup_j B_j)$. Use separate site graphs with no edges between groups. No row compatibility across groups is needed. On a test all the returns coexist by independence of $I$. Below the threshold the selected size is at most $C-p+\sum_j b_j\le C-a$.

In a [minimum-marked first failure](StructuralGuide.md) the output has order $M(C)+1-|O|+\sum_j M(b_j)$ and cap at most $C-a$. Thus
$$
 |X|\ \ge\ \Delta_a(C)-a+\sum_j(M(b_j)-b_j)+1                     \tag{2}
$$
for $a>0$, and also for $a=0$ when $O$ touches a mark. With $a=0$ the weaker version without the final one always holds, by trimming surplus order through a marked vertex if necessary.

For example in any [joint pool opening](JointPool.md#1-common-opening-and-actual-rows) with $d$ doubled labels and $a>0$, set
$$
                s=|X|-d-\Delta_a(C)+a-1.
$$
On the doubled labels join two whenever **some** choice of their rows passes (1) in that same exterior. This graph has matching number at most $s$, since $M(2)=5$ by the pentagon and the six-point Ramsey bound. Choices for different matching edges coexist. At equality $s=0$ even one such pair is impossible. More generally any disjoint feasible groups among the doubled labels satisfy $\sum_j(M(b_j)-2b_j)\le s$. The unused labels still give two sites each.

## 3. A matching at all levels of a hierarchy

Take any rooted forest of nested subsets of $I$. Roots partition $I$, children partition their parent and leaves are singletons. Each node $B$ receives a bonus
$$
                    w_B=M(|B|)-\sum_{J\text{ child of }B} M(|J|).
$$
These are positive by [gluing](AdjacentClasses.md#1-choosing-the-pairs) for branching nodes, and two at leaves. Unary nodes of weight zero can be omitted.

Optionally put a return node above each root $B$, testing that every label of $B$ blocks no test, with integer bonus $r_B\ge0$. For any collection $\mathcal A$ of roots carrying return bonuses, with $a=\sum_{B\in\mathcal A}|B|>0$, require
$$
         \sum_{B\in\mathcal A}(M(|B|)+r_B)\le\Delta_a(C)+\epsilon.    \tag{3}
$$
Use all subsets of the tagged roots in this condition. Two choices illustrate the scale.

* If $p\le C/2$, take $r_B=|B|+1$ and $\epsilon=0$. Merge the ranks of the tagged roots successively into $C-a$, using the [ordinary merge](RainbowContacts.md#1-paying-for-every-subpool). Every increment $b$ is at most the current rank and gains at least $M(b)+b+1$.
* For arbitrary $p$, tag roots with $M(b)<5b$ by $r_B=5b-M(b)$ and take $\epsilon=2$, using $\Delta_a(C)\ge5a-2$. On singleton roots this gives exactly the charged matching of JointPool.

The second choice gives matching deficiency at most one by the extra unit in (2).

### The exact identity

For each node $B$ (including any return node) list the inclusion-minimal sets $W\subseteq V(G)-B$ for which its test fails on $G[W]$. Blocking is always computed in $G$, intrinsic safety in $G[W]$. Success persists under induced deletion by restricting rows, since a safe set on the smaller graph was safe on the larger one. Thus for $B\subseteq O$, success on $G-O$ is equivalent to $O$ meeting every listed set. This gives a finite support definition including actual tips without assuming a common choice of independent rows in separate graphs. The empty graph passes since $h\ge1$.

Independently project each occurrence of a listed set to one of its points. Make $w_B$ left copies of a node (or $r_B$ at a return node), each adjacent to **all points of $B$** and all the projections of that node. Every physical vertex is a unit right vertex. Let $m_\pi$ be the matching number and $N$ the total left count.

For a fixed opening $O$ call a node successful if $B\subseteq O$ and it passes on $G-O$. Define $V(O)$ as the sum of the bonuses of all successful nodes. Then
$$
                \max_\pi (N-m_\pi)=\max_O\big(V(O)-|O|\big).        \tag{4}
$$
Indeed for any Hall set take $O$ to be its right neighbourhood. All represented nodes are successful, giving the upper bound. Conversely fix $O$ and project all occurrences of successful nodes into $O$. Their copies have at most $|O|$ neighbours. This proves (4) by Hall deficiency, independently of Ramsey order.

Success propagates downwards, including from a return node by the empty rows. Thus $V(O)$ telescopes. The highest successful nodes are disjoint. Each ordinary one contributes its full $M(b)$ and each return node contributes $M(b)+r_B$. Although different levels may have incompatible row choices, only the highest ones are installed. Use (2) and (3) to conclude
$$
                        N-m_\pi\le\max(0,\epsilon-1).              \tag{5}
$$
All ordinary copies can be saturated simultaneously even when return bonuses allow a deficit, by first matching those copies and then augmenting. Without tags a single root of size $p$ therefore gives **$M(p)$ distinct representatives**, with two reserved for each individual obstruction and the other quotas assigned to the precise merger levels. At most $p$ right points belong to the pool. The supports themselves need not be disjoint.

There is also a version without automatic neighbours when all labels are marked. Omit the pool neighbours supplied for free at each node, retaining only its projected supports. Give each leaf one copy instead of two and leave all other ordinary bonuses unchanged. Then any nonempty Hall set of ordinary copies has at least one more neighbour than its size. To see this, open its neighbours together with all labels of represented nodes. If $q$ labels were added or already present among these nodes, downward closure contributes the $q$ missing leaf units in the original accounting. The opening costs at most the neighbourhood size plus $q$. Inequality (2) with its strict unit proves the claim, using only ordinary nodes. Thus a matching of $M(p)-p$ copies for a single root survives any one-point veto. Representatives may still be labels of other nodes through actual supports.

### Optimizing the return set and the partition together

For a fixed pool and threshold, define $g(O)$ by the following maximum. Choose disjoint subsets of $O\cap I$, consisting of one optional unconditionally returnable set $A$ and any number of feasible groups $B_j$ on $G-O$. Leave any unused labels unassigned. Maximize
$$
              \sum_j M(|B_j|)+f(|A|),\qquad
 f(0)=0,\quad f(a)=\Delta_a(C)+1\quad(a>0).
$$
There is an exact version using just **one** tagged root per hierarchy, or none:
$$
 \boxed{\displaystyle
    \max_{O}\big(g(O)-|O|\big)
      =\max_{\text{hierarchies},\,\pi}(N-m_\pi).}                    \tag{6}
$$
Give the tagged root of size $a$ the bonus $f(a)-M(a)$, positive by disjoint union. This choice has $\epsilon=1$. Every highest-successful-node solution is allowed in $g(O)$. Conversely put the maximizing sets themselves at the roots, tag just $A$ when nonempty, and complete the forest with unused singleton roots. Refining each root to singletons gives at least the proposed value by downward closure. Apply (4) in both directions. No equality between optimizers on different exteriors is needed.

Thus a **positive** deficiency in (6) constructs a reduction. In a first failure the common value must be zero, since the empty opening gives zero. An untagged nonempty equality touching a mark also suffices for descent. This identity describes a specified family of constructions. It does not make the search over hierarchies or projections polynomial.

## 4. Locating the missing gain in a fixed opening

Keep the opening of section 2 with $a>0$ and $d$ individually feasible doubled labels. Fix **any** orientation $(P_i,S_i)$ of each legal pair. On the $d$ labels choose any hierarchy. For each internal node list all conflicts between distinct labels $i,j$ below it:

* the singleton $x$ for $x\in P_i\cap(P_j\cup S_j)$, using both orders of the labels,
* the pair $xy$ for an edge with ends in $P_i,P_j$.

Project each listed conflict arbitrarily to one endpoint. Give node $B$ its $w_B$ copies with those projected neighbours only. Then a matching covers all but at most $s$ copies, with $s$ from section 2. Indeed, given a Hall set, delete its entire right neighbourhood $Z$ from $H$. All represented nodes now satisfy (1) on the restricted rows, and all earlier tests remain valid since induced deletion can only remove selections. Install the highest represented nodes simultaneously, doubling the other labels separately. In each installed group the gain over separate doubling is $M(b)-2b$, the sum of **internal** bonuses in its subtree. Thus the Hall set has size at most $s+|Z|$ by (2).

For a single root this gives $M(d)-2d-s$ distinct projected contact points whenever positive. They come from the same oriented rows in the same exterior. Contacts may repeat as lists at different levels. In particular the union of all conflicts must have cover number at least this large, since one can project consistently to a cover. This bound holds for every orientation, including ones chosen to minimize the cover.

At $h=1$ finding orientations for the full group has a simple exact test. An original bare neighbour in $H$ of a label prevents even an individual pair. Otherwise take the endpoints of link edges selectable in $H$, separately for each label. These are exactly the edges with a supporting tip in $H$. The two rows must take opposite ends on each such edge. Hence the graph induced by each active endpoint set must be bipartite and a component has one flip. Unused contacts can be discarded. Any point active at two labels must be secondary at both. An edge across active sets forbids putting both ends in primary rows. These pins and binary clauses are also sufficient for (1). At larger thresholds this test remains sufficient but the selections can supply other ways of meeting the demands.

## 5. A separation at threshold one

Choose arbitrarily large $b$ at which $M(b)/b$ is a running maximum, with ratio at least $13/4$. Such indices exist by the [unbounded ratio argument](ReturnSlots.md#2-a-recovery-theorem). Write $q=\lfloor M(b)/b\rfloor-1$. Then $q\ge2$ and for every $1\le j\le b$,
$$
                          qj>M(j)-2j.                               \tag{7}
$$

Use $b$ independent labels $u_i$. At each label take $q$ disjoint five-cycles and two further disjoint edges. Give each of these base graphs two universal tips, the label and a fresh tip private to that base. Write $y_i,z_i$ for the ends of the first private base edge. Join the $z_i$ along a five-cycle on five indices and give each added edge its own fresh tip. Use $b\ge5$. All edges are marked. Triangles consist only of base edges with one of their two tips or added edges with their own tip, so there is no four-clique.

Use the designated pool and $h=1$. Even one row at a label requires at least one deletion per five-cycle, because an intact cycle with its private tip would require an independent vertex cover. Each return requires at least $q+2$ deletions, one per base. These bills add across labels. Consequently every subpool passes the linear prices $4a+d$ and even the earlier $M(j)-2j+1$ deletion price for $j$ individually covered labels by (7). This comparison concerns the indicated tests on this pool.

Now delete the $qb$ private cycle tips. All cycle edges become bare. The only remaining blocking pairs per label are its two private base edges. Take one end of each in the primary row, choosing $y_i$ on the first, and both opposite ends in the secondary row. Condition (1) holds. Two disjoint common rows for all labels cannot both meet every pair, since they would bipartition the added five-cycle. Yet the full construction supplies $M(b)$ sites after opening $(q+1)b\le M(b)$ points, giving strict mark descent at equal or greater order. Reserving the labels costs $b$ sites and falls short by (7). This is a below-order control and makes no claim about other openings or larger thresholds.

[Checks](grouped_requests.py) test the site calculation, the matching identity and the separation. The remaining question is whether some choice of pool and hierarchy forces a profitable opening in an actual first failure. The results are symbolic paper proofs.
