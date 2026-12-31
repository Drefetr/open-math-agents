# Returns and local pairs in one matching

**Result.** Fix any independent pool of $p$ labels in one first failure. Each label has two lists of obstructions on actual large safe selections. The first records a blocked return. The second records failure of two disjoint independent rows to meet all the blocking selections. Project each obstruction to **any one** of its supporting vertices. There is a matching of size at least $4p-1$ to distinct physical vertices, with one compulsory representative per label from the second list and three more per label from the first list except for at most one missing unit in total.

Accounting explicitly for labels removed as part of the opening gives an exact mixed deletion formula for the matching deficiency. The proof combines [local pairs](LocalPairs.md) and [the return flow](PoolRounds.md#5-exact-price-of-changing-the-pool). An all-marked family separates the joint test from the two separate linear prices. No uniform choice of a profitable pool is proved here.

## 1. Common opening and actual rows

Use the [first-failure hypotheses](StructuralGuide.md) at cap $C$. Let $I$ be an independent set of size $p>0$. Fix a threshold $1\le h\le C-p+1$. The largest allowed threshold gives the fewest tests. Assign disjoint sets $A,D\subseteq I$ to return and double respectively. Delete an additional set $X$ disjoint from $A\cup D$, possibly including other labels. Write $a=|A|,d=|D|$ and
$$
                  H=G-(A\cup D\cup X).
$$
Test every intrinsic safe $T$ of $H$ of size at least $h$. Say $i$ blocks $T$ if $T+i$ is unsafe in the **original** graph. Thus $T$ contains an original bare neighbour or both ends of a link edge at $i$.

* For $i\in A$ no tested $T$ may be blocked at $i$.
* For $i\in D$ require two disjoint independent vertex sets of $H$, each meeting every tested $T$ blocked at $i$. They may depend on $i$ and on the common deletion but must work for all its tests.

Give each doubled label two adjacent sites joined to their respective rows. There are no edges between different pairs. Every new edge is bare. A selected site permits its label to return to the old part $T$ whenever $|T|\ge h$. All these labels and $A$ can join simultaneously since $I$ is independent. For $|T|<h$ even using $d$ sites gives at most $C-p+d\le C-a$. Hence the output rank is at most $C-a$ and its order is $M(C)+1-a+d-|X|$.

For $a>0$ this proves
$$
                 |X|\ge d+\Delta_a(C)+1-a\ge d+4a-1,                \tag{1}
$$
using the [symbolic bound on every jump](RainbowContacts.md#1-paying-for-every-subpool). For $a=0$ we have $|X|\ge d$, strictly if $D\cup X$ touches a mark and $d>0$. Indeed an output of greater order with no increase in marks can always be restricted to original order, deleting a marked vertex first if necessary. At equal order the loss of any mark suffices.

For fixed roles the proof even allows $h=C-a-d+1$ when $a+d>0$. For the matching theorem keep a single common threshold. These row tests are sufficient for rank control. They describe exactly the stated pointwise return requirements, which can be stronger than rank control alone.

## 2. Supports with all witnesses present

Build lists once for each $i\in I$ in $G-i$. Use its intrinsic safe sets $T$ of size at least $h$ blocked at $i$ in $G$. For every edge inside $T$ choose a supporting tip in $(G-i)-T$, including every possible combination as separate choices. Let $W(T)$ consist of $T$ and the chosen tips. A selection survives any further induced deletion that misses one of its supports. Conversely if it is still safe it has such a surviving support. This uses the fact that its internal edges do not change, and a lost last tip makes a selected pair bare.

Write $\mathcal R_i$ for all these supports. Write $\mathcal D_i$ for the following unions of supports. Take an inclusion-minimal family of these selections admitting no two disjoint independent sets each meeting every member. For each member choose one support and take the union. Include all choices and all such families.

The independence test uses only the induced graph on the union of the selections. Indeed any candidate rows can be restricted to that union. Thus a surviving union is still an obstruction, and any failure after deletion supplies a surviving union by minimality and reselection of tips. In particular the role tests of section 1 hold exactly when
$$
 A\cup D\cup X\text{ hits every member of }
          \bigcup_{i\in A}\mathcal R_i\ \cup\
          \bigcup_{i\in D}\mathcal D_i.                             \tag{2}
$$
Other labels can occur as points or tips of these supports. They must be charged only if actually removed. A contradictory family at a label with no bare neighbours necessarily activates an odd cycle. Choose one blocking edge per member. If the graph induced by all chosen ends were bipartite, its shores would be the required rows. The converse need not hold since the rows may use other points of the selections.

At $h=1$ one may restrict to singleton bare contacts and selectable link edges. Every larger test contains such a smaller one with a surviving support. The double test then requires no surviving singleton and bipartiteness on the active endpoints. This recovers the local parity test for independent labels. At large $h$ even a surviving odd cycle may have two rows elsewhere hitting the relevant selections.

## 3. Exact matching deficiency

For each occurrence in each list independently project to a single point of its support. Denote the resulting neighbour sets by $R_i,D_i$ respectively. Give every physical vertex of $G$ capacity one on the right. Use two related bipartite graphs.

| Graph | Ordinary copies per label | Compulsory copies per label |
|---|---|---|
| Direct | three with list $R_i$ | one with list $D_i$ |
| With opening costs | three with list $R_i\cup\{i\}$ | two with list $D_i\cup\{i\}$ |

In the second graph the extra unit on each side of the count pays for removing the label itself. Let $m_\pi$ be its matching number. Write $c_h(A,D)$ for the minimum $|X|$ in (2). Then
$$
 \boxed{\ \max_\pi(5p-m_\pi)=
       \max_{A,D\subseteq I,\ A\cap D=\varnothing}
            \big(4a+d-c_h(A,D)\big).\ }                             \tag{3}
$$
This identity is combinatorial and does not need Ramsey order. The empty choice gives zero.

**Proof.** For any Hall set of copies put in $A$ those labels represented by an ordinary copy, and in $D$ those represented only by compulsory copies. Its right neighbourhood contains $A\cup D$ and hits every support for the specified roles. Removing $A\cup D$ from that neighbourhood gives a valid $X$ by (2). Thus the deficit is at most
$$
                5a+2d-(a+d+c_h(A,D)).
$$
For the reverse inequality take optimal roles and a minimum $X$. Project every listed support needed for these roles to a point in the hit $A\cup D\cup X$. At a returned label also project every compulsory support into that hit, which is possible since it contains an ordinary support as a subset. Take all five copies at returned labels and the two compulsory copies at doubled labels. Their neighbourhood lies in the hit, proving the reverse bound by Hall deficiency.

In the direct graph the same upper bound on deficit holds. For the analogous Hall set its neighbourhood has size at least $c_h(A,D)$, since after discarding any labels in $A\cup D$ it still pays for the extra deletion. The set has at most $4a+d$ copies. Equality in (3) uses the second graph because an internal tip might already have been removed for free by the choice of roles.

**First-failure consequence.** By (1) the deficiency of either graph is at most one for every projection. A set with no ordinary copies has nonpositive deficiency by the $a=0$ bound. Hence all compulsory copies can be matched together and then augmented to maximum cardinality without exposing any previously matched left vertex. In particular in the direct graph one representative per label is guaranteed from the obstruction to **two** rows. The right points are distinct, but a representative may be another label. The entire supports need not be disjoint.

At deficiency one for a fixed projection, all deficient Hall sets have a common ordinary copy. Indeed the deficiency function is supermodular and the intersection of two sets of deficiency one again has deficiency one. The roles of any such set have $a>0$,
$$
 \Delta_a(C)=5a-2,\qquad c_h(A,D)=4a+d-1 .
$$
The constructed output for a minimum hit therefore has order exactly $M(C-a)$ and rank exactly $C-a$ by strict growth and smaller-cap comparison. These conclusions refer to one common opening even when both kinds of label occur.

## 4. What equality forces in the same remainder

Assume the output fills $M(k)$ at $k=C-a<C$, where $a>0$ and $k\ge1$. Require **$h\le k-d$**, automatic if any pool label is left out of $A\cup D$. Fix the common deletion. Let
$$
             Z=\{x\in X:N_G(x)\cap(A\cup D)=\varnothing\}.
$$
Take **any** simultaneous choice of legal row pairs and any independent set $R$ of $H$. There is an intrinsic safe $T$ of $H$ missing $R$ with the following properties. Write $D_0(T)$ for the labels of $D$ that do not block $T$.

* $|T|\ge k-d$ and $T\cup A\cup D_0(T)$ is an original maximum.
* Each label of $D_0(T)$ has a row missing $T$. Both rows at every other doubled label meet $T$.
* Every point in $Z\cup(D-D_0(T))$ blocks this same $T$. For any independent subset $B$ of these points, hitting all their blocking contacts inside $T$ costs at least $|B|$ old points.

**Proof.** Add one vertex on row $R$ to the output. All its edges are bare. Smaller-cap comparison forces a safe $(k+1)$-set, so the output has a maximum missing $R$. Its old part $T$ has size at least $k-d\ge h$. Hence the maximum projects with $A$ to an original maximum. All unblocked labels must occur, since a missing one could be inserted. Points of $Z$ cannot join and have no contacts to the returned or doubled labels. Thus all their blockers lie on $T$. If a deletion inside $T$ of size below $|B|$ cleared the contacts for $B$, insert $B$ together to exceed $C$. This proves the assertion.

In particular in the threshold range above, no independent set in $H$ hits all these joint witnesses. This holds even if the deleted points are not mutually independent. Each single deleted point in $Z$ must resist one row on these witnesses, a stronger requirement than the failure of a pair of rows on the full test family.

## 5. Why the prices must be coupled

Here is an all-marked separation at the graph-only threshold $h=1$. It tests the linear prices in (1), without imposing first-failure order. One module has two independent labels $u,v$.

* Make four disjoint base graphs $B_j$, two five-cycles and two single edges. Join $u$ to every base point. Give each $B_j$ a second universal tip $w_j$ of its own.
* For each $j$ make a new five-cycle $K_j$ with $w_j$ and four fresh points. Join both $v$ and a fresh private tip $z_j$ to every point of $K_j$. There are no other edges.

The pieces intersect only at individual vertices along the indicated contacts. Directly, the links of $u,v$ are the disjoint base graphs and the four new cycles respectively. At $w_j$ the base is separated in the link from its two cycle neighbours and the tips of the new cycle. Each $z_j$ has a five-cycle link. At a base point or a fresh cycle point the link is complete bipartite between its tips and its neighbours in that base or cycle. This verifies four-clique-freeness, and every edge lies in a triangle.

For pure returns both labels together have eight disjoint ordinary supports. Use one base edge and $w_j$ for $u$ in each group, and a fresh-fresh edge of $K_j$ and $z_j$ for $v$. Each alone has four. For pure doubling, $u$ requires at least two deletions and $v$ at least four. Indeed each intact five-cycle with its other tip has all its edges selectable when its label is opened. Two disjoint rows meeting every such pair would bipartition the cycle. These lower bounds work also when the other label is opened.

Now return $u$ and double $v$. Deleting just the four $w_j$ makes all base edges bare, and leaves the link of $v$ a union of paths. Their two shores work simultaneously. This costs exactly four by the ordinary supports at $u$. Thus $4a+d-|X|=1$ per module. For $t$ disjoint modules use all $2t$ labels. Every pure return test has cost at least $4a$, every nonempty pure doubling test costs at least $d+1$, yet the mixed deficiency in (3) is exactly $t$. For the upper bound add the module bounds, using at least four deletions in either mixed orientation. At threshold one all the required contacts have witnesses within their module. The example separates the two tests even though all edges are marked. It is not a control for a stronger choice of threshold.

**A strict threshold effect.** Give an odd cycle of length $2j+1$, $j\ge2$, two nonadjacent universal tips and take just one tip as the pool. All edges are marked. The cycle alone attains rank $2j+1$, since a selection with tips can take at most $j$ cycle points. After opening the label the only selection at threshold $C$ is the whole cycle. Two distinct singleton rows on it suffice. At threshold one each cycle edge is selectable and blocked, so no two disjoint independent rows work. This is a local control below first-failure order.

[Checks](joint_pool.py) test supports, projections, simultaneous row decoding and the separation. The outstanding step is to force mixed deficiency at least two, or exploit the simultaneous matchings when every independent pool passes. No existence of such a pool has been established.
