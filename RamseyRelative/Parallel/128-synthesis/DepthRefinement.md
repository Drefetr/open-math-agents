# Fixed-cap refinement and alternative pivots

**Main result.** At the full cap, choose the largest proper label count attaining excess one over **all** openings and depths. Such a state exists in any minimum-marked first failure. Its surviving graph must resist every fixed-cap refinement, including ties. This gives a lower bound on the cost of breaking simultaneous pivot obstructions. At the zero-label endpoint the bound transfers to **every pair of pivots in the original graph**. The two pivots must be blocked by one common surviving maximum after any independent row is prescribed.

The constructive converse uses several alternative pivots for each new label and one common deletion across all groups. It repairs an unbounded family even though individual pivots cannot supply the required rows. This continues [Marginal prices](MarginalPrices.md) and [Coupled traces](CoupledTraces.md). The general statements are paper proofs, with [finite checks](depth_refinement.py).

## 1. Moving on the full surface

Let $G$ be a finite simple $K_4$-free graph at safe cap $C$. Open a set $A$ touching a mark, including any preliminary deletions, and recompute witnesses in $F=G-A$. Colour some independent set $I$ with at most $k$ labels. Write $q(T)$ for the number of represented labels in $T$. A state at $(l,k)$ has $c=l+k\le C$ and satisfies
$$
                    |T|-q(T)\le l
$$
for every safe $T$ of $F$. The deficit is $d(T)=l-|T|+q(T)$. Use $M(c)=R(3,c+1)-1$, $M(0)=0$, and $\Delta_j(c)=M(c)-M(c-j)$. Put
$$
 L(k)=M(k)-k,\qquad E=|A|-\Delta_{C-c}(C)-L(k).
$$
In a minimum-marked first failure of order $M(C)+1$, $E\ge1$ by the [site construction](CoupledTraces.md#2-one-family-for-all-deletion-budgets). Indeed the $L(k)$ sites leave cap at most $c$. At smaller cap use the comparison, and at full cap trim any excess order and use strict mark loss. Include $(C,0)$, the depth-zero starting state, for which this inequality simply says $|A|\ge1$.

A refinement $(l,k)\to(l-j,k+j)$ keeps $c$ fixed and releases
$$
               R_k(j)=L(k+j)-L(k)=\Delta_j(k+j)-j\ge j,             \tag{1}
$$
by adjoining $j$ disjoint edges. Spending $t$ more deletions gives excess $E+t-R_k(j)$. A contradiction needs $t\le R_k(j)-E$. Preserving the current excess only needs $t\le R_k(j)$. These thresholds differ even for the initial state.

More generally a feasible move to $(l',k')$ with net deletion cost $t$ changes the excess by
$$
                  t+M(l'+k')-M(l+k)-L(k')+L(k).
$$
Thus a sequence of withdrawals, reinsertions, new assignments and refinements can be priced at its endpoints. No monotonicity of Ramsey increments is used.

## 2. Exact tests with tight selections

For a one-step refinement one may introduce a fresh independent row disjoint from and anticomplete to $I$, or split a class. One may also combine both. Move a subset $D$ of a single old class $J$ to the new label and give this label to a fresh compatible row $U$. For $k=0$ take $J=D=\varnothing$. The label count never decreases. It increases by one precisely when
$$
 T\cap(D\cup U)\ne\varnothing,\qquad
 T\cap J=\varnothing\ \text{or}\ T\cap(J-D)\ne\varnothing .
$$
Both conditions are required. Only tight selections must gain. For a pure split, every tight selection must see both parts. For a pure fresh row it must meet $U$.

For an arbitrary fixed reassignment to $k+j$ labels write $q'$ for the new count. Collect the old safe selections for which
$$
                         d(T)+q'(T)-q(T)<j.                        \tag{2}
$$
For each such selection include **every** support consisting of $T$ and one actual witness in $F$ for each edge in $T$. The least further deletion cost for that assignment is exactly the transversal number of these supports. Indeed an old selection survives just when some support survives. Restrict the assignment to undeleted points. If the assignment is chosen after deletion the same test applies by leaving the deleted points unlabelled in advance. This accounts for changes of witnesses, including newly bare edges. For a monotone refinement only deficits below $j$ need testing. An unrestricted reassignment can also damage loose traces.

## 3. A common state resisting moves in both directions

Assume a minimum-marked first failure. Fix $c=C$ and allow **all** openings touching a mark. Choose the largest $k$ with $l=C-k\ge1$ and $E=1$. This exists since opening any single marked vertex gives $(C,0)$ at excess one. The exclusion of $l=0$ matters. At that endpoint the survivor must itself be independent with distinct labels on all points (every pair is either safe or a bare edge, and all singleton selections must be labelled). Merely retaining an independent $C$-set would give a degenerate tie.

**Size restriction.** If $k>0$, withdrawing all labels by deleting $I$ gives a valid state at $(l,0)$. Hence
$$
       M(C)-M(l)-M(k)+k\le |I|\le C.                              \tag{3}
$$
For $k\ge l\ge1$ the inherited [ordinary merge](../111-synthesis/Bridge.md#2-global-constructions-and-reusable-outputs) gives $M(C)\ge M(k)+M(l)+l+1$ since $C\ge13$. This contradicts (3). Thus $k<l$ and the reverse merge gives $|I|\ge2k+1$ when $k>0$. In particular the proper surface still has room for a one-step move. More generally the [withdrawal and reinsertion estimates](MarginalPrices.md#4-reinsertions-and-a-global-minimum) must hold from this very state, with the non-strict price inequality for every target. This follows because no target has excess below one. For example deleting the $i$ smallest classes forces $\Delta_i(C)-\Delta_i(k)\le\lfloor il/k\rfloor$ for $1\le i\le k$.

**Strict upward price.** For every $1\le j<l$, every feasible reassignment at $(l-j,k+j)$ must cost at least $R_k(j)+1$ additional points. Otherwise it contradicts first failure or ties at a larger proper $k$. This applies even to changes of opening with the same net cost, provided the new opening touches a mark. In particular the transversal in §2 must cost at least $R_k(j)+1$ for every proposed reassignment. The argument uses one largest full-cap index. It does not identify that state with a smallest minimizer on another curve.

## 4. Buying several alternative pivots per new label

Use an arbitrary state of §1. Choose $j$ disjoint nonempty groups $X_i$ of unlabelled vertices of $F$, with **no edges between different groups**. Inside a group edges are allowed. Put $X=\bigcup_i X_i$. On $F-X$ prescribe $j$ new rows $U_i$, pairwise disjoint and disjoint from the old labels, with the combined old and new row independent. A further common deletion $Y$ may meet the new rows. Use surviving row points only.

For $x\in X_i$, its possible blockers are the following sets outside $X$, evaluated in $F$.

* A single vertex joined to $x$ by a bare edge.
* Both other vertices of a triangle containing $x$.

For each group form a family $\mathcal B_i$ by choosing one blocker per pivot in the group. Keep the union $B$ only when it avoids $U_i$ and is safe in $F-X$. Attach one actual witness in $F-X$ for **every** edge inside $B$, including edges between different blockers. Include all such choices. These supports have size at most $2|X_i|+\binom{2|X_i|}{2}$. They may be pruned further by requiring that $B$ extend to a safe selection in $F-X$ missing $U_i$ and of old deficit below $j$.

**Alternative-pivot theorem.** If $Y$ meets all the supports in $\bigcup_i\mathcal B_i$, the proposed refinement works after deleting $X\cup Y$. Thus its extra cost is at most
$$
                 |X|+\tau\left(\bigcup_i\mathcal B_i\right).       \tag{4}
$$
Any explicit cover suffices, including the union of a maximal disjoint packing of supports.

Indeed take any surviving safe $T$ with $d(T)<j$. For each missing new colour $i$, at least one $x\in X_i$ can be added to $T$ in $F$. Otherwise its actual blockers in $T$ for every pivot of that group give a union with surviving witnesses, contradicting the common cover. Choose one such pivot for each missing colour. They can all be added together since no forbidden set can meet two different groups. They are unlabelled, so the old inequality shows that the number of missing colours is at most $d(T)$. This is precisely the required refinement. Selections at larger deficit already pass.

At the state of §3 this forces
$$
       \boxed{|X|+\tau\left(\bigcup_i\mathcal B_i\right)\ge R_k(j)+1}
                                                                    \tag{5}
$$
for every such system. The supports retain their actual cross-group environment, and the price is for **one** deletion. The theorem asks for one available pivot per missing label, not all members of the group.

**Single pivot.** Put $j=1$, $X=\{x\}$. Each remaining support is a bare neighbour or a triple formed by a link edge and one surviving tip. At the state of §3 their transversal number must be at least $R_k(1)$ for every compatible new row. In particular a maximal disjoint family has at least $\lceil R_k(1)/3\rceil$ members. If $x$ has no incident triangle in $F$, its neighbours are independent. Take as new row all neighbours outside the closed neighbourhood of $I$. This yields
$$
                 |N_F(x)\cap N_F[I]|\ge R_k(1).
$$
Thus even the unmarked vertices outside the row have a compulsory concentration of contacts near the old labels.

## 5. What a zero-label maximum would force

Suppose the largest proper full-cap index of §3 is zero. Then for **every** pair $x,y$ whose deletion touches a mark, and every independent $J\subseteq V(G)-\{x,y\}$, there is a safe $C$-set in $G-\{x,y\}$ missing $J$. Otherwise give $J$ one label. The opening costs two and $L(1)=1$, so this ties excess one at a larger proper index. This conclusion uses all openings, not just the graph left by the first arbitrary pivot.

Every vertex must be marked. If $y$ is unmarked, take a marked $x$ and use $J=N_G(y)-\{x\}$. A missed maximum could take $y$ back in $G$, impossible. The pair assertion now applies without restriction. In particular it forces a simultaneous obstruction at both pivots. A single missed maximum must contain one blocker for $x$ and one for $y$ in $G$, with the union safe and all selected edges supported outside both pivots. Two separately supported lists do not establish this.

**A stronger link consequence.** Fix $x$ and any independent $J$ in $G-x$ containing the original bare neighbours of $x$. Consider link edges outside $J$ occurring in a safe $C$-set of $G-x$ avoiding $J$. For each such edge include the triples obtained by adding one of its actual tips other than $x$. These triples have transversal number at least two. Indeed for any $y\ne x$ use the pair assertion with $J-\{y\}$. The common maximum cannot take $x$ back, so it contains such a link edge with a witness outside $x,y$. It is also a maximum in $G-x$ missing $J$.

The eligible link edges therefore include two vertex-disjoint edges. Otherwise the pairwise intersecting edges have a common endpoint since the link is triangle-free. In particular deleting any one vertex from the link must still leave an odd cycle. If the residual link were bipartite, choose one shore of each component plus all original isolated neighbours (including the deleted point if originally isolated). This independent row leaves only edges incident to the deleted point. The conclusion covers pivots with arbitrary bare neighbours in this zero-label case.

Conversely any violation gives either immediate descent or a move to a one-label tie. From a tie the next one-step budget is $R_1(1)=2$. A refinement costing one now gives strict descent. A refinement costing two gives another tie. A chain of ties is finite on the proper fixed-cap surface by (3).

### What the first tie buys even without maximality

For a pair $x,y$ touching a mark write $F=G-\{x,y\}$. Let $\mathcal J$ consist of all independent sets in $F$ hitting every intrinsic $C$-set. The two-pivot obstruction above says $\mathcal J$ is empty if the largest index is zero. In **any** first failure every nonempty such family has the following restrictions.

* Every $J\in\mathcal J$ has size at least $\Delta_1(C)-1$. Deleting both pivots and $J$ drops rank by at least one, so $2+|J|\ge1+\Delta_1(C)$.
* The family is intersecting. Two disjoint members, even with edges between them, would allow installing two adjacent sites with those rows. Every choice of one site misses a top, and no safe selection can use both sites. This gives equal order and strict mark loss.
* For **every** $J\in\mathcal J$, every $z\in V(F)-J$ and every independent $U$ disjoint from and anticomplete to $J$ in $F-z$, some surviving selection $T$ in $F-z$ misses $U$ and satisfies $|T|=C-1+\mathbf1_{T\cap J\ne\varnothing}$. Otherwise adding the new colour after deleting $z$ gives $(C-2,2)$ at cost three, covered by $L(2)=3$. In particular $T$ must have an actual blocker of $z$ in $F$, since otherwise adding $z$ to it would violate the one-label inequality in $F$. There need only be one of the two sizes of missed selection at a given pivot.

Thus the price of escaping the zero case is a simultaneous test at all further pivots, even if the first tie is not a largest index.

## 6. A family requiring alternatives for the indicated openings

Use $2j$ copies of the [icosahedral module](ForcedShores.md#6-a-connected-family-resistant-to-every-single-opening), along a path, with each consecutive pair joined by a single bare edge between vertices labelled 1. Each module has cap six, all edges have two tips, and every independent row can be avoided by a six-set also avoiding any one specified vertex. The last finite fact is checked in [forced_shores.py](forced_shores.py). The graph is connected with cap $12j$ since full selections can avoid all ports.

Use the original graph as the unlabelled start, of excess zero before any mark is touched. The proof of §4 needs only the old rank inequality, so applies as long as the final opening touches a mark. Open vertex 0 in every copy. Pair consecutive modules along a perfect matching of the path. Each group consists of the two opened centres of one matched pair. Give the group one row, the union of $\{8,11\}$ in its two copies.

The link of 0 is the pentagon $1,5,11,7,8,1$. The chosen points hit every link edge except $1,5$. A choice missing the row and blocking both centres must therefore contain both ports labelled 1, impossible by their bare bridge. No single centre has an independent cover of its link, and all its link edges survive with witnesses after opening. There is no need for the individual forcing systems to be soluble. The rows of different groups are disjoint and mutually anticomplete. Thus (4) costs exactly $2j$ for this prescribed opening with no further deletions. For all $j\ge4$, $M(j)\ge 8+4(j-3)\ge3j$ by the four-point step. The $M(j)-j$ sites suffice for strict mark descent.

In fact opening just one centre anywhere cannot be repaired by any single independent row. Choose a six-set missing the pivot and the local row in its module and choose six-sets missing the local row and port 1 in all other copies. All selected edges retain tips after the single opening. This proves the single-pivot failure on the whole graph, while the simultaneous choice uses actual alternative returns. A cheap separator is also available by [the leaf deletion](ForcedShores.md#6-a-connected-family-resistant-to-every-single-opening), so the family is excluded from first failure.

## 7. Remaining barrier

There is a common full-cap state obeying both the non-strict withdrawal and reinsertion inequalities and the strict upward prices (5). At zero labels it must have the two-pivot obstruction of §5 everywhere. At positive labels it must resist every compatible choice of new groups, the tight-set split tests and the global price bounds. I do not prove that these requirements are inconsistent. In particular the existence of a tie at another opening is useful for changing the state, but alone is not a contradiction.

**Checks.** Run [depth_refinement.py](depth_refinement.py) with assertions enabled and [boundary_gain.py](boundary_gain.py) and [forced_shores.py](forced_shores.py) alongside it. The script checks 55,872 one-step split and fresh-row tests, 30,931 single-group and 4,620 two-group pivot certificates on labelled four-vertex $K_4$-free graphs. It also checks the 56 surviving six-sets of the opened module. The six missed locally all contain the required port pair. These checks are separate from the unrestricted proofs.
