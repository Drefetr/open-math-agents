# Replacing a whole cut by bare contacts

**Result.** A single bipartite contact graph must supply prescribed matching sizes on all pairs of maximal safe selections. Two sufficient constructions use disjoint representatives and local switches, respectively. The first repairs the entire [protected family](FullySharp.md) on the same labels, keeping both induced shores intact and installing only four crossing contacts. The number of old bare contacts lost is unbounded. I do not prove a suitable cut exists in every first failure.

## 1. A simultaneous matching requirement

Use one finite simple $K_4$-free $G$ at safe cap $C$. Split its vertices into nonempty $A,B$ across at least one marked edge. Remove **all** crossing edges. Keep the induced graphs $G[A],G[B]$ unchanged, recomputing witnesses in each. In particular a formerly supported internal edge may now be bare. Let $\mathcal X,\mathcal Y$ be their respective families of inclusion-maximal intrinsically safe selections. These include maximal sets below maximum size.

Choose any $F\subseteq A\times B$ whose rows are independent in $G[B]$ and whose columns are independent in $G[A]$. This is exactly the condition that no new triangle crosses. Hence each contact is bare, internal statuses stay as computed, and the resulting graph has strictly fewer marks. There is no requirement to preserve the former crossing pattern. This extends the site construction of [arbitrary openings, section 4](ArbitraryOpenings.md) to shores that may **both** retain triangles.

For each $R=(X,Y)\in\mathcal X\times\mathcal Y$ with $r_R=|X|+|Y|-C>0$ require
$$
                  \nu(F[X,Y])\ge r_R .                              \tag{1}
$$
Here $\nu$ is ordinary matching number. These simultaneous tests are necessary and sufficient for cap preservation. Indeed every safe selection projects into such maximal sets on the two shores. Inside $X\cup Y$ one need only cover the crossing contacts by omitted points. Bipartite matching and cover duality gives exact safe rank $|X|+|Y|-\nu(F[X,Y])$ there. Conversely every uncovered excess so obtained is genuinely safe. Only $F$ is fixed across demands. The matching certifying one demand can reuse contacts and vertices used for another.

In a minimum-marked first failure the local ranks $a,b$ thus have gap $g=a+b-C\ge1$. Each demand costs $g$ minus the two local deficits. In particular a valid test cannot generally discard all nonmaximum selections. No sharpness hypothesis is needed.

## 2. Installing one matching by two Hall tests

Here is a way to compress many demands into common contacts. On $A$ give each relevant $X$ a type $i$, a domain $P_i\subseteq A$, and a bound $u_i$ such that
$$
                 |P_i-X|\le a-|X|-u_i .
$$
On $B$ use types $j$, domains $Q_j$ and bounds $v_j$ with $|Q_j-Y|\le b-|Y|-v_j$. Bounds can be negative. Domains can overlap. Put $k_{ij}=[g-u_i-v_j]_+$ for type pairs represented by positive demands and zero for other pairs. Use integral bounds.

Install $k_{ij}$ contacts from $P_i$ to $Q_j$ with all endpoints globally distinct. This is possible exactly when for every two index subsets $I,J$ the following two inequalities hold.
$$
 \sum_{i\in I}\sum_j k_{ij}\le\left|\bigcup_{i\in I}P_i\right|,
 \qquad
 \sum_{j\in J}\sum_i k_{ij}\le\left|\bigcup_{j\in J}Q_j\right|.           \tag{2}
$$
Make one position for each unit and use Hall on each shore with these same position labels. Positions of one type have identical lists on that shore, so the full type inequalities suffice. Join the two representatives of each position. A matching is automatically legal. For a demand of types $i,j$ at most $|P_i-X|+|Q_j-Y|$ of its contacts are missed. This leaves at least $r_R$ by construction.

In particular at gap one the domains can be intersections within classes of local maxima, with both bounds zero. With $p,q$ classes on the shores, failure requires some union of $s$ first-shore domains of size below $sq$, or some union of $t$ second-shore domains of size below $tp$. This holds for every classification. A shortage only rules out this disjoint allocation.

## 3. When contacts have to share endpoints

For the [first-failure order](StructuralGuide.md), one can sometimes discard the matching-only approach in advance. If (1) succeeds, for every nonempty safe $X$ on $A$,
$$
              |N_F(X)|\ge |B|-M(C-|X|).                             \tag{3}
$$
Indeed in $G[B-N_F(X)]$ every intrinsic safe set can be combined with $X$ in the output. Use the smaller-cap comparison. The same holds on exchanging shores. A right side larger than $|X|$ forces reuse of some endpoint of $X$. This is a restriction on a proposed cap-preserving output at the specified order.

For a criterion allowing such reuse, fix arbitrary positive weights $\lambda_R$ and minimize
$$
       \Phi(F)=\sum_R\lambda_R(r_R-\nu(F[X,Y]))_+
$$
over legal contacts. The following necessary obstruction also holds at any local minimum under the moves below. For each demand choose a matching $M_R$ of size $h_R=\min(r_R,\nu(F[X,Y]))$ and write $X_R^0,Y_R^0$ for its unmatched vertices. Put $c(x,y)=\deg_{G[A]}(x)+\deg_{G[B]}(y)$.

**Simultaneous switch bound.** For these same contacts, every choice of the certificates satisfies
$$
 \sum_{R:h_R<r_R}\lambda_R |X_R^0|\,|Y_R^0|
 \ \le\ \sum_R\lambda_R\sum_{xy\in M_R} c(x,y).                      \tag{4}
$$
Try each cell $uv\in A\times B$ in turn, deleting just the contacts $uy$ with $vy\in E(G[B])$ and $xv$ with $ux\in E(G[A])$, then inserting $uv$. This is legal even if many old contacts must go. Every deficient certificate leaving $u,v$ unmatched in its rectangle gains one edge, with none of its matching deleted. Such a cell was absent by maximal size. Every other certificate loses at most the number of its own edges deleted. Local optimality bounds weighted gains by those losses for **each** cell. Summing gives (4), since $xy$ is threatened by exactly $c(x,y)$ cells. The matchings may overlap arbitrarily.

For a test using only the input, let $c_R(h)$ be the sum of the $h$ largest internal shore degrees in $X$ and the $h$ largest in $Y$, with $c_R(0)=0$. Put
$$
 l_R=(|X|-r_R+1)(|Y|-r_R+1),\qquad
 w_R=l_R+c_R(r_R)-c_R(r_R-1).
$$
In every minimum-marked first failure, on **every** marked cut,
$$
                         \sum_R\frac{c_R(r_R)}{w_R}\ge1.             \tag{5}
$$
In fact each deficient demand contributes at least $l_R$ cells on the left of (4) before weighting and can use at most $c_R(r_R-1)$ on the right. Moving the difference over gives
$\sum_{R:h_R<r_R}\lambda_R w_R\le\sum_R\lambda_R c_R(r_R)$.
Choose $\lambda_R=1/w_R$. If (5) fails, every deficient state has a strictly improving cell. Repeated switches terminate by finiteness with a valid output. This gives a sufficient construction even when a matching is too restrictive. The cell inequalities are stronger than their sum.

### A case where reuse is necessary

Let $A=\{p\}$ and let $B$ be the cycle on $0,\ldots,2k-1$ in cyclic order for $k\ge4$. Initially join $p$ to $0,1,3,6$. The only triangle is $p01$. Without $p$ the original bare path on the rim bounds the selection by $k$. With $p$ one must avoid $3,6$ and cannot take both $0,1$, so a rim selection of size $k$ would have to be a parity class avoiding both $3,6$, impossible. The cap $k$ is attained on the rim.

After opening $p$ the cycle edges are all bare. Only the two parity classes give demands, each of size one in matching units. A single matching across the cut misses at least one class. In (5) each term is $2/(k+2)$, so the switch criterion succeeds. Explicitly join $p$ to $0,3$. These new contacts are compatible and meet both classes. This illustrates endpoint reuse at the actual cap of the example, without assuming first-failure order.

## 4. An unbounded repair on the protected family

Use precisely [the construction and bounded-change lower bound of Fully sharp, section 4](FullySharp.md#4-arbitrarily-many-old-bare-edges-may-need-to-change). The old graph $G_0$ has cap $c_0$, contains a marked core, and is joined to an independent group $Q$ by the private nonedge protections. Another independent group $I$ sees all of $Q$ and nothing else. Both groups have size $q$, all their contacts are bare, and the cap is $c_0+q$. For arbitrary budget $d$ the protection multiplicity is $d+m_0$, where $m_0$ is the old mark count. The earlier proof excludes every strict same-order repair losing at most $d$ original bare edges.

Choose a marked core vertex $p$. Split both $I$ and $Q$ into two parts of the same respective sizes $q_1,q_2\ge2$, $q_1+q_2=q$. Take the cut
$$
 A=(V(G_0)-\{p\})\cup I_1\cup Q_1,\qquad B=\{p\}\cup I_2\cup Q_2 .
$$
Erase the whole cut and keep both induced shores. A mark at $p$ crosses. Across the four pairs of groups in $\{I_1,Q_1\}\times\{I_2,Q_2\}$ install one contact each, with eight distinct endpoints. Some may restore old bare edges.

Any safe selection takes at most $c_0$ old vertices on the first shore by induced restriction and at most one old vertex on the second. From the two balanced pairs it can take at most $q_1+q_2$ points. Equality there requires one entire group on each side, blocked by their designated contact. Thus the cap is at most $c_0+1+q-1=c_0+q$. This is the gap-at-most-one construction of section 2, with groups as domains. At least $2q_1q_2-2$ original bare edges are lost from $I$ to $Q$ alone. The repair uses no replacement extremizer and does not erase internal marks elsewhere except by loss of crossing witnesses.

This family already has an affordable separator. The repair shows explicitly how unbounded changes escape the earlier protection mechanism. It does not put that family at first-failure order.

## 5. Remaining barrier

For every marked cut of one first failure the positive-demand rectangles must defeat both (2) and the local search test (5). For every positive weighting there must be a common legal local minimum with at least one deficient rectangle, satisfying the individual switch inequalities for every choice of certificates. This permits studying the contacts threatening a demand on the actual two shores even when their original crossing degrees are very large.

I have no argument forcing a favourable cut. In particular the number of distinct rectangles can make (5) weak, and the orders in (3) can require concentrating contacts where the Hall construction insists on disjointness. These are paper results. The [finite checks](cut_rewiring.py) compare direct ranks with (1) on 957 legal five-vertex cut graphs, test 6,240 weighted switches, and check the cycle and two balanced pairs separately. The unbounded protection argument uses the earlier paper proof.
