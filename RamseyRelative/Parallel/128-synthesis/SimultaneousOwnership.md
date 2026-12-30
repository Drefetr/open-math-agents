# Simultaneous ownership on all marks

This continues [Selection](Selection.md) from the [joint-repair recurrence](https://github.com/Drefetr/open-math-agents/tree/6c673c32fa0c636a110600bbd9a2e112e86d5bea/RamseyRelative/JointRepair) and [the Round 9 synthesis](https://github.com/Drefetr/open-math-agents/blob/0250103d10c8c8eb9f7215ce2d6e923af1f5230b/RamseyRelative/Parallel/128-synthesis/Bridge.md). Everything below is a symbolic paper argument.

**Result.** The obstructions at every mark can coexist in one graph. In fact a family in §5 defeats every simultaneous edge erasure at the original cap. Separator recovery rules it out as a first failure. For an actual minimum-marked first failure the new conditions are the common boundary calculation in §1, the incidence alternative in §§2–3 and the expansion tests in §4. In particular a triangle that cannot be the sole conflict in a set of size $C+1$ has to lie in a locally overfull family of triangles. Merely giving each mark a separate supply of tips does not certify this.

Throughout, $G$ is finite simple and $K_4$-free. Marks are edges of triangles. Safe selections avoid bare edges and triangles. In §§1–4 assume the least failing cap $C$, order $n=M(C)+1$ and global minimum marks among graphs at that order and cap at most $C$. Write $M(c)=R(3,c+1)-1$, $M(0)=0$ and $\Delta_d=M(C)-M(C-d)$. There is a mark, as otherwise $G$ itself gives a triangle-free contradiction.

## 1. One exterior for all simultaneous erasures

Let $Z$ contain all endpoints of marked edges. One can take exactly those endpoints or enlarge $Z$. Put $R=V-Z$ and let $R_i$ be the connected components of $G[R]$. All edges incident to $R$ are bare. For $A\subseteq Z$ put
$$
 b_i(A)=\alpha(G[R_i-N_G(A)]),\qquad
 p(A)=|A|+\sum_i b_i(A).
$$
The neighbourhood here is the union of open neighbourhoods. All functions refer to the single input. Each sum is attainable for the indicated $A$ by the actual exterior components. Only $A$ containing no original bare edge will be used.

Let $\mathcal T(A)$ be all original triangles in $A$. Call $A$ dangerous if $p(A)>C$. Then $\mathcal T(A)$ is nonempty. Equivalently one may use only $A$ with $|A|\le C+1$ in the following erasure test, by taking subsets of excess sets. For any set $D$ of marks to erase define
$$
 B(D)=\{e\notin D:e\text{ originally marked and every triangle through }e\text{ meets }D\}.
$$
Here triangles meet edge sets by containing an edge of the set. These are precisely the newly bare edges.

**Exact test.** A nonempty $D$ gives strict descent if and only if every dangerous $A$ satisfies at least one of
$$
 \exists T\in\mathcal T(A): E(T)\cap D=\varnothing,
 \qquad E(G[A])\cap B(D)\ne\varnothing.                 \tag{1}
$$
Indeed the exterior and all its contacts keep their status. An $A$ failing both tests can be extended by the actual maximizing exterior selections to exceed $C$. Conversely any excess projects to such an $A$. Every erased mark decreases the count and erasure creates no triangle. Even deleting original bare edges in addition cannot help, since restoring those edges creates no triangle in a subgraph of $G$.

This tests arbitrary overlapping erasures including switches sharing spokes, with no fixed protected matching. It also applies to one whole triangle component by fixing all other marks. If the marked graph is spanning one can take $Z=V$, with empty exterior. In that case the test still has content but gives no separator saving automatically.

Call a triangle **sharp** if some $(C+1)$-set contains it, contains no bare edge and has no other triangle. This is equivalent to some dangerous $A$ having that single triangle. To see the reverse direction take $C+1$ vertices keeping the triangle. A sharp triangle $xyz$ has a common $(C-2)$-set $P$ such that $P+xy,P+yz,P+zx$ are three actual tops. Here $P+xy$ means adjoining both endpoints. In particular all three exchanges use the same labels. If $Z$ is as above the three boundary states obtained by dropping one triangle vertex from the projection of this witness each have $p=C$, with exactly the same exterior selection attaining the maxima.

## 2. An overlapping repair by signed weights

Let $E_m$ be all marks, $\mathcal T$ all triangles. Choose **arbitrary strictly positive** coefficients $a_{Te}$ on incidences $e\in E(T)$ and zero elsewhere, and write $A_0=(a_{Te})$. No genericity is needed for this step.

**Theorem.** For every nonzero real vector $x$ on the marks with $A_0x\ge0$, some bare-edge-free $(C+1)$-set in the original graph has a nonempty triangle family entirely in
$$
 \mathcal P(x)=\{T:x_e\ge0\ \forall e\in E(T),\quad
                            x_e>0\text{ for at least one }e\in E(T)\}.     \tag{2}
$$
Moreover each retained edge of that set has a witness using only zero-weight edges.

Erase **all** positive marks together. There is at least one positive entry since every column occurs. Each negative edge becomes bare because every triangle through it has a positive entry. Every surviving triangle is all zero. By minimality an excess set exists. It avoids all original bare edges, all negatives and all surviving triangles. Each original triangle in it therefore belongs to (2). Each retained internal edge has a surviving triangle witness, proving the extra assertion. The same proof gives a sufficient descent test on any host of cap $C$ if no such set exists, without needing minimality.

This recovers the usual column-independence proof when $A_0x=0$, and strengthens it in a direction relevant to returns. A nonzero kernel is impossible for **every** positive choice of incidences. In particular for every nonempty $J\subseteq E_m$,
$$
 |\mathcal T(J)|\ge |J|,\qquad
 \mathcal T(J)=\{T:E(T)\cap J\ne\varnothing\}.                       \tag{3}
$$

**Equality forces simultaneous sharpness.** If equality holds in (3), every triangle meeting $J$ is sharp. The square matrix on those rows and columns is invertible. Solve for a unit vector at any one such row and extend the solution by zero outside $J$. Equation (2) forces that very triangle alone. For each of the resulting three tops all old internal edges off the triangle sides that were retained in this edit have the indicated all-zero supports. The witnesses for different unit vectors can differ.

More generally, let $\mathcal U$ be a set of triangles containing no complete nonempty $\mathcal T(A)$ of a dangerous $A$. Then there is a vector $y$ on all triangles with
$$
 A_0^{\mathsf T}y=0,\qquad y_T>0\quad(T\in\mathcal U).               \tag{4}
$$
For nonempty $\mathcal U$, the column space intersects the simplex of nonnegative vectors supported on $\mathcal U$ with sum one trivially, by (2). Take the point of that simplex nearest the column space and subtract its orthogonal projection onto the space. The difference $y$ is nonzero, orthogonal to every column, and has scalar product at least $\|y\|^2$ with every simplex vertex by minimality along each segment. This proves (4). For empty $\mathcal U$ take zero. A useful choice is a collection of nonsharp triangles pairwise unable to occur together because of an original bare pair between their vertex sets. The balances then have to hold **simultaneously** with the same positive signs there.

## 3. The first alternative to sharpness

For every nonsharp triangle $T$ there is an inclusion-minimal row-dependent family $\mathcal L$ containing $T$ for a generic positive incidence matrix. With $E(\mathcal L)$ the union of its edges, it satisfies
$$
 |\mathcal L|=|E(\mathcal L)|+1,\qquad
 |\mathcal L'|\le |E(\mathcal L')|\quad
 (\mathcal L'\subsetneq\mathcal L).                              \tag{5}
$$
Every edge in the union is used at least twice inside $\mathcal L$, which is connected through shared edges. Its vertex support has at least ten vertices.

Indeed apply (4) to the singleton $T$. Its row is in the span of other rows, so take a minimal representation using independent rows. To justify genericity, regard the positive entries as independent variables. A square minor with a matching has a nonzero determinant polynomial since distinct permutations give distinct monomials. Choose a positive evaluation avoiding the finitely many zero sets of these nonzero polynomials. Thus a row family is independent exactly when it matches to distinct incident edges. Hall's theorem applied to minimal dependence gives (5). A private edge would force a zero coefficient in the minimal relation, and disjoint edge components would split it.

For $m=|E(\mathcal L)|$, write $d_e$ for the number of its triangles at edge $e$ and $v$ for the order of its vertex support. The tips on the three edges of any triangle are disjoint by $K_4$ exclusion, so summing over its triangles gives
$$
 v|\mathcal L|\ge\sum_e d_e^2\ge 9|\mathcal L|^2/m.
$$
This gives $v>9$. All the counts concern the original labels. In particular two different subfamilies as in (5) need not be disjoint. The sign constraint (4) can be stricter than counting them separately.

## 4. Recovery from the same separator

There are two independent order tests.

**Boundary deletions.** For each $1\le d\le C$ take the family of all $A\subseteq Z$ safe in $G$ with $p(A)\ge C-d+1$. Every set $Y\subseteq Z$ hitting this family satisfies
$$
 |Y|\ge1+\Delta_d.                                                \tag{6}
$$
Indeed removing $Y$ gives ambient cap at most $C-d$, and the intrinsic cap cannot increase. If the family contains the empty set no such transversal exists. This tests the common boundary function at **all** levels, not just on the sharp witnesses.

**Exterior recovery.** For any nonempty union $Q$ of exterior components take an independent selection $I\subseteq Q$ of size $j>0$. Then
$$
 |Q|+|N_G(I)\cap Z|\ge 1+\Delta_j.                              \tag{7}
$$
Deleting the displayed labels leaves every selection able to take $I$. In fact one can replace $|Q|$ by $|I\cup(N_G(I)\cap Q)|$. For a tuple of component maxima the formulas coincide. If the left side is at most $\Delta_j$ the deletion is a paid step with $D=j$. One can use the maximizing sets in the definition of $p(A)$, with their actual contact unions. No smaller-cap extremizer supplies any labels.

A further exchange restriction applies to **any** conflict separator, even within the marked support. Partition the host into $Z'$ and pieces $V_i$ with no bare edge or triangle meeting different pieces outside $Z'$. For safe $B\subseteq Z'$ define $r_i(B)$ by maximizing the number taken in $V_i$ alongside $B$ under the original marks. Call $B$ tight if $|B|+\sum_i r_i(B)=C$. Associate the vector
$$
 f(B)=({\bf1}_B,r_1(B),\ldots,r_k(B)).
$$
Contract every piece to a separate point, keeping the separator vertices separate. Draw the projected marked edges, discarding loops. If this graph has $v'$ vertices including isolates and $c'$ components, then
$$
 \#\{B\text{ tight}\}\ge 1+v'-c'.                              \tag{8}
$$
Indeed erasing just a marked edge $xy$ gives an excess set containing both ends, since all destroyed triangles use them. Dropping either gives two original tops. Each top has coordinate vector $f(B)$ by the separator identity. The differences of these vectors include the signed unit differences across all projected marked edges. A spanning forest provides $v'-c'$ independent differences. In particular, when $z\in Z'$ has a marked neighbour in $V_i$, there must be tight $B,B+z$ with exactly one unit lost on piece $i$ and no change on any other piece. A sharp triangle meeting three distinct projected points requires three compatible states, by §1. These restrictions apply to the same table. If $a_i=r_i(\varnothing)<C$ for all $i$, the usual decomposition also gives descent whenever $|Z'|+\sum_i M(a_i)\le M(C)$.

## 5. Simultaneous obstruction really can occur locally

Take an edge-minimal $K_4$-free graph $H$ for which every two-colouring of the edges contains a monochromatic triangle, discarding isolated vertices. Existence follows from [the edge Folkman result, see the introduction and construction here](https://combinatorialpress.com/article/jcmcc/Volume%20088/vol-088-paper%206.pdf). No numerical Folkman bound is used. Every edge is marked. There is no nonempty partial signing splitting every touched triangle. Otherwise colour the unassigned proper subgraph by minimality and combine the colourings.

For every nonedge $xy$ of $H$ install $k\ge1$ internally disjoint paths $x-p-q-y$, with fresh internal vertices for every path. Keep $xy$ absent and add no other edges. Let $l$ be the total number of paths. All path edges are bare, all triangles are old, and the graph is $K_4$-free. There is at least one nonedge since a complete $K_4$-free graph admits a splitting.

The exact cap is $l+2$. For a core selection $A$ the exterior contributes exactly
$$
 l-k\,\#\{\text{nonedges of }H[A]\}
$$
at maximum. Each path loses its internal unit precisely when both ends are chosen. Deleting one endpoint per nonedge leaves a clique in $A$. For a safe $A$ its order is at most two, so the upper bound follows, and any edge attains it. Every triangle is sharp by taking its three vertices and one compatible internal point on every path.

**All erasures fail together.** If a nonempty set of marks is erased and every damaged triangle contains a newly bare edge, sign the erased edges positive and newly bare edges negative. Every triangle through a negative lost a positive, and every triangle through a positive has a negative. This contradicts the partial-signing obstruction. Thus some damaged triangle has no newly bare side. Its vertices and a compatible choice on each path are safe after the erasure and have size $l+3$. This works for every nonempty deletion of marks, with arbitrary overlaps. In particular the edge obstruction of [Selection §1](Selection.md) holds at every mark on this single graph. The old labels of a sharp witness for one triangle need not serve another.

**Why this cannot be a minimum-marked first failure.** Take one internal edge as $Q$ in (7) and either of its vertices as $I$. The price is three for one returned vertex. The [ordinary four-point step](../111-synthesis/Bridge.md) gives $\Delta_1\ge4$ in the first-failure range. Equivalently remove $p,q,x$ and always restore $p$. Thus this whole family admits the required paid descent. The same test excludes any such unmodified path with private internal vertices in a larger proposed failure. It does not exclude a core with additional exterior contacts.

## 6. What survives

In a first failure every mark must pass the opposite-demand test of [Selection §1](Selection.md). At the same time, for **every** nonempty marked deletion, (1) must fail somewhere on one fixed exterior profile. The new alternatives are as follows.

* Every triangle outside the families (5) must have a single-conflict witness and the three corresponding top exchanges. If all triangles are sharp then (1) reduces exactly to the partial-signing obstruction, so overlap alone cannot force a saving by erasing marks.
* A nonsharp triangle needs the locally overfull incidence family (5). Sets of exceptions that cannot carry a whole excess must also pass the joint balance (4).
* Both alternatives still need (6)–(8). In particular an exterior enforcing the sharp witnesses cheaply by private paths is excluded. A spanning marked graph has no such exterior for the smallest choice of $Z$.

The first unresolved possibility already includes a fully sharp, unsignable marked support whose exterior, if present, pays every return price. No example at first-failure order is claimed. The missing step is a bound on the cost of realizing the common boundary profile under (6)–(8), or a repair that changes contacts beyond erasure. The obstruction family establishes a limitation of erasure alone, not of the full recurrence.
