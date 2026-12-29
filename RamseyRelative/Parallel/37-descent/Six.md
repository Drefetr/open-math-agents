# Six thick neighbours • reducing the cap by one

This continues [§5 of the descent report](README.md#5-joint-changes-and-the-six-neighbour-case). The result is a **conditional exclusion** by a construction on $n-3$ vertices in the connected case. No signing or comparison on prescribed labels is required. I do not know how to exclude all failures of the tests.

## 1. Setup and a first exclusion

Take the minimum-marked first failure $G$ of [§1](README.md#1-optimization-and-markings), $n=M(C)+1$ and $M=M_3$. Write $\Delta=M(C)-M(C-1)$. Suppose $z$ has six thick neighbours and is the third vertex of a thin edge. Use the forced numbering from §5. Its neighbours are

* the bare neighbours $B_z$,
* $0,1,2,3,4,5$, inducing exactly the pentagon $012340$ and edges $05,52$, with only $52$ thin,
* sets $L_i$ of leaves adjacent just to $i$ inside the neighbourhood, for $0\le i\le5$. The edges from $z$ to the leaves are thin.

In particular $2$ and $5$ have no common neighbour except $z$. Here $L_i$ denotes the leaf set. Put
$$
 A=B_z\cup\{4\}\cup L_0\cup L_3,\quad A'=A\cup\{1\},\quad
 P=V(G)-(\{z,2,5\}\cup A').
$$
Write $R_i=N_G(i)\cap P$ for every removed label other than $z$. In particular $R_2\cap R_5=\varnothing$. The vertices in $A'$ are independent. The only edges among $A'\cup\{2,5\}$ are $12,52$.

A set **blocks** a point outside it when adjoining the point is unsafe. Use **ambient safety in $G$** for all old traces. Recompute markings in each constructed graph. No ambient-safe set of size $C$ exists on $P$. Indeed $P$ misses $B_z$ and the neighbours of $z$ left in $P$ are independent. One could add $z$.

For a set $D$ of removed labels other than $z$ form a graph $F(D)$ on $D$. Join $i,j$ when the following checks hold on $R=R_i\cup R_j$.

1. $G[R]$ is triangle-free and contains no edge bare in $G$.
2. Each point of $R$ joined by a bare edge in $G$ to $i$ or $j$ is isolated in $G[R]$.

Write $c(D)$ for its number of components, counting isolates. The test allows common contacts. Two disjoint anticomplete rows always pass.

**Theorem 1.** If $F(A')$ is connected and there is no four-cycle $5vu25$ with $v,u\in P$, the six-neighbour case is excluded. More generally it suffices that $c(A')\le\Delta-2$ and that the contacts of $2$ needed against the witnesses at $5$ can be copied to the row of $5$ as in §3. The paired construction in §4 uses a different component count.

The order argument is central. Construct a K₄-free graph of safe cap $C-1$ losing only $2+c$ labels, where $c\le\Delta-2$. It has at least $M(C-1)+1$ vertices, impossible by smaller-cap induction. For a loss of three there is an explicit return to the original order. Take the smaller-cap triangle-free comparison on $n-3$ vertices, a vertex $v$ in it and a disjoint edge $ab$. Join $b$ to every neighbour of $v$ and add a new vertex adjacent to $v,a$. This is triangle-free. An independent set containing the new vertex cannot include both $b$ and a neighbour of $v$, so it can replace the new vertex by $a$ or $v$. This gives order $n$ and independence at most $C$. The same construction from an extremal graph shows $\Delta\ge3$ here ($C\ge6$). No larger single-step gap is assumed.

## 2. The construction and its remaining tests

For a removed label $i$, write $I+i$ for $I\cup\{i\}$. A row $R\subseteq P$ **represents** a list of removed labels if it contains all their $R_i$ and passes checks 1 and 2 above for that list. A singleton label can always be represented by its own row. Install vertices with such rows on $G[P]$, giving them no edges among themselves.

The output is K₄-free since each row is triangle-free. Every original bare pair in $P$ remains bare. A safe output set restricts to an ambient-safe set $I$ on $P$. If it selects a new vertex representing $i$, then $I+i$ is safe in $G$. Indeed every original bare contact of $i$ in $P$ is still forbidden by isolation in the row. Any two points of $I$ completing a triangle at $i$ would complete one at the new vertex. An edge of $P$ originally marked via a removed vertex may regain a mark from a new row.

Say a row **stops** $I$ if $I$ contains an isolate of $G[R]$ or both ends of an edge of $G[R]$. This is exactly a bare pair or a triangle with the new vertex. An intrinsic test on $I$ itself discards it if it contains a newly bare edge of $P$ in the output. Equivalently, every edge in $I$ needs a triangle witness in $P$ or at some installed vertex, even one outside the selected set. It suffices to stop every listed ambient demand without this discard.

| Version | Forest vertices | Extra vertices | Order loss |
|---|---|---|---|
| I | one per edge of a spanning forest of $F(A')$ | one representing $5$ | $2+c(A')$ |
| II | one per edge of a spanning forest of $F(A)$ | one representing $5$, one representing $2$ | $2+c(A)$ |

For each forest edge use the union of the two rows. A safe set selecting $f>0$ forest vertices can insert **at least $f+1$** distinct old endpoints into its trace $I$, since those edges form a forest. Also insert each selected extra label. In I the inserted labels are independent. In II the only possible edge among them is $52$, marked with sole witness $z\notin P$. Thus the individual returns proved above work together in $G$, even in II. The old cap bounds the output set by $C-1$.

The only remaining tests have **no forest vertex selected**. For $i\in\{5,2\}$ put
$$
 \mathcal F_i=\{I\subseteq P: |I|=C-1,\ I+i\text{ safe in }G\},\qquad
 \mathcal F_{25}=\{I\subseteq P: |I|=C-2,\ I+2+5\text{ safe in }G\}.
$$

* In I the extra row must stop $\mathcal F_5$.
* In II each extra row must stop its own singleton family, and the two must jointly stop $\mathcal F_{25}$, meaning at least one stop per demand.

These conditions are sufficient by taking a set of size exactly $C$ and applying the return argument. They are necessary with the intrinsic discard just described, since an unstopped surviving demand extends by the indicated extra vertices. This proves the counts and tests. One may delete $q$ more vertices of $P$ before building the rows, recompute the tests on the shorter $P$ using the same ambient $G$, and use $2+c+q\le\Delta$.

## 3. The first family and the forced four-cycle

Put $J_5=\{0\}\cup L_5$ and $J_2=\{3\}\cup L_2$. If $I\in\mathcal F_i$, then $I+i+z$ is a bare-free $(C+1)$-set. Its old triangles are **exactly** $zij$ for $j\in I\cap J_i$, and there is at least one. This follows by listing the link edges still on $P+i$. In particular when $L_5$ is empty every demand in $\mathcal F_5$ is exactly $T'+0$ from a private witness $T'+z+5+0$ avoiding $A'$ and $2$. With leaves one must keep the simultaneous defects too.

Let $i'$ be the other one of $2,5$. In every such demand $I$, the set $I-J_i$ alone blocks $i'$. Indeed $I+i+i'$ would have size $C+1$, and $52$ has no witness in $P$. Thus $i'$ must have a bare contact or a triangle with $I$, and $i'$ misses all of $J_i$ since $i$ sees all of it. In the private $05$ case this is precisely the incompatibility of $2$ with $T'$ in [§5](README.md#5-joint-changes-and-the-six-neighbour-case).

For version I form
$$
 X_2=\{u\in R_2: N_G(u)\cap R_5=\varnothing\}.
$$
Use $R_5\cup X_2$ as the extra row. It represents $5$ since the two pieces are disjoint and anticomplete, and all edges within either piece were marked by its original centre. This stops any demand with a bare contact of $2$ in $X_2$ or a pair of adjacent points in $X_2$. It can also stop other demands by isolation. Thus absence of the four-cycle in Theorem 1 suffices, since then $X_2=R_2$. More generally one may use **any** subset of $R_2$ passing the representation checks with $R_5$ and stopping the family. This proves Theorem 1.

**Necessary obstruction.** If $c(A')\le\Delta-2$, some $I\in\mathcal F_5$ survives the $X_2$ construction. Each way in which $2$ conflicts with $I-J_5$ uses at least one point $u\in R_2-X_2$. So each such conflict supplies an induced four-cycle $5vu25$ with $u\in I-J_5$ and $v\in R_5$. The diagonals are absent by $R_2\cap R_5=\varnothing$. The familiar cycle $50125$ does not suffice, since $1$ was removed. Even a four-cycle need not be fatal. If the full union $R_2\cup R_5$ passes both checks for the pair, it represents both and directly stops all version I demands.

There is a complementary restriction for every bare load. Without installing an extra vertex, the forest on $A'$ alone costs $3+c(A')$, so $c(A')\ge\Delta-2$. More strongly, a forest on $A'\cup\{5\}$ or on $A\cup\{2,5\}$ alone costs $2+c$ and works by the same insertion proof. Each of these graphs has at least $\Delta-1$ components. In particular $c(A')\le\Delta-2$ forces equality and forces $5$ to be isolated in $F(A'\cup\{5\})$, since adding one label to the fixed row graph raises its component count by at most one. Every two labels $a,b$ in different components require a length-three path $a u v b$ with $u,v\in P$. Otherwise checks 1 and 2 could not fail. Indeed the union of the two rows would have no cross edge, and each row passes alone. These paths form five-cycles through $z$, with no requirement that they be induced.

## 4. Coupling the two private witnesses

In version II there is a second type of demand even if both singleton tests pass. Partition $\mathcal F_{25}$ according as $I$ avoids or meets $J_2\cup J_5$.

* **Avoidance.** Exactly the private witnesses $I+z+2+5$ on $52$ with body in $P$. The pair $52$ is marked in $G$ and the two labels have no common neighbour in $P$. The only other possible triangles are indexed by the two $J_i$.
* **Contact.** There is at least one other triangle in $I+z+2+5$. These demands cannot be discarded just because one has found all private witnesses.

Every $I\in\mathcal F_{25}$ blocks $4$ **on $I$ alone**, since $4$ misses $2,5$ and $I+2+5$ has size $C$. The same holds for every point of $A$. Each avoidance demand also blocks $0$ and $3$ separately on $I$ alone. Indeed $I+z+2$ is safe of size $C$, and $0$ misses $2$. The only neighbours of $0$ in the link at $z$ are $1,4,5$ and $L_0$, all absent from $I$. Consequently adding $0$ can only fail on $I$ itself. Use $I+z+5$ for $3$, whose link neighbours $2,4,L_3$ are absent.

Thus for the coupled private witnesses the transfers go in different directions. The $05$ body $T'$ must block $2$, but a $52$ body $T$ must **admit** $2$ and must block $0$. They cannot be the same body. Copying both original neighbourhoods uncritically need not stop the second demand.

Here is one constructive sufficient test using only contacts. To **pay a blocker at $a$ on $I$** in a row $R$, include an original bare contact of $a$ in $I$ as an isolate of $G[R]$, or include both ends of an edge in $G[I\cap R_a]$. For $a\in P$ use $R_a=N_G(a)\cap P$. All checks are on the final rows.

**Theorem 2.** Suppose $c(A)\le\Delta-2$. Start the two extra rows at $R_5,R_2$ respectively. Enlarge them, preserving representation of their original labels. It suffices that all three conditions hold on the same pair of rows.

1. In each row $i$, pay a blocker at $i'$ on $I-J_i$ for each $I\in\mathcal F_i$.
2. On each avoidance demand pay a blocker at one of $0,3,4$ in either row.
3. On each contact demand pay a blocker at $4$ in either row.

Indeed all those blockers exist in $G$ by the preceding arguments. A simultaneous choice meeting the row conditions stops all the required types, so §2 gives the contradiction. For example, in the absence of cross edges between $R_2,R_5$ both rows may contain the entire union. A copy of the $4$ blockers may then be split between the rows demand by demand, provided each row passes the final checks. The exact stop test of §2 may succeed with fewer contacts. If the extra rows are disjoint one may instead join the two extra vertices by a bare edge, dropping the joint demands altogether.

### Keeping just the private singleton families

There is a useful variant that also saves a vertex. Move $L_2,L_5$ out of $P$ and into the forest set $D=A'\cup L_2\cup L_5$. Recompute $R_i,F(D)$ on this smaller $P$. Use **both** extra vertices, initially nonadjacent. The order loss is now $1+c(D)$. The forest labels are independent. The only extra-to-forest incidences in the original graph are $2$ to $\{1\}\cup L_2$ and $5$ to $L_5$.

Join each extra vertex to every forest vertex carrying an endpoint in its indicated list. Require for every such join that the two rows intersect in an independent set and that no point of the intersection was required to stay bare by check 2 in either row. Keep all other checks. The site graph is bipartite. No K₄ can use two sites by the intersection check, and no required bare contact has been promoted. In a simultaneous return, an old triangle through a forest endpoint, an extra label and an exterior point would give a triangle on their two sites and that point. No triangle occurs just on the returned labels, all of which lie in $N(z)$. This proves the forest gain as before. With no forest site selected the two singleton families now correspond just to private $05,23$ witnesses. In testing a stop by isolation use actual bareness after all joins. The joint family is still required. If the two extra rows are disjoint and no forest vertex joins both extra sites, one may add the bare edge between the extras and omit the joint family.

Thus $1+c(D)\le\Delta$ suffices under the indicated checks. In particular two forest components can be allowed without any extra Ramsey-gap hypothesis.

## 5. A second exclusion at the tight order bound

This test uses no assumption on the components of the row graphs. Let $D_z$ be the opposite-edge graph from [§4](README.md#4-independent-covers-and-minimal-obstructions), i.e. $L_z$ with the single thin opposite $52$ omitted. Put $b=|B_z|$.

Take a link edge $e=ij$ in $D_z$ and a set $X$ of marked neighbours of $z$, avoiding $i,j$, meeting every edge of $D_z$ except $e$. Whenever
$$
                      b+|X|<\Delta,                         \tag{9}
$$
the following conclusions hold in $Q=G-(\{z\}\cup B_z\cup X)$ and even after any further $q$ deletions avoiding $i,j$ with $b+|X|+q<\Delta$.

* Every intrinsically safe $C$-set contains both endpoints of $e$ and gives a private $zij$ witness on adjoining $z$. At least one such set exists.
* The edge $e$ is marked and cannot receive a sign in **any** partial signing splitting every touched triangle in the remaining graph.
* In particular a noncolourable subgraph with no nonempty such signing survives there, still containing $e$.

For the proof let $Q'$ be the graph after the further deletions. Its order $M(C)-b-|X|-q$ exceeds $M(C-1)$, so it has a safe $C$-set by induction and restriction. The only pair in such a set preventing return of $z$ is $e$, because $52$ if present is now bare. This proves the first assertion and markedness. If a partial signing touches $e$, orient it to keep $e$ and erase the other sign. Every kept signed edge becomes bare and every destroyed triangle is paid by one. Safe sets in the edited host were safe in $Q'$ and now avoid $e$, so have size at most $C-1$. Its unchanged order contradicts induction. Finally take a partial signing with largest support and remove its support from the marked graph. Each remaining edge is still in a triangle, since otherwise one could sign it freely. Every triangle touching the removed support was already split, so any nonempty partial signing of the remaining graph could be appended. This proves the last assertion. No cap is transferred to this last subgraph.

For example suppose there are **no leaf spokes** and $\Delta=b+3$, the largest allowed gap for this bare load. Use $X=\{0,3\}$ for $12$ and $X=\{0,2\}$ for $34$. Each trimmed graph has order exactly $M(C-1)+1$. In particular, every $12$ witness obtained from the first trimmed graph omits $5$ by the bare pair $52$. Its body alone blocks $5$, since the safe $C$-set contains $1,2$, $5$ misses $1$ and $52$ cannot complete a triangle without $z$.

Let $\beta_i$ count thick neighbours of $i$ in $B_z$. For both pairs $ij=12,34$ we obtain
$$
 h_i\ge7+\beta_i,\quad h_j\ge7+\beta_j,\qquad
 h_i+h_j\ge15+\beta_i+\beta_j.                             \tag{10}
$$
Each endpoint loses $z$ and at least one thick cycle neighbour in the indicated deletion, besides $\beta_i$ or $\beta_j$. In the last subgraph above each endpoint still has at least five thick neighbours by [Incidence §4](Incidence.md#4-peeling-and-the-two-lowest-multiplicities). If $ij$ has become thin both endpoints lost one more. If it remains thick they cannot both have residual thick degree five, by (2) of the main report. Indeed each would have a pentagon as thick link, giving zero excess but two all-thick triangles on $ij$. This use of (2) needs only absence of a nonempty partial signing, which supplies the rank inequality and rules out triangles with two singleton columns. Thus violation of **either** pair bound, or a full signing of either trimmed graph, excludes this tight case.

## 6. Scope and handoff

The six-neighbour pattern and both private witnesses can occur together with the local rigidity tests. Here is a specialization of [Obstruction §§2–4](Obstruction.md). Start with the exact cone of §1 without leaves. Along each of $01,12,23,34,40,05$ glue a fresh copy of the edge-minimal noncolourable K₄-free graph there, sharing just that edge. There are no mixed triangles involving a copy interior. In a partial signing splitting every touched triangle the six glued edges are forced to zero. On the pentagon the spokes would have to alternate if any is signed. They therefore vanish, followed by $z5$ via $05$, and finally $52$. Every edge except $52$ is thick. Use one selector leaf for **each** triangle and the balanced guards of that note.

This gives a completed noncolourable host with the prescribed six thick neighbours and a private witness for every triangle. It resists any reduction of marked count losing at most a prescribed number of original bare adjacencies. Indeed on each triangle the guarded witness forces internal payment, so a reduction would give a nonempty partial signing. In particular these witnesses also have the two extension and incompatibility properties of the main report, which use only the cap and the stated triangle pattern. The example has order $2C+r$ with $r$ selector leaves and $C\ge2r$ and has the explicit comparison by pentagons and edges. It is **outside** the first-failure order.

**What remains.** The order argument excludes the contact and component subcases above. It does not prove that the forest has enough edges, or that a pair of rows passes both ranks. The concrete residual question for synthesis is to handle the case of $c(A')=\Delta-2$ where $5$ is isolated in $F(A'\cup\{5\})$ and every blocker of one surviving demand is crossed as in §3. At larger component counts the deficit in the forest size must also be addressed. A proof using only the singletons would need to explain the fate of $\mathcal F_{25}$ whenever both extra sites are installed without an edge.

**Provenance.** Paper proofs from the published report `43a8d15d6ae446ed1e90314cde3b60411534abe5` on `research/rr-37-descent`. Its parent, the refreshed synthesis, is still `382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b`. No finite search, solver, imported certificate or kernel proof was used. From this follow-up commit, `git diff --check HEAD^ HEAD` should be silent and `git diff --name-status HEAD^ HEAD` should list only the README update and this new file. The complete two-commit diff against synthesis adds the four files in this directory only.
