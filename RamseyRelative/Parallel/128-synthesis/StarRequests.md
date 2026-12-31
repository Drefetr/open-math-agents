# Local requests from a maximum independent set

**Result.** On $p$ independent labels put any triangle-free graph $F$. A maximum independent set of $F$ gives $p-\alpha(F)$ local requests attaining the full [vertex-cover bound](CoverRequests.md) whenever their contact tests pass. Each request involves only one label outside that maximum. Arbitrary failures have an exact price given by a minimum of ordinary matching numbers. The resulting order test works for every pool and every template in one first failure.

A family in section 5 has gain $p-o(p)$ from these local requests while partitioning the same labels into groups with common requests gives at most $o(p)$, including after extra deletions. Section 4 explains why the site edges can also matter.

## 1. Using a maximum only in the template

Take a four-clique-free graph $H$, an independent set $I$ and a deletion $X$ outside $I$. Put $p=|I|$. Let $J_i=N_H(i)-X$ and $J(B)=\bigcup_{i\in B} J_i$. Use bare and marked status in $H$ throughout. A request $B$ is legal if $J(B)$ is safe (no bare edge or triangle) and every original bare neighbour of a member of $B$ in this union is isolated in the union.

Take a triangle-free graph $F$ on $I$. Choose **any** maximum independent set $L$ of $F$ and call $D=I-L$ the centres. At each centre $d$ put
$$
                 Y_d=N_F(d)\cap L,\qquad B_d=\{d\}\cup Y_d.
$$
Keep any $R\subseteq D$ satisfying both tests below.

* Every $B_d$ for $d\in R$ is legal.
* For $ij\in E(F[L\cup R])$ the rows $J_i,J_j$ are disjoint.

Add $F[L\cup R]$ to $H-X$. Install one fresh site for each $d\in R$ adjacent just to $J(B_d)$, with no site edges. Leave all dropped centres in place as old vertices. **The order gain is $|R|-|X|$ and the rank does not increase.**

Indeed the added label edges are bare. The site rows are triangle-free and any old edge receiving a tip was marked in $H$. Hence an output-safe selection has old part $T$ safe in $H$. Each selected site makes all of $B_d$ available to join $T$ in $H$, by the bare neighbour and triangle tests. Return the centre itself whenever it is missing. Let $W$ be the remaining selected indices, those already in $T$. They are independent in $F$. For every $U\subseteq W$,
$$
                   \left|\bigcup_{d\in U}Y_d\right|\ge |U|.          \tag{1}
$$
Otherwise replacing this union in $L$ by $U$ would enlarge $L$. Every leaf in these sets is missing from $T$ by the added label edges. Hall gives distinct missing leaves to pay for all of $W$. The simultaneous returns are safe by independence of $I$ in $H$.

With $R=D$, the count is exactly $\tau(F)=p-\alpha(F)$, the maximum possible for the decoder with nonadjacent sites, since selecting all sites and $L$ leaves only $|D|$ missing labels. No compatibility is required between the rows of two different centres except for disjointness when joined in $F$. A centre may be dropped without changing any other request.

## 2. An exact matching formula for the net gain

Fix $F,L$ before the deletion. Make a list of records, each consisting of a nonempty set of centres and a nonempty set of exterior points.

1. For every $ij\in E(F)$ and every common neighbour $x$ in $H$, record $(\{i,j\}-L,\{x\})$.
2. For each $d$ use the full row $N_H(B_d)$. Record $(\{d\},P)$ for each bare edge or triangle $P$ inside it. Also record every internal edge $P$ with an endpoint bare-adjacent to some label of $B_d$.

A record disappears exactly when one of its centres is dropped or one of its points is deleted. In particular dropping a centre outside $B_d$ never requires recomputing $B_d$. Choose one centre and one point **independently per record** and join these in a bipartite graph $K_\pi$. Then
$$
   \boxed{\displaystyle
     \max_{X,R}(|R|-|X|)=|D|-\min_\pi \nu(K_\pi).}                     \tag{2}
$$
A vertex cover of any projection hits all original records. Conversely, project each record towards an arbitrary member of a minimum transversal, choosing the opposite end freely. The same transversal covers this projection. Apply bipartite matching and cover duality. This equality optimizes the stated two tests. It need not find every possible recovery.

In particular any upper bound $s$ on the gain forces at least $|D|-s$ distinct centres matched to distinct physical contacts in **every** projection. Each conflict between two centre rows can be charged to either one. This is stronger than counting the centres whose tests fail before deletions.

## 3. Applying order without a common row

Write $M(k)=R(3,k+1)-1$. In a [first failure](StructuralGuide.md) of order $M(C)+1$, let $H$ have rank at most $k<C$ and slack $\ell=M(k)-|H|$. Then (2) is at most $\ell$ by smaller-cap comparison. In particular take $r$ least with $M(r)\ge p$, restrict an ordinary triangle-free extremizer to $p$ vertices and permute it arbitrarily onto $I$. Its independence number is exactly $r$. Every choice of a maximum and a projection must match at least $p-r-\ell$ centres.

There is a direct version in the original $G$. Take independent $A\cup I$ with $a=|A|>0$. Remove $A$ and any $Z$ outside the pool covering every original bare neighbour and link edge of $A$. Use the remaining rows and compute all forbidden sets with status frozen in $G$. The same proof decodes old points and all requested labels in $G$, then puts back $A$. Thus for every $F,L,\pi$,
$$
       \nu(K_\pi)\ge |D|+\Delta_a(C)+1-a-|Z|,
       \qquad \Delta_a(C)=M(C)-M(C-a).                             \tag{3}
$$
This uses one output of order $M(C)+1-a-|Z|+|R|-|X|$ at cap $C-a$. If the preliminary return used only intrinsic safety, use (2) in that actual remainder instead. Its newly bare edges must then be included.

**A counting consequence.** Fix $b$ independent leaves and a disjoint set of candidates, all independent together in $H$. Suppose the leaf rows are disjoint from every candidate row and the union of all leaf rows together with any one candidate row passes the two legality tests for those labels. There is no test between different candidate rows. If
$$
                \ell < M(b)-b,
$$
any $\ell+1$ candidates include two with a common neighbour. In fact for every $t\le M(b)-b$ candidates at least $t-\ell$ distinct candidates can be assigned distinct points shared with other candidates, even after prescribing a charge end for each overlap along the chosen template. To prove this, take a triangle-free extremizer with a maximum of size $b$ and keep just that maximum and $t$ other vertices. Assign the maximum to the leaves. Only the first type of record between centres remains. Apply (2). Legality passes to subsets because the isolation requirement concerns only the requested labels.

## 4. When the maximum condition can be relaxed

Choose independent leaves $L$ in $F$, without assuming maximum. Keep all centres, and allow a triangle-free graph $Q$ on the sites with disjoint rows along its edges. Require the two tests of section 1. In addition to being independent in $F[D]$, the centres needing leaf payments are independent in $Q$. Thus the exact condition for this decoder becomes
$$
      |N_F(U)\cap L|\ge |U|\quad
      \text{for every independent }U\text{ in }F[D]\cup Q.           \tag{4}
$$
Necessity follows by selecting exactly such $U$ and their sites. There are no contacts from sites to labels, and the only missing labels those sites request are in $N_F(U)\cap L$. Equivalently $L$ must be maximum in the graph obtained by adding $Q$ on the centres of $F$. This union may have triangles although neither installed layer does.

**The same matching formula remains exact.** For templates satisfying (4), add a record $(\{d,e\},\{x\})$ for every $de\in E(Q)$ and every exterior point shared by $N_H(B_d)$ and $N_H(B_e)$. Retain the induced site graph on the surviving centres. Condition (4) passes to restrictions on the centres because the leaves stay in place. The record argument for (2) and the order test (3) therefore hold without requiring $L$ maximum in $F$ alone.

For a strict example use three leaves and six centres requesting, besides themselves, the three singletons and the three two-element subsets, once each. Use disjoint, mutually anticomplete old rows. Include the incidence edges and join each singleton centre to the complementary two-element centre in $F$. Place two edges of the triangle on singleton centres in $F$, the last edge in $Q$. There are no triangles in $F$ since joined centres have disjoint leaf sets and the centre graph there is a tree. The site edge also sees disjoint rows. For (4) at most one singleton is selected. With none, any subfamily of the three pairs has enough leaves. With one, only the two pairs containing that singleton are allowed, so again there are enough. Without the site edge the two nonadjacent singleton centres and their union centre violate (1). This is a local check of the distinction.

## 5. Why one global request can be too expensive

Choose $p=M(b)$ along a sequence with $b=o(p)$ using the [unbounded ratio construction](ReturnSlots.md#2-a-recovery-theorem). Use an independent pool of $p$ labels and fix a triangle-free extremizer $F$ on them with maximum $L$ of size $b$. Write $D=I-L$. Let $m=M(p)+1$. Build the following graph using private vertices in each copy.

* For the leaves use $m$ disjoint edges each having all leaves as tips.
* For each pair of centres $d,e$ take $m$ copies of a triangle $xyz$. Join $d$ to $x,y$, and join $e$ to $z$ and a fresh $w$, with $zw$ present. Either order of $d,e$ works.
* Give each label a private pentagon with two nonadjacent universal tips, the label and a fresh point.

All edges are marked. There is no four-clique, as the old labels are independent, their links are disjoint unions of edges and cycles, and the exterior contains no four-clique. Each centre row is disjoint from every other label row. Every star passes because its union has at most one centre and the leaf rows together induce a matching and pentagons. Thus section 1 gains $p-b$ without deletion.

Compare any partition of any subset of the same pool into legal common requests with nonadjacent sites paid separately within each block. Up to $M(p)$ exterior deletions, no legal block can have two centres since an entire triangle survives inside their union. No two leaves can be joined by a bare edge since they still have a common neighbour. Thus within each block the added graph has cover number at most one, and every positive block uses at least one leaf. The total gain is at most $b$. The [disjoint-row partition](SafeNeighbourhood.md#4-a-restriction-inside-every-smaller-cap-remainder) likewise allows at most one centre and one leaf per block, giving at most $b$ gain. Even mixing the two kinds of blocks respects this bound. Beyond $M(p)$ deletions neither partition can pay, by superadditivity of $M$ and the bound of one extra site per label for the common requests. This comparison does not bound arbitrary overlapping requests. The family is below first-failure order and isolates the value of reusing the same leaves.

[Checks](star_requests.py) exercise the matching formula, the decoder and both controls. The argument is a symbolic paper proof. It does not force a profitable template in every first failure.
