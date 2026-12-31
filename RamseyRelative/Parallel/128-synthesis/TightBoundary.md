# Reattaching the boundary of a tight return

**Result.** Consider a universal return of an independent set $A$ in one minimum-marked first failure. If the remainder fills its smaller Ramsey order and the roots admit two compatible classes, then either a specified exceptional edge occurs in the remainder or **every mark is internal to the remainder**. In particular a triangle-free edge-critical remainder is impossible. With slack, a common construction prices the exceptional contacts of arbitrary independent subsets of the boundary.

For the [projected flow](PoolRounds.md#5-exact-price-of-changing-the-pool), the result rules out the one-unit shortfall whenever its minimizing roots have two compatible classes and its actual remainder is triangle-free and edge-critical. There is a sharper consequence for two returned roots at the end. No two extremizers are identified.

## 1. The actual partition

Use [the first-failure hypotheses](StructuralGuide.md). Partition $V(G)=A\sqcup Z\sqcup W$ with $A$ independent of size $a$, $1\le a<C$. Require that every intrinsic safe selection of $G[W]$ can take back $A$ in $G$. Equivalently there is no original bare edge from $A$ to $W$, and any edge of $G[W]$ with a tip in $A$ has no tip in $W$. Indeed a supported pair alone tests the second condition and independence leaves no other kind of obstruction.

Write $k=C-a$. Then
$$
       \ell=M(k)-|W|=a+|Z|-\Delta_a(C)-1\ge0.
$$
Call an edge of $G[W]$ **exceptional** if it has a tip in $Z$ and no tip in $A$. This includes every edge with tips in both $W$ and $Z$, by universal return.

For a class $D\subseteq A$ require that $N_G(D)$ induce a triangle-free graph and that every original bare neighbour of a member of $D$ be isolated in that graph. These are the [common request conditions](CommonRequests.md#1-combining-requests-at-one-new-vertex). Singletons always work. Classes at pairwise distance at least four internally also work. We will use a partition $A=D_1\sqcup D_2$ into two such classes, allowing an empty class. Write $N_i=N_G(D_i)$.

## 2. The cost of replacing several boundary vertices

Let $Z_0$ be the vertices of $Z$ with no original bare neighbour in $A$. For $z\in Z_0$ let
$$
 F_z=\{x\in W:zx\text{ originally bare or }zxi\text{ a triangle for some }i\in A\}.
$$
On $W$ form a list $\mathcal E_z$ of the following sets.

* Each pair $xy$ forming an edge of $G[F_z]$.
* Each triple $xyw$ where $xy$ has tip $z$ and also tip $w$ in $W$.

For every independent $U\subseteq Z_0$,
$$
              \tau\left(\bigcup_{z\in U}\mathcal E_z\right)
                         \ \ge\ |U|-\ell.                         \tag{1}
$$
Here $\tau$ hits each listed set at one or more of its vertices. No compatibility classes are needed yet.

**Proof.** Delete a common hit $X\subseteq W$ and put $B=W-X$. Adjoin one site per $z\in U$ to $G[B]$, on the row $F_z-X$. These rows are individually independent by the pair test. Sites are independent and all new edges are bare. The resulting graph is four-clique-free and retains exactly the intrinsic marks of $G[B]$.

Take any safe selection with old part $T$ and site indices $I$. Replace the sites by their real vertices and insert all of $A$. The set $T$ can take $A$ by the universal return, since it stays safe in $G[W]$. A bare contact from $I$ to $T$, or a triangle using one point of each of $I,A,T$, would meet a selected row. No bare edge joins $I$ to $A$. A triangle with $z\in I$ and $x,y\in T$ would require a surviving tip $w\in B$ on $xy$ by intrinsic safety, contradicting the triple hit. Independence of $A$ and of $U$ excludes the rest.

Thus the output has rank at most $k$ and order $M(k)-\ell-|X|+|U|$. This proves (1) by smaller-cap comparison and actually constructs a descent if it fails. The same proof works for a chosen $X$ and all simultaneously cleared rows. In particular the boundary points cleared by any $X$ have independence number at most $\ell+|X|$.

For any projection choosing one vertex per record, Hall with deficiency matches at least $|U|-\ell$ labels to different points of $W$, by (1) on each subfamily. There are also at least $\lceil(|U|-\ell)/4\rceil$ vertex-disjoint records with distinct labels when $|U|>\ell$. Indeed take a maximal such family of size $s$. Its at most $3s$ points cover the lists of the unused labels, giving $3s\ge |U|-s-\ell$.

## 3. Where the records have to live

Suppose now that the two classes exist. Every record in section 2 contains an exceptional edge with tip its own label $z$.

For a triple this follows directly from universal return. For a pair $xy$, neither $zx$ nor $zy$ can be bare since $zxy$ is a triangle. Therefore those two edges have tips in $A$. If $xy$ also has a tip in $A$, choose a root tip on each of the three edges. Two lie in the same class. Their two edges put the entire triangle in that class's neighbourhood, impossible.

In particular for independent $U\subseteq Z_0$, the graph of exceptional edges having a tip in $U$ has vertex cover number at least $|U|-\ell$. A cover hits the lists in (1). The triple formulation additionally allows paying once for a shared internal tip.

At $\ell=0$, absence of exceptional edges implies $Z_0=\varnothing$. The next step uses minimum markedness to deal with **all** the remaining contacts.

## 4. Confinement of the marks

We prove a local statement. Assume every $z\in Z$ has a bare neighbour in $A$, there are two compatible classes, and there is no exceptional edge. Then all marks of $G$ lie in $G[W]$ and are marked there.

We use a simple consequence of minimum markedness. No neighbourhood graph can have a bipartite connected component containing an edge. Otherwise at its centre drop the contacts to one shore of that component. Contacts to the other shore become bare since all their supporting triangles used the dropped shore. Every lost triangle now contains such a bare contact, and old bare edges survive. Rank does not increase and marks strictly decrease.

Give each $z$ a colour $i$ of a class containing a bare neighbour of $z$. Points of each colour form an independent set since they are isolated within $N_i$. Also a point of colour $i$ has no neighbour in $N_i$.

Fix $w\in W$ and look at the link $G[N(w)]$. In this link the edges internal to $W$ are in components completely separate from any edge touching $A\cup Z$. Indeed a link vertex $x\in W$ incident to an internal link edge makes $wx$ supported in $W$. The edge $wx$ can have no tip in $A$ by universal return and none in $Z$ by absence of exceptional edges. Hence $x$ has no outside neighbour in the link. This applies to every vertex in a nontrivial internal component.

Discard those internal components temporarily. The remaining $W$-vertices of the link are independent. We show the rest of the link is bipartite.

* If $w$ sees neither class, there are only the two colours on $Z$ and isolated $W$-vertices. An edge from $Z$ to a remaining $W$-vertex $x$ would force a root tip on $wx$.
* If $w$ sees both classes it sees no point of $Z$, leaving the independent sides $A$ and $W$.
* Otherwise suppose $w$ sees just $D_1$. Its $Z$-neighbours all have colour 2 and are independent. Split them into those in $N_1$ and the others. A neighbour $z\in N_1$ cannot see a remaining link vertex $x\in W$. Otherwise $wx$ has a tip in $A$, necessarily in $D_1$, and $w,x,z$ form a triangle in $N_1$. Thus put the $Z$-neighbours in $N_1$ with the remaining $W$-vertices and put the other $Z$-neighbours with the roots. Both shores are independent.

The link observation eliminates every triangle meeting both $W$ and its complement. On $A\cup Z$ there are three independent classes, namely $A$ and the two colours. Every link there is bipartite, and its edges cannot connect to a triangle through $W$. The observation eliminates these triangles too. This proves confinement.

In particular if $\ell=0$ and no exceptional edge exists, then $A$ and $Z$ consist entirely of unmarked vertices, $Z=N_G(A)$, and $G[W]$ contains a triangle. Indeed a first failure must have a mark by the ordinary Ramsey bound. This conclusion also shows what goes wrong with a proof that treats only the vertices of $Z_0$.

## 5. Edge criticality and the flow shortfall

At $\ell=0$, every exceptional edge $xy$ that is bare in $G[W]$ is **redundant** for the intrinsic rank of $G[W]$. Otherwise removing it gives a safe $(k+1)$-set. In the original graph this pair is supported by a boundary tip. All other original conflicts inside that set are excluded by safety after erasure. No triangle through $A$ can use $xy$, which has no tip in $A$, and all other selected pairs can take $A$ by universal return applied to each pair. This would give $C+1$ points.

Thus a tight remainder either has an internal triangle, or has a redundant edge with a boundary tip and no root tip, or the two-class hypothesis fails. In particular a triangle-free edge-critical remainder is impossible for two compatible classes.

For a [flow shortfall](PoolRounds.md#5-exact-price-of-changing-the-pool) with demand four, take any minimizing set $A$ of departures, $Z$ its projected boundary and $W$ the remainder. These are an actual universal return with $\ell=0$ and $\Delta_a(C)=5a-2$. The case $a=C$ is impossible by $M(C)\ge5C-1$ as proved in [Rainbow contacts](RainbowContacts.md#1-paying-for-every-subpool). The preceding theorem applies to every such cut separately.

**Corollary.** If two labels witness the shortfall, the actual remainder must contain a triangle. Indeed $k=C-2\ge11$, and $\Delta_2(C)=8$ forces two consecutive four-point gains by the ordinary merge. The [inherited edge-criticality result used in LossNine, section 1](../111-synthesis/LossNine.md#1-the-hypotheses) says that under these two gains every triangle-free rank-$k$ extremizer is edge-critical. The labels form two singleton classes. This deduction uses no new Ramsey jump estimate and assumes nothing about unrelated extremizers.

**Control.** On an eight-cycle with opposite chords the chord $04$ is redundant. An independent four-set after its removal would have to be an alternating shore of the cycle and each shore still has a chord. The original graph has rank three, attained for example on $0,2,5$. Give $04$ a new tip $z$ and add a leaf $i$ at $z$. Take $A=\{i\}$ and $Z=\{z\}$. The full graph has rank four by the bare leaf edge and redundancy, and the remainder is a triangle-free extremizer at rank three since $M(3)=8$. Indeed a triangle-free graph on nine points either has a degree of at least four or has a degree at most two by parity. In the second case at least six points outside the closed neighbourhood give an independent triple by the elementary six-point Ramsey bound. The exceptional chord is the only edge supported across the boundary. This graph is below first-failure order and illustrates the redundancy alternative only.

[Checks](tight_boundary.py) test the common reattachment, the link partition, and a control showing why a redundant edge matters. The argument does not exclude internally marked remainders or arbitrary incompatible root families.
