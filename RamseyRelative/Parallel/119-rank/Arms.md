# First-failure tests on triangle components

Paper supplement to [Split](Split.md). Use the original hypotheses of [119](README.md), full guardability and the first-failure order. Use smaller-cap comparison only for order and global minimum marks only at the input order and cap. There is no assumption of signability on an induced shore.

Here are two further exclusions. The first uses the order gap and applies even without full guardability. The second forces a **cover by compatible pairs** of the two-sided selections of Split. It gives a strict loss in the original ranks or a same-order repair if that cover fails. It can distinguish selections with identical site hits. The general exclusion remains open.

## 1. Two independent rows at lower cap

Write $D_0=G[D]$ in this note. All component and triangle tests start in this graph, **before** completion. Use either row
$$
 L_u=A\cup Q\cup\{p\},\qquad L_x=B\cup Q .
$$
For a row $L$ call the edges inside it pins. They run between $A,Q$ or $B,Q$ respectively. Indeed $p$ misses the whole neighbourhood of $u$. Every pin is marked in $G$ via the indicated root, even if bare in $D_0$. No triangle contains two pins, since the third edge would also be inside this bipartite row.

**Order test.** Suppose a spanning subgraph $F$ of $D_0$ makes one row $L$ independent, retains all originally bare edges of $D_0$ except possibly pins, and for each triangle of $D_0$ either retains the triangle or retains at least one of its edges as a bare edge in $F$. This is impossible at first failure.

Indeed add two nonadjacent sites to $F$, one seeing $H$ and one seeing $L$. Both rows are independent, even when they overlap. No triangle is created, so the output is $K_4$-free. A safe exterior selection is ambient-safe in $G$, since the only possibly missing original bare constraints of $D_0$ are marked in $G$, and all triangle constraints hold. Thus $y,l,v$ return, with $w$ also if the $H$ site is selected. When the $L$ site is selected the exterior misses $L$, hence it is even intrinsically safe in $D_0$ since no exceptional pair can be selected. With $Q$ absent the corresponding extra root returns by [Bare §2](../../JointRepair/Bare.md), including the enlargement for supported contacts to $J$. For $u$ the bare contact $p$ is excluded too. Thus the cap is $C-3$. But
$$
 |D|+2=M(C)-12>M(C-3)
$$
by $\Delta_3\ge13$ from [MixedRows](../../JointRepair/MixedRows.md). This proves the test. In particular a contradiction at this step excludes the host itself, without presuming a smaller-cap mark minimum.

## 2. What must persist on each arm

Group the triangles of $D_0$ by chains sharing an **edge**. A component consists of the triangles in one group and their edges. Vertices may be shared between components, edges cannot. Every triangle witnessing an edge of a component lies in it. All conditions on triangle retention and bareness in §1 can therefore be checked component by component. Delete the bare pins of $D_0$ separately.

For each arm there must exist a single component $P$ on which **no** deletion of edges containing all its pins leaves every old triangle intact or with a surviving bare edge. Otherwise combine the deletions for that arm, keeping untouched components without pins, and use §1. The two arms may give the same component. Each such $P$ satisfies all of the following.

1. There is a triangle $aqt$ in $P$ with pin $aq$ ($q\in Q$, $a$ in the indicated other class) for which **both** $at,qt$ still have triangle witnesses after deleting **all** pins of that arm. Otherwise deleting just those pins works. The alternative witnesses are different from each other by clique exclusion, and different from the lost tips. In particular unsupported first contacts alone cannot account for either arm.
2. There is no two-colouring of its edges splitting every triangle with all its pins the same colour. Keeping only the opposite colour makes all retained edges bare and meets every triangle. In a component admitting a splitting colouring, every such colouring must therefore use **both** colours on the pins. This forces at least two pins there. For a component with a single pin, ordinary unsignability is necessary.
3. The graph of the component outside $L$ is not three-colourable. Otherwise use three colours there and two more on the independent parts of $L$. Map these five colours to the vertices of a pentagon, placing the two row colours consecutively. Colour edges by whether their images are sides or diagonals. Both colour graphs on the five labels are triangle-free and every pin maps to a side, contradicting 2. In particular the exterior of the row in this component contains a nonempty subgraph of minimum degree at least three, by greedy deletion.

There is also a size constraint on the failed edit. Delete just the pins everywhere and install the two sites of §1. A safe selection of size $C-2$ exists by order. It must contain a lost triangle inside its exterior part, since otherwise the same returns prove the cap. Hence it contains a pin, cannot take the $L$ site, and uses at least $C-3$ exterior points. Both other edges of that triangle are still marked. This last large selection need not use the particular component in 1–3.

These assertions concern $D_0$. A subsequent deletion of a now bare pin might destroy the sole protection of an earlier lost triangle. We do not iterate the bare-pin exception.

## 3. Simultaneous choices for Split

First $r+g\le C-4$ by 119 §2. At equality fix one full guard, including any allowed extension. Use the unthinned completion and sites to form $K$ as in Split. If it respects the cap, this is the repair. Otherwise fix any compulsory $b$ as there. The next test also works starting with any spanning subgraph $F$ of $D_0$ projecting intrinsic safety to $D_0$ and using its own completion for $K$. Take $F=D_0$ by default. Compute all triangle components below in $F$. In particular a bare pin exception from §1 is **not** allowed here.

In any collection of distinct triangle components choose one splitting edge colouring per component. No colouring is required elsewhere. For each component independently retain either colour and delete the other. Call this vector of retained colours $\omega$. It has $2^m$ possibilities for $m$ components. Retained edges there become bare, and every lost triangle contains one. Every previously bare edge remains bare. Hence safety projects back to $F$. Now redo the $H,B$ completion and install the same sites, obtaining $K_\omega$. All added edges are bare by [119 §1](README.md). These outputs have strictly fewer marks than $G$, even if no component was chosen.

Safety in $K_\omega$ projects to safety in $K$. Indeed, any pair added by the original completion was missing with no common neighbour in $F$, hence is added again. Site edges are unchanged. The remaining claims follow from projection on $F$. In particular a violation still uses $p,b$ by the original ranks. All arguments of Split apply to $K_\omega$ since the only thinning property needed is projection, with the candidate tests evaluated afresh. Common witnesses of $p,b$ in $K_\omega$ are precisely common witnesses in $F$ retaining both spokes. No site sees both endpoints, and neither independent shore can supply a common witness by completion.

### A cover test using the original selections

Build a finite list in $K$, **before** choosing $\omega$. For each common witness $z$ of $p,b$, take ordered pairs $(T_p,T_b)$ of safe $C$-sets of $K$ off $p,b$ containing $z$. Require each to pass its own side of [Split §§3–4](Split.md), including site compatibility with that endpoint. Use the actual sets, with no equality condition between them.

For a triple $(z,T_p,T_b)$ impose the following requirements on $\omega$ whenever the edge concerned belongs to a chosen component.

* Retain $pz$ and $bz$.
* Delete every edge of $F$ internal to $T_p$ or internal to $T_b$.

In the second rule take the union of the two edge lists, without counting edges just running between the two selections. An edge required retained fixes its component to its colour. An edge required deleted fixes it to the other colour. Discard triples with contradictory requirements. The remaining partial assignments specify subcubes of the binary cube. Merge duplicates and discard cubes contained in another. Write $\mathcal P$ for the remaining patterns, $d(P)$ for the number of coordinates fixed by $P$.

**Theorem.** If $r+g=C-4$ and there is no same-order repair, these cubes cover the entire cube. In particular
$$
 \sum_{P\in\mathcal P} 2^{-d(P)}\ge1 .
$$
Thus a failed cover gives a repair at the original ranks. For example, if each compatible pattern fixes at least $k$ coordinates, at least $2^k$ distinct maximal patterns are needed. If the sum is exactly one, they must be pairwise disjoint. These counts use distinct requirements, even when many selections have the same requirements.

**Proof.** Fix any $\omega$. If $K_\omega$ itself fails and all its splits fail, [Split §3](Split.md) gives a common witness $z$ and the two $C$-sets in $K_\omega$. They project to $K$ and satisfy the indicated tests there. For the rank tests, any bare edge of $K$ remains bare, so the available domains calculated there can only be larger. The spokes to $z$ survived, whereas no selected edge within either set can have been retained in a signed component, since it would now be bare. Thus one listed pattern contains $\omega$. This argument is pointwise in $\omega$. The inequality follows by counting the $2^{m-d(P)}$ vectors in each cube, with strict overcount if any two intersect.

Conversely, for an uncovered vector use $K_\omega$ if it respects the cap. Otherwise some split must work by the preceding implication. One may try all subsets of the surviving witness set and use the exact test of Split §2 with marks recomputed in every output. All constructions have order $n$, are $K_4$-free and lose at least the mark $yv$. $\square$

For example, a witness with oppositely coloured spokes in one component is eliminated outright. Even for a witness with **both spokes bare**, two otherwise eligible selections cannot serve together if they use opposite colours in the same chosen component. A single selection using both colours also drops out. This gives an exclusion independent of the available-point thresholds. Nothing requires either selection, or even the witness, to persist under a change of guard.

## 4. Payments even with bare spokes

For this part take a full guard without extensions into $W_0$. Form a bipartite graph of possible additions between $X$ and $W_0$. Include a pair if it is missing in $F$ and has no common neighbour there. Both endpoints are outside $H\cup B$ and the $W_0$ endpoint has no site neighbours. Thus every listed pair stays missing with no common neighbour in each $K_\omega$. More pairs can be available if the list is recomputed for a particular vector.

Use a conflict graph on the listed pairs. Join two if they share an endpoint and their other endpoints are adjacent in $F$. **Any independent set of this conflict graph may be added together** in every $K_\omega$. A triangle with one added edge is ruled out by the common-neighbour test, two by the conflict rule (no completion edge is internal to $X$ or $W_0$), three by bipartiteness. These edges become bare. They leave the common witnesses at $p,b$ unchanged. Safety still projects and the sites are unchanged. Consequently Split §3 applies again, and neither of its two selections may contain a chosen pair.

For each triple in §3 before merging let $D'$ be the set of listed pairs contained in at least one of the two selections. A choice of independent additions meeting $D'$ kills that triple. In particular try just the pairs from its own $z$ into $(T_p\cup T_b)\cap W_0$. This tests vertices in the **actual two selections**, even if neither selection uses a top on $W_0$. For fixed $\omega$ an independent set meeting the lists of all compatible triples gives a repair, using a split if needed.

Here is a counting version. Take any mutually noninteracting blocks of options in the conflict graph, meaning disjoint nonempty vertex subsets $V_i$ with no edge between different blocks. There is no restriction within a block. Choose one vertex per block independently and uniformly. For each triple with consistent colour requirements record its pattern $P$ and the sets $D_i=D'\cap V_i$. Keep distinct records, with no containment pruning from §3 unless containment holds also for the allowed block choices. In the absence of a rank loss or repair,
$$
 \sum_{(P,(D_i))} 2^{-d(P)}
 \prod_i\left(1-\frac{|D_i|}{|V_i|}\right)\ \ge\ 1.
$$
Indeed every vector and simultaneous choice must leave a triple, and each record covers exactly the displayed fraction of the product space. The inequality follows by the union bound. Singleton blocks implement fixed additions. The argument works also for $m=0$ and arbitrary bare spokes. A failure of the inequality finds a repair by finite search over the same choices. Passing the inequality is only necessary.

**Order input for the option sets.** For $z\in X$ let $s_z$ count its neighbours in $F$ that have a neighbour in $W_0$ in $F$. Every excluded $W_0$ point is in $N_F(z)$ or in one of these $s_z$ neighbourhoods. Each such neighbourhood meets $W_0$ in at most $r$ points, using original ambient marks and clique exclusion in $G$. Thus there are at least
$$
 |W_0|-|N_F(z)\cap W_0|-s_z r
$$
options from $z$. At first failure [Payment §1](Payment.md) gives $|W_0|\ge4r+2g-7+M(C)-7C+25$ if the original unedited construction violates. In particular $s_z\le3$ leaves at least $2g-7+M(C)-7C+25>0$ options. This is a domain bound. It does not imply that the options hit a particular $C$-set.

For a direct exclusion, let $Y_z$ consist of the $W_0$ points with no option from $z$. Suppose for each candidate witness $z$ one can choose an independent subset $I_z$ of its options (viewed as points in $W_0$), with disjoint choices for adjacent witnesses. Adding all these stars is legal by the conflict rule. For every row of Split §4 through $z$ replace its first rank by
$$
 \rho\big((W_0-I_z)-N_0(z)\big)
$$
where $N_0(z)$ is computed in $K$. This rank uses the original ambient marks. The replacement follows since both projections contain $z$ and all points of $I_z$ are now forbidden. If for each witness it removes every row on at least one side, a repair follows. In particular one may take all options when $W_0-Y_z$ is independent for each witness and these sets are disjoint for adjacent witnesses. Then the rank can be bounded by $\rho(Y_z)$. No common selection has been used in any of these tests.

## 5. The same choices in the order test

Take $F=D_0$ here. For each vector and simultaneous set of additions in §4, perform the signing and additions in the exterior alone. On **each** arm separately delete the pins of that arm still present, then install the two sites of §1. These are legal graphs. Indeed the additions were bare before pin deletion and cannot gain a triangle by deletion. They join $X$ to $W_0$, so neither site row acquires an edge.

Order forces a selection of size $C-2$ in each output. Its exterior part must contain a triangle of $D_0$ with a pin. To see this, all originally bare nonpins still survive, so if no original triangle is selected the return proof of §1 works. No triangle without a pin can be selected, since an untouched triangle remains and a signed one without a pin keeps a bare edge. Consequently the row site is absent. In an unsigned component any selected original triangle needs the two alternative witnesses of §2. In a signed component its pin **must be the only edge of the retained colour** in the triangle before pin deletion. Otherwise at least one nonpin is retained bare.

In particular one may refine the product count by attaching two exterior sets $E_u,E_x$ to each triple. Each has size $C-2$ or size $C-3$ missing $H$ in the latter case. Each contains a triangle as above, avoids originally bare nonpins, and on its own arm forbids the retained colour of every selected signed nonpin (that is, the edge must be deleted by the signing). Add these requirements to $P$ and include options inside either new set in $D'$. Discard inconsistent records and count distinct resulting records as in §4. The same lower bound of one follows because both order selections must exist for the very choices under test. This argument imposes no agreement of vertices between any two selections. The order selections are in different edited graphs and are not asserted safe in $K$.

## 6. Boundary

The order test requires a component resisting the prescribed deletions on each arm. This is stronger than just finding an alternating path as a local test. For instance in the local construction of [Obstruction §2](Obstruction.md), the only $A,Q$ edge is $A_0Q_0$. Its endpoints have no common neighbour in $D$ by the edge list (the matched partners are distinct and $Q_0$ has no core neighbours). Deleting it makes $L_u$ independent with no lost triangle. The same holds for $B_0Q_0$ on the other arm, and both statements persist under the path subdivisions of Split §5. These examples therefore fail the first-failure test directly.

What is missing is a proof that the product cover fails whenever the two order obstructions occur. In particular the bounds allow a triple with bare spokes whose two selections have no edge in the chosen components and no usable pair in the option blocks. Such a record alone covers the product space in §4. Section 5 still permits order selections supported by triangles in untouched components, without further restrictions on the vector. Neither its realizability at first failure nor its exclusion follows here. The general strict-loss or repair assertion remains open.

All arguments are paper proofs. The product-space counts are symbolic, with no computational exclusion, new Ramsey endpoint or compiled Lean claim.
