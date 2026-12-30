# From blocked holes to triangles with three outside tips

**Result.** On every marked cut, for every deficient target of one optimal wiring, there is a family of rectangles reached from its holes by threatening installed contacts. In a minimal obstruction inside this family, every original crossing contact of each rectangle has a competing original contact outside it. These competitors can be chosen simultaneously for that rectangle. Every original triangle inside has three distinct outside tips, one on each edge. The family must involve multiple demands and even adversarial choices of one triangle per rectangle force an odd cycle of clashes. Section 4 gives an unbounded control and the limit of this conclusion.

## 1. Raise one matching while keeping all the others

Take a minimum-marked first failure $G$ at cap $C$, order $M(C)+1$, with $M(c)=R(3,c+1)-1$. Use a cut $A,B$ crossed by a marked edge. Keep both induced shores, recomputing safety there. Safe sets avoid bare edges and triangles. Two grid cells clash if they share an endpoint and the other two endpoints are adjacent. A legal set has no clash. Installing it as the entire cut makes every contact bare and strictly reduces marks. See [cut rewiring](CutRewiring.md).

Use all pairs $S=(X,Y)$ of inclusion-maximal intrinsically safe shore sets with $r_S=|X|+|Y|-C>0$. Fix one legal $F$ minimizing the positively weighted sum of deficits, then its cardinality, where
$$
 h_S=\min(r_S,\nu(F[X,Y])),\qquad \delta_S=r_S-h_S.
$$
By matching-cover duality some target $R$ has $\delta_R>0$, since otherwise the output has cap at most $C$. Fix **any** such target. Set $l_S=h_S+[S=R]$. For every $S$ take all rectangles $Q=U\times V\subseteq X\times Y$ with
$$
 |U|+|V|=|X|+|Y|-l_S+1=C+\delta_S+1-[S=R].                 \tag{1}
$$
Keep the demand index. Hitting all these rectangles with legal contacts is impossible. Indeed missing one is equivalent to having a cover of size at most $l_S-1$ in some demand (pad the cover as needed). Hitting all would preserve every truncated matching value and raise the target. If $l_S=0$ there are no tests for $S$.

Write $D_Q=F\cap Q$. The empty footprints are exactly the target holes at (1), including the [blocked holes](BatchSwitches.md) for every choice of frozen certificates. Some other holes can have unblocked cells. For $S\ne R$ a singleton footprint is exactly a [private exposure](PrivateRectangles.md) at this size. For the target its ordinary private exposures are one vertex larger and contain tests (1) obtained by deleting one vertex. Keep multiple footprints too.

Let $O$ be the original crossing edges, as ordered cells. Every $Q$ contains an original forbidden clique on $U\cup V$, necessarily crossing. Indeed intrinsic shore safety implies original safety there, and (1) exceeds $C$. Thus $O\cap Q$ contains a bare contact or both spokes of an actual triangle. More generally
$$
 \nu(O\cap Q)\ge |U|+|V|-C,
$$
since deleting a cover leaves an originally safe set. The same argument gives $\nu(O\cap(X\times Y))\ge r_S$ for each demand. One matching therefore handles all tests of any **one** demand, using original contacts alone.

## 2. Propagation on this wiring

Start with no threatened contacts $D$. Activate every $Q$ with $D_Q\subseteq D$. Add to $D$ every member of $F$ clashing with a cell of $O\cap Q$ for an active $Q$. Repeat to stability, retaining all earlier activations. This is a finite least closure. A multiple footprint needs a predecessor for **each** of its contacts, possibly in different rectangles. A threatened contact critical off target activates all its corresponding private exposures. For a critical target exposure, any subtest retaining the sole contact activates too. A released old contact is threatened through a genuine original triangle. A released new contact need only clash in the grid.

If a legal $K\subseteq O$ hits all active rectangles, restrict it to the union of their grids. Then
$$
                         (F-D)\cup K
$$
is legal and hits every test. An inactive test retains a contact outside $D$. This proves the improvement criterion, even when the deletion and restoration are unbounded. Threats are deliberately overestimated. The argument requires no common choice of matchings across different outputs.

There is also a first step using only bare witnesses. Beginning with the holes, process each activated rectangle containing an original bare crossing edge by choosing any such edge and threatening its opponents in $F$. These opponents are all new, since an old opponent would make the chosen edge marked. If this process never reaches a rectangle without such an edge, the chosen contacts are jointly legal and the same proof gives improvement. Thus for **every** such choice there is either a bare-free hole or a reached bare-free rectangle whose nonempty footprint consists entirely of new contacts. In the latter case the rectangle may be a private exposure or require several releases. This statement concerns the first bare-free test, which need not belong to the minimal family below.

## 3. Simultaneous witnesses in a minimal family

Among the active tests choose an inclusion-minimal family $\mathcal H$ admitting no legal hitting set in $O$. It exists by section 2. It spans at least two demands by section 1. For each $Q\in\mathcal H$ choose a legal $K_Q\subseteq O$ hitting the others, discarding redundant contacts. It misses $Q$. Each of its contacts has a private test among the others, and
$$
 \text{every cell of }O\cap Q\text{ clashes with some member of }K_Q.       \tag{2}
$$
Otherwise add that cell. The same $K_Q$ works for all cells of $Q$. The sets for different omissions may differ. They certify necessity only. All footprints and all activation predecessors still refer to the single $F$.

In particular no original bare crossing edge occurs in $Q$. For each original crossing cell, (2) supplies an original triangle with tip outside $U\cup V$, since the competing cell misses the rectangle. All original bans inside are triangles. In each such triangle the internal edge also has a tip in its own shore by intrinsic safety, necessarily outside the selected shore set. The three outside tips are distinct since a shared tip gives a four-clique. This holds for **every** triangle there. In particular the original triangle family inside has transversal number at least $|U|+|V|-C$ by the original cap. All its triangles pass the three-tip test.

Choose one such triangle per member of $\mathcal H$ in any way. On the union of their crossing spokes put **all** clashes. This graph cannot be bipartite, since either colour class would legally hit every chosen pair. It has no triangle, since three pairwise clashing cells share a row or column and would give an original four-clique. Hence every choice forces an odd cycle of length at least five.

A cut criterion follows. If every test (1) either fails the outside-competitor condition (2) even allowing arbitrary legal original competitors outside the test, or admits a triangle whose spokes can be included in one common bipartite clash graph for the remaining tests, the target improves. Equivalently one can apply this filter just inside the closure. For example a marked cut with no crossing triangle having a second tip on each edge is favourable, by applying the contradiction to a deficient optimum. There is a stronger consequence across cuts.

### A common spanning subgraph

Form $L$ in the original graph from all edges of triangles whose **three** edges each have at least two tips in $G$. For every marked cut, keep just the crossing spokes of such triangles crossing that cut. Their clash graph must contain an odd cycle by the preceding argument. In particular

* Each nontrivial marked component is spanned by a **5-edge-connected** subgraph of $L$. Indeed any nontrivial split of the component extends to a cut leaving all other marked components intact. At least five distinct spokes cross in this component.
* On at least one shore the endpoints of these spokes induce a nonbipartite graph in $G$. Project the odd cycle onto the two coordinates, dropping stationary steps. The two closed walk lengths sum to an odd number. The odd walk contains an odd cycle. In particular every marked vertex $v$ has an odd cycle in $G[N_L(v)]$ by the singleton cut. The edges along that cycle need not themselves be in $L$.

Thus a single marked cut with bipartite graphs on both such boundaries forces same-order descent. These conclusions use minimal markedness and the original cap. They do not use a growth estimate for $M$.

## 4. Why the obstruction alone does not certify failure

Take an odd cycle of length $n\ge5$. Replace each position by two independent vertices, joining consecutive classes completely. For each cycle edge add one independent auxiliary vertex adjacent to the two classes at its ends. Add a hub adjacent to all class vertices only, and an isolated vertex $z$. Cut off the hub. This graph is four-clique-free since the classes induce a triangle-free graph and the auxiliary vertices and hub are mutually independent.

In the large shore every edge is supported. If $S$ records the occupied classes, one can take both copies and all auxiliaries except those on edges inside $S$. The best order including $z$ is
$$
 1+n+2|S|-e(S)=1+2n-e(\overline S),
$$
where $e$ counts cycle edges. Equality at $C=2n+1$ occurs exactly for independent complements with all allowed vertices taken. With the hub one needs independent $S$, giving at most $2+n-1+n=2n+1$ by counting copies and auxiliaries.

Any legal original row occupies an independent index set $I$. The top with occupied classes $\overline I$ misses it. Every demand here has rank requirement one. Start with one hub contact per class of a maximum independent $I$. The unique missed top corresponds to that $I$, and each installed contact has a private top by dropping its index from $I$ in the complement description. The hole threatens all installed contacts through neighbouring classes, activating every private top. It need not be blocked on the full grid. The single new contact to $z$ repairs the whole cut. This starting row minimizes the unweighted deficit among original rows only. The unrestricted optimum has zero deficit.

Thus even the coupled original obstruction can persist when a genuinely new contact settles every demand. This family has order $3n+2<M(C)+1$ by disjoint edges. In a first failure the full grid must also resist. For example repeat section 2 with the whole grid in place of $O$. In a minimal insoluble family there, every omitted rectangle is blocked on **all** cells by one legal solution of the others. That family contains a minimal original-contact obstruction by restriction of the domain, so the three-tip conclusion holds on a subfamily. New blockers themselves need not give original triangles. The full-grid family must include an empty footprint since $F$ hits all other tests. The original subfamily need not include one.

I have no proof that Ramsey order rules out these nested obstructions on every marked cut. The result is a symbolic paper criterion. [Checks](contact_closure.py) exercise the closure and the distinction between the two domains.
