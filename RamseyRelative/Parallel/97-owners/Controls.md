# Controls and sharp distinctions

These are direct examples and finite checks. None is claimed to have the extremal order or the minimum-marked property of a first failure.

## 1. A cap breach

Take three independent roots $0,1,2$ with $1,2$ isolated. Let $u,v,w,z,s,t$ be old vertices. The edges are

$$
 0u,\ 0v,\ 0w,\ uv,\ uw,\ uz,\ vz,\ ws,\ zt.
$$

The triangles are $0uv,0uw,uvz$. This graph $R$ is $K_4$-free. Its safe rank is six. Use at most two vertices of $0uv$, one from each bare pair $ws,zt$, and the two isolated roots. Equality holds with $u,v,s,t,1,2$.

Take $X=\varnothing$. Give every copy of 0 the row $\{u,w\}$ and the others empty rows. This meets both link edges and passes every literal test. In the output $uv$ is marked through $z$ and the spoke to $u$ is marked through $w$. The old set $\{u,v,s,t\}$ is compatible with five independent sites, giving **nine**. In the [93 table][table] retaining groups 0 to 2 these sites can be $0,2,6,7,12$, with the old labels kept distinct from site labels. This exceeds $6+2$. In particular one cannot simply count the marks of literal owner rows and invoke minimum marks.

## 2. A strict optimum gap under literal coverage

Use the three groups of the same site graph and independent roots. In group $i$ make one nonempty independent bundle $L_a$ per site $a$ of that group. For every pair of sites $a,b$ in different groups **not** joined by a matching edge, create a point belonging to $L_a,L_b$. Use no other bundle points. All other points introduced below are private.

In each group take a cyclic order of its three sites and form the blown-up nine-cycle with successive paths

$$
 L_a\ \text{–}\ l_a\ \text{–}\ r_a\ \text{–}\ L_{\operatorname{next}(a)}.
$$

A bundle incidence joins the whole bundle. Call the six $l,r$ points high. Join each root to its own cycle. For each cycle edge add a private old witness adjacent only to its two ends. There are no further edges. Before adding witnesses the old graph has no triangle, since high-high edges are disjoint and their ends have disjoint low neighbourhoods. Root links are exactly the blown-up cycles. All links are triangle-free, and the degree-two witnesses cannot create a $K_4$. Every old edge is intrinsically marked.

At copy $a$ take $L_a$ and the four high points other than its two high neighbours. This covers the link. The only contacts shared across groups occur at compatible sites. In each row precisely one high-high edge has both ends selected. Thus there are 18 marked spokes. Every cover of a link contains some edge, since an independent cover would bipartition a graph containing an odd cycle. This proves optimality for unequal copies.

Majority selects all six high points in each group and costs 54 spokes. In a repeated assignment, if every group took a whole bundle, the three corresponding sites would have to be pairwise matched, since otherwise a bundle point has two owners. The site graph has no triangle. In at least one group no whole bundle is taken, forcing all six high points. The remaining two groups each need at least two marked spokes per copy. Thus the repeated optimum is at least $3(6+2+2)=30$. Equality uses all highs in one group and the rows of a matched pair of sites in the other two. The old mark count is fixed.

This gap applies to both literal versions. Exact restoration here is impossible. Each intrinsic odd link forces all its contacts to have score one in a repeated solution, by propagating the opposite scores along edges. The shared owners would conflict. The gap is consistent with Lemma 3.

## 3. A sharp deletion threshold

For $k\ge15$ take $G=K_{k,k,k+2}$ and remove nine points of the last part to give $R=K_{k,k,k-7}$. All edges are marked and a safe set uses at most two parts, so the ranks are $2k+2$ and $2k$.

For **any** four safe roots, if $|X|<k-11$ all three parts still occur in $T$. Each link on $T$ is complete bipartite on two nonempty parts and every edge is intrinsically marked. A vertex cover must contain a whole part, since two missed vertices in opposite parts would leave their edge uncovered. Four disjoint covers are impossible. By majority this rules out even unequal literal rows.

The minimum over four-sets for the final rule is exactly $k-11$. Take all four roots in the smallest part and put its remaining $k-11$ points in $X$. Then $T$ is triangle-free, no contact was bare in $R$, and empty rows work even for exact restoration. Thus cost nine and a real drop of two ranks alone cannot ensure the required deletion budget.

## 4. Feasibility without raw marked descent

Fix four independent roots. At **each** root take four private pentagons and join the root to every rim vertex. Give each rim edge its own private old witness adjacent only to its ends. Add four disjoint copies of the shared edge control in [§2 of the report](README.md#2-literal-coverage), each joined to the same first three roots. Add seven isolates to obtain $R$. To form $G$, add seven new vertices matched to the isolates by bare edges, and two more vertices forming a triangle with the first new vertex. No other edges occur. The root links are triangle-free and the construction is $K_4$-free. The seven pairs and two extras contribute exactly nine to the safe rank, attained by keeping all seven old isolates and both extras. Thus $S(G)=S(R)+2$ with nine vertices removed. There are $16\cdot20+4\cdot7+3=351$ marks in $G$.

At $X=\varnothing$ take the complete private rims and omit all shared edges. This is restorable. The all-link rule is impossible for this $P$ even with three deletions since one shared edge control remains untouched. For the final rule consider arbitrary restorable triples, $d\le3$ deletions and $3-d$ further trims. Count as spoiled a private gadget hit at a rim point or private witness by a deletion or trim. Let $b$ count spoiled gadgets and $c$ trimmed group sites, so $b+c\le3$. In an untouched pentagon each copy had score sum two on every rim edge, by the private witnesses. Oddness forces all five scores to be one. Its 15 old marks survive, as do five spokes per surviving copy of its group. Each removed copy costs at most 20 from this count. At least

$$
 30(16-b)-20c\ \ge\ 390\ >351
$$

marks remain. This obstructs raw descent for the prescribed roots, including arbitrary trims. It makes no claim against further edge erasure, changing roots or unrestricted comparison.

### A strict gain with shared contacts and forced marks

Modify §4 by keeping just **one** private pentagon at the first root and $a\ge2$ shared edge controls on the first three roots. Also insert three pairwise nonadjacent points joined only to roots two and three. Keep the seven isolated points of $R$ and the nine new points of $G$ as before. Again $S(G)=S(R)+2$.

Take the four prescribed roots. All three added common points must be deleted since both their contacts are bare. This spends $d=3$. Disjoint full neighbourhoods still fail because of the $2a$ shared endpoints. Even the independent rows of 93 §6 cannot handle the remaining pentagon, whose rim edges have second witnesses and admit no independent cover. In the final rule take the whole private rim, omit the shared endpoints and give the other groups empty rows. The shared edges lose every support. This gives **exactly the original order** at cap $S(R)+2$ and changes the marked count from $20+7a+3$ to $15+15=30$, strictly decreasing it. All fifteen new marked spokes are forced. This is a positive example of the extra scope of the criterion on an actual remainder.

## 5. Finite checks

[check.py](check.py) is independent of Lean. It uses only the standard library and the solver [owners.py](owners.py) being tested. It enumerates the 16 profiles of the [93 table][table], checks the shared pair and the majority increase from three marks to seven, constructs §1, and computes the spoke counts of §2. In §2 the uniform minimum is checked again by all high subsets in each group. Once the high subset is fixed, precisely the lows forced by missed highs suffice for a minimum. Discard unnecessary lows, which cannot impair coverage or increase conflicts or marks.

For the sweep, fix the ordered roots $0,1,2$ in every labelled six-vertex graph, retaining $K_4$-free graphs where these roots are safe. Use $X=\varnothing$ and $X=\{5\}$. Relabelling covers the other choices of labels. Identify identical row problems by the old set size, root contacts and bare contacts, root adjacencies, old edges and intrinsic old marks. These data determine all four tests.

A second procedure directly generates columns of unequal rows as independent subsets of the nine sites carrying rows. It requires bare contacts, rejects missing compatible pairs and checks incidence on every old edge as soon as both its columns are known. An edge is then active exactly when intrinsically marked or its columns intersect. Only failures common to all four modes are removed before full evaluation. Compute all marked spokes by column intersections. Check literal and bare-spoke conditions directly in both demand modes. Compare existence against the implication algorithm, validate every returned assignment and, in both restoration modes, check equality to the **intersection** of all feasible marked sets. No saturation, optimization or solver assumption enters the paper results.

~~~text
93 table: 16 profiles, 517 independent sets
shared edge, 3 to 7 marks, cap breach 9 > 6+2, sites [0, 2, 6, 7, 12]
literal spoke gap: 18 unequal, 30 repeated, 54 majority
six vertices: 13269 R, 26538 instances, 15939 distinct inputs, 2513164 row tables
~~~

[table]: https://github.com/Drefetr/open-math-agents/blob/fcb01ea387cb964319f4c494297b63a7122797f7/RamseyRelative/Parallel/93-twostep/Shared93.lean
