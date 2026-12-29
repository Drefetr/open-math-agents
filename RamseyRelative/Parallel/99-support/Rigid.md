# A separate test with critical marked edges

This supplements [§4](README.md). Here the marked edges form a connected core, with bare attachments outside it. We can impose rigidity under partial signings and criticality of every marked erasure at the same time. The example does not imply global minimum marks, bare criticality or first-failure order.

**Statement.** Given any finite $K_4$-free graph with no signing splitting all triangles, there is a constant $\lambda$ such that for every $m\ge2$ there is a connected host with a marked edge $xy$ having $m$ tips and

$$
 a_{79}=m+\lambda,\qquad a_{99}=1+\lambda .
$$

These are the additional costs after deleting $x,y$ and their bare contacts. All marked edges are thick, erasing any one of them raises the safe cap, and no nonempty partial signing splits every triangle it touches. The input graph is available conditional on a comparison failure. Indeed a good signing would make the bare edges and one sign of marked edges a triangle-free graph with every independent set safe.

## The copies

Pass to an edge-minimal unsignable graph $F$ and remove isolates. It is connected since components can be signed independently. Every edge has two or more triangle witnesses, as a signing off an edge with at most one witness extends. Any nonempty partial signing splitting every touched triangle would extend by signing the remaining proper edge subset, a contradiction. These properties persist on replacing vertices by independent twin classes, with complete joins on base edges. For rigidity restrict to representatives including any one signed edge.

Fix $x$ in $F$. Its link has a nonempty edge set, of vertex cover number $c$. Blow up each nonneighbour other than $x$ to more than $|N_F(x)|$ twins, leaving $x$ and its neighbours single. Inside the copy with $x$ removed, hitting all support triples for the link of $x$ costs exactly $c$. A cover suffices. Conversely each link edge has another witness, necessarily outside $N_F[x]$ by $K_4$-freeness, so leaving both ends would cost more than a cover. Fix one minimum cover and call a vertex of it $a$. Prepare a disjoint identical copy at $y$ with chosen cover point $b$. Put $\lambda=2c$.

## The marked core and the demands

On $x,y,a,b,u$ and $z_i,t_i$ for $1\le i\le m$, put precisely the edges of the following triangles.

$$
 xyz_i,\qquad xaz_i,\qquad ybz_i,\qquad az_it_i,\qquad uz_it_i .
$$

These are all its triangles. The $z_i$ are independent and deleting them leaves a triangle-free graph. Glue the prepared copies along $xa,yb$ and ordinary fresh copies of $F$ along each of $az_i,bz_i,uz_i,ut_i,at_i$. Every gluing identifies just the displayed edge and uses disjoint interiors, so there are no mixed triangles. The core is connected and $K_4$-free. The edges outside copies are $xy,xz_i,yz_i,z_it_i$, each thick. A partial signing must vanish on each copy, then on $xz_i,yz_i,z_it_i$ by the respective triangles with two blank edges, then on $xy$.

Use the following demands in the selector of [79, Examples §3][ex].

* Every triangle in a copy.
* For each $i$, the triangle $uz_it_i$ and the set $\{x,y,z_i,t_i\}$.

For completeness let $q$ be core order and $s$ the number of demands. Give each core vertex a private adjacent marker. Make one leaf per demand adjacent to exactly its markers among the core and marker vertices. Arrange the leaves in a full binary tree. At each internal node add a pair joined by an edge, with its two points joined respectively to all leaves of the two child subtrees. All added edges are bare by inspection.

A bare-free set has at most $q$ core or marker points. With no leaf it adds at most $s-1$ more. With $h>0$ leaves, exactly $h-1$ internal nodes have chosen leaves on both sides, by suppressing unary nodes of the pruned tree. Neither point of those pairs is available, so at most $s$ more points can be taken. At $q+s$ every core-marker pair is occupied and some whole demand is forced, hence a triangle. All markers and one point per internal pair attain $C=q+s-1$. For any demand take precisely its core vertices, all other markers, its leaf and one compatible point per internal pair. This gives a bare-free $(C+1)$-set whose only induced edges are those on the demand.

For any copy edge use a copy triangle containing it. For $z_it_i$ use $uz_it_i$. For $xy,xz_i,yz_i$ use $\{x,y,z_i,t_i\}$. In each case all triangles in the candidate are destroyed by erasing the chosen edge, and the other selected edges remain marked by thickness. This verifies erasure criticality with fresh markings.

## Exact costs

The bare contacts of $x,y$ are their two markers. No record at $xy$ can use a triangle demand, since none contains both centres. Thus every record forces some $z_i,t_i$. The candidate for each four-point demand gives a genuine singleton projection, and its exterior has just the edge $z_it_i$. This edge has exactly the supports $a,u$.

The two prepared copies contribute disjoint systems of triples on their interiors and nonroot endpoints, disjoint from all tips. They require at least $\lambda$ points even after deleting all tips. Outside these two systems the only centre-link edges in the exterior are $az_i,bz_i$. Choosing the two fixed covers already hits all triples, via $a,b$ in particular. Thus the old cost is exactly $m+\lambda$, even with optimal reduced-domain triple covers.

For the joint test, also delete $u$. All forced $z_it_i$ lose their last support. Conversely any solution of cost at most $\lambda$ would have to spend all its points within the two prepared copies. The exterior of each four-point candidate avoids both copies and retains support $u$, so has an unhit expansion. This proves the claimed joint cost. The extra deletion hits no tip and no selected point in any of these candidates.

[ex]: https://github.com/Drefetr/open-math-agents/blob/eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10/RamseyRelative/Parallel/79-tips/Examples.md
