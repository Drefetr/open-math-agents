# Returning disjoint expensive edges together

Use the [first-failure assumptions](README.md) and the full-host costs and arrows of [Returns §2](Returns.md). A matching is vertex-disjoint. For $e=uv$ write $T_e=N(u)\cap N(v)$, $m_e=|T_e|$. In the main application $A$ is a nonempty union of whole triangle components, $D_A=0$ and $B$ consists of those $uv\in A$ with $k_u+k_v>g=\Delta_2(C)$. We need no secondary optimization. **Expensive** refers only to this last test. The actual pair loss below is a different quantity.

For every safe set of $j$ roots, deleting $L$ vertices including the roots and returning them to every intrinsically safe set in the induced remainder gives $n\le L+M(C-j)$. Thus a failure requires $L\ge1+\Delta_j(C)$. We use
$$
\Delta_2\ge8,\quad\Delta_3\ge13,\quad\Delta_4\ge18,\quad
\Delta_5\ge23,\quad\Delta_6\ge29 .
$$
These hold at $C\ge12$ by [94 §§3–4](../94-synthesis/Bridge.md), using the two-block merge with $M(4)\ge13$, $M(5)\ge17$, $M(6)\ge22$ for the last three. In particular the test at four roots uses no extra unit at two.

## 1. A choice of matching with a common neighbour

**Lemma.** With $D_A=0$, some vertex $x$ has **three disjoint expensive edges in $L_x=G[N_A(x)]$**. Their six endpoints are safe together. One may start a maximal expensive matching with these edges. We make no claim that an arbitrary maximum matching contains such a triple.

By closure every edge of $L_x$ belongs to $A$. The link is triangle-free of minimum degree at least three whenever nonempty. It is nonbipartite by minimum marks, since a bipartition would give a nonzero partial signing on the spokes. Hence its order is at least eight by the shortest odd cycle argument in [Matching](Matching.md). Every subset of its vertices is safe since $x$ witnesses all edges.

First suppose some supported vertex has $k<g/2$. Minimize $k_x$ on the support. The spanning subgraph $H$ of $L_x$ consisting of expensive edges has minimum degree at least two. Indeed, if some link edge $yz$ at $y$ is cheap then $xy,xz$ are cheap as well. The all-cheap triangle cannot be cyclic since $x$ is below the middle cost. Thus there are no arrows and $z$ lies in both rows of $xy$. By [Returns (3)](Returns.md) there are at least two tips missed by both rows. Each charges an expensive link edge from $y$, since $k_y\ge k_x$. If no such cheap edge exists at $y$, all its link edges are expensive.

Take a cycle in $H$. At length at least six it gives the required matching. On a pentagon an incident exterior edge leaves a four-vertex path to match, and if there is no such edge there is a disjoint exterior edge. For a square we are done unless the exterior is independent in $H$. Each outside point must then see exactly one opposite pair on the square. With both types present match two exterior points to consecutive square vertices and keep the opposite edge. With only one type, $H$ contains a spanning complete bipartite graph with one shore of size two, forcing the whole triangle-free $L_x$ to be bipartite.

Now suppose every supported vertex has $k\ge g/2$. Call equality middle and strict inequality strict. Every $A$-edge incident to a strict point is expensive. If any link contains three strict points, match them to distinct neighbours outside those three in the link. For Hall's condition each has at least one choice, and at most one has fewer than two. If the three are independent each has at least three choices. Otherwise an adjacent pair has disjoint exterior neighbourhoods totalling at least three by triangle-freeness and minimum degree three.

Suppose then that no link has three strict points. There must be a middle vertex since every nonempty link has order at least eight. For any middle $x$ the set $N_A(x)\setminus I_x$ spans an edge $ab$ by nonbipartiteness. If $a$ is middle, $xa$ is cheap with no arrow, since an incoming arrow would force $x\to b$. It has a middle tip since there are at most two strict neighbours at $x$. The all-cheap triangle has no arrows, so there is a tip in both rows. This forces at least two tips missed by both rows, both strict by the tie case of the defect charge, both in $I_x$. That excludes a strict $b$. But a middle $b$ would likewise require two further strict tips, disjoint by $K_4$-freeness. Thus $a,b$ are strict. Every middle vertex therefore has exactly two strict neighbours in $A$, neither in its independent set.

Take a tip $y\ne b$ on $xa$. It is middle. The cheap edge $xy$ has the strict tip $a$. An arrow on $xy$ forces its head to point to $a$, impossible. With no arrows, (3) requires a strict tip in both independent sets, again impossible. This proves the lemma.

## 2. Simultaneous loss and the price of a crossing edge

For each marked edge $e=uv$, let $C_{u|v}$ consist of all bare neighbours of $u$ and a minimum vertex cover of the graph on the marked neighbours of $u$ outside $N[v]$. Put $c_{u|v}=|C_{u|v}|$. Use the ambient pair row of [78, Returns (4)](https://github.com/Drefetr/open-math-agents/blob/c916d9f8913a85ffe64ab36710e451eb3e782f6a/RamseyRelative/Parallel/78-return/Returns.md)
$$
 X_e=e\cup T_e\cup C_{u|v}\cup C_{v|u},\qquad
 \lambda_e=|X_e|=2+m_e+c_{u|v}+c_{v|u}.
$$
Here $e$ also denotes its two vertices. These four sets are disjoint. This is the minimum loss for inserting the pair into **every ambient-safe** set off the deletion. The tips and bare contacts are compulsory by singletons. Each exterior link edge is itself marked by the root, so its endpoints force a cover. Conversely the retained contacts are marked and independent at each root and no tip survives. In particular $\lambda_e\ge1+g\ge9$. Also $c_{u|v}\ge1$ under minimum marks. Otherwise the marked link at $u$ is bipartite with one independent shore $T_e$ and the other consisting of $v$ and the exterior marked neighbours.

**Simultaneous return lemma.** Take any matching $e_1,\ldots,e_t$ whose endpoint set $S$ is safe, $t\ge2$. Use any of the rows above. Write $X=\bigcup_i X_{e_i}$ and $h=|\bigcap_{u\in S}N(u)|$. A cross edge joins two different pairs in $S$. Call it active if $T_{uv}\setminus X\ne\varnothing$ and write $J$ for the active edges. The actual deletion
$$
 Y=X\cup\bigcup_{uv\in J}T_{uv}
$$
returns all $2t$ vertices simultaneously and satisfies
$$
 \boxed{\quad 1+\Delta_{2t}\le |Y|
 \le \sum_i\lambda_{e_i}-(t-1)h
           +\sum_{uv\in J}(m_{uv}-h-2).\quad} \tag{1}
$$
The upper bound and the return are graph statements independent of minimality or Ramsey theory. In particular a value at most $\Delta_{2t}$ on the right proves comparison.

Every ambient-safe selection outside $Y$ can take each pair individually. Any remaining conflict needs roots from two different pairs and an exterior tip, excluded by construction. The same conclusion holds for all intrinsically safe selections in $G-Y$.

For the price, let $uv$ be active, with $u\in e_i,v\in e_j$. Take $z\in T_{uv}\setminus X$. Then **$v\in X_{e_i}$ and $u\in X_{e_j}$**. Otherwise a pair such as $\{v,z\}$ is ambient-safe by its witness $u$ and obstructs the individual return. These two repeated memberships are distinct for all active edges. In fact $v$ cannot see both ends of $e_i$ by safety of $S$, and a different pair uses a different row. Count the repetitions beyond each root's own row. The $h$ common neighbours are disjoint from $S$ and each occurs in all $t$ rows. Thus
$$
 \sum_i\lambda_{e_i}-|X|\ge (t-1)h+2|J|.
$$
Each active edge needs at most $m_{uv}-h$ further labels. This proves (1). For the exact price subtract the unused repetitions on the last display, then $|T_{uv}\cap X|-h$ for each active edge, then the repetitions among the unpaid tip sets. Each subtraction is nonnegative. All deletions are on the same host.

For an **intrinsic** pair row one may instead use the triple-hit criterion of 78, Returns §1. With such rows (1) still holds with the actual row sizes and a correction **added** for every missing membership $v\notin X_{e_i}$ in the preceding charge, counted once per oriented active cross edge. Indeed intrinsic safety off $Y$ lifts to each individual remainder by restriction in reverse, and every compulsory tip is still in the corresponding row. For a missing membership every $z\in T_{uv}\setminus X$ must satisfy $T_{vz}\subseteq X_{e_i}$, else $\{v,z\}$ would still be intrinsically safe there. Thus even the correction has an explicit support test. No residual multiplicity or optimality is presumed.

## 3. Applying the saving at zero doubles

Take any two or all three of the edges from §1. For each subfamily compute $J$ anew. With $h\ge1$ in (1), a crossing edge with three tips costs nothing extra even if active. Only **actual surplus on active edges** can spoil the following tests.
$$
\begin{array}{c|c}
 t & \text{sufficient for comparison}\\ \hline
 2 & \lambda_1+\lambda_2+\sum_{uv\in J}(m_{uv}-3)\le19\\
 3 & \lambda_1+\lambda_2+\lambda_3+\sum_{uv\in J}(m_{uv}-3)\le31 .
\end{array} \tag{2}
$$
For example, two losses of nine require at least two surplus units on the at most two active crossing edges, hence one with at least five tips or two with at least four each. A nine and a ten require one such unit. Three tens require at least two units, even though no two of the three have total price below twenty. Two or more common neighbours improve both the global saving and the allowance per active edge in (1).

More generally for the six endpoints $S$ and the three matched pairs $M$, at a failure
$$
 \sum_{uv\in M}(c_{u|v}+c_{v|u})+
 \sum_{uv\in G[S]}(m_{uv}-3)\ge17.
$$
Indeed $\lambda_e=5+c_{u|v}+c_{v|u}+(m_e-3)$ and the surplus terms of inactive edges are nonnegative. Every edge of $G[S]$ is in $A$ by closure through the common neighbour. These charges use only the indicated six endpoints and their host contacts, with no incidence estimate on a peeled graph.

## 4. Ordered returns on any matching

There is also a restriction on the **maximum** expensive matching of [Matching](Matching.md), even when the endpoint set is unsafe.

**Packing lemma.** In any matching of marked edges at most **five** have $\lambda=9$. In any matching contained in a single neighbourhood at most **three** have $\lambda=9$ if every matched edge has a second tip. These bounds need no minimum marks. They hold for arbitrary nine-label deletions including the pair that return it to every ambient-safe subset off that deletion.

An ordered list of blocks is admissible if each block misses the rows of all earlier blocks. A block is a pair with its row or one endpoint $w$ with the row restricted to $N[w]$. This restriction works since only the retained neighbours of $w$ can affect its insertion. Insert the blocks in reverse. At each stage the current ambient-safe set misses the inserting row, so the whole list returns off the **union** of its rows. In particular each row of size nine must meet every other pair of size nine, or four vertices return at cost at most eighteen.

Take six such pairs, with endpoint set $R$ of size twelve. Write $X_i=X_{e_i}$ and put $b_i=|X_i\setminus R|$. Each row hits the five other pairs, so $b_i\le2$. Call the $3+b_i$ endpoints of $R\setminus X_i$ survivors at $i$. They come from distinct pairs. Two nonadjacent survivors could follow pair $i$ in an admissible list, since a singleton row is inside its closed neighbourhood. This would return four vertices at cost at most $12+3\cdot2=18$. Thus the survivors form a clique, of size at most three. Every $b_i$ is zero. But now pair $i$ followed by any one survivor returns three vertices at cost at most twelve, also impossible.

For four pairs in a common neighbourhood use $|R|=8$. Each $b_i\le4$, and each row includes the common neighbour by the singleton test. Two nonadjacent survivors would give loss at most $8+3\cdot4-2=18$. Their clique is now inside a triangle-free link, so $b_i-1\le2$. Consequently two rows have union of size at most $8+2\cdot3-1=13$. No survivor at all is possible, so each row contains all eight endpoints and only the common neighbour outside. This is impossible since the second tip must lie outside the safe $R$.

**At loss ten.** Among pairs with losses at most ten, a subfamily in which each row hits every other pair has size at most seven. Otherwise restrict to eight, so $|R|=16$, $b_i\le1$ and each row leaves at least six survivors. Some two survivors are nonadjacent. Returning them after the pair costs at most $16+b_i+1+1$, so $b_i=1$ for every row. Thus each row hits every other pair in exactly one endpoint. At a fixed pair at least four other rows agree on the hit. Take one of these four rows, indexed $k$. Among the other three, two rows $i,j$ agree on their hit at $k$. Return in the ordered list pair $i$, the survivor from $j$ at $i$, and the common survivor from $k$ at $i,j$. This is admissible. But all three rows miss the same endpoint of the fixed pair, so the price is at most $15+3=18$, impossible.

Four ordered pairs of losses at most ten are impossible, since $\Delta_8\ge40$ by the two-block merge with $M(8)\ge35$ and $C-8\ge4$. Three ordered pairs must have three disjoint rows of size ten by $\Delta_6\ge29$. For a longest ordered list among a matching of losses at most ten, the rows cover at least one endpoint of each unlisted pair. At length at most two this allows at most $2+2\cdot8=18$ pairs. At length three there are at most 27 incidences between the three rows and the pairs they meet, counting each row's own pair once. For each row the pairs met only by it must all hit one another. Otherwise keep the other two rows first and append two of these private pairs in an admissible order. Thus at most 21 pairs are met just once and the matching has size at most $(27+21)/2=24$.

If a nine occurs, put it first. All pairs it misses must hit one another since any ordered triple including this nine costs at most 29. This gives at most $1+7+7=15$ pairs in all.

Thus at $D_A=0$, writing $v=\lceil6s/(2C+11)\rceil$, a maximum expensive matching has at least $v-5$ edges of loss at least ten and at least $v-24$ of loss at least eleven. In the presence of a nine in that matching the latter bound improves to $v-15$. These are lower bounds on the ambient pair prices. They leave open a cheaper joint intrinsic return.

## 5. Sharpness of the local price

Here is an obstruction to dropping the surplus term in (2) using just thickness, connected nonbipartite links and the two prices. The graph is entirely marked with a single spanning triangle component. All four roots have $k=5$. Two matched pairs of price nine in one link can have **minimum loss nineteen even for an intrinsic simultaneous return**. This concerns insertion into every intrinsically safe subset of the actual remainder. No global minimality or Ramsey order is asserted.

Start with the path $a,b,c,d$ and a common neighbour $x$. Give $ab$ the three tips $\{x\}\cup P$ and $cd$ the three tips $\{x\}\cup Q$, with $P,Q$ disjoint new pairs. Call the respective triples the side tips of their two roots. At each root $r$ add two private vertices seeing $r$ and all its side tips.

At each root put two further neighbours, as follows.

* Use $c$ at $b$ and $b$ at $c$ for one of these places, adding four new common tips $Z$ to $bc$. Join $Z$ completely to $P\cup Q$.
* In each of the remaining six places at a root $r$ add a new vertex $y$ seeing $r,x$ and a fresh pair $Z_y$. Join $Z_y$ also to $r$ and to the two side tips different from $x$.

Take no other edges at this stage. At each root the link starts with $K_{3,3}$ between its mate and two private vertices on one shore and its side tips on the other. Its two further neighbours each see $x$ and their own set of new tips, which in turn see the two side tips other than $x$. The link is connected, triangle-free, has minimum degree three and contains a pentagon through the mate, $x$, a further neighbour, one new tip and one side tip. Its cover number is five, witnessed by the side tips and the two further neighbours, and by a matching of size five using the initial $K_{3,3}$ and one edge from each further neighbour to a new tip. The subgraph away from roots is triangle-free directly from the construction. Thus there is no $K_4$. Every edge belongs to a triangle at a root and all triangles are connected by shared edges since the root links are connected and the roots form a path.

On each edge with neither end a root glue a fresh copy of the following graph along that edge, using just the original list of such edges. Take two pentagons $u_i,v_i$ indexed modulo five. Add $u_iv_i,u_iv_{i-1}$ for each $i$ and a separate pole complete to each pentagon. Replace each vertex by two nonadjacent copies and each edge by all four possible edges between copies. Before doubling, every link is a pentagon by inspection, so after doubling every link is connected, nonbipartite and triangle-free, and every edge has four tips. The graph is connected, hence its triangles are connected via shared edges by link connectivity. Gluing preserves $K_4$-freeness and does not change any root neighbourhood. Each old nonroot link was connected since its root neighbours form a connected set (a singleton, an edge or the path) and all other neighbours there see one of them. Each such vertex lies on a glued edge and the new link attaches at its neighbour on that edge. All links now have the claimed properties and all multiplicities are at least three.

Both matched edges $ab,cd$ exceed the threshold eight. Each pair forces its two roots and three tips. Deleting also its four further neighbours suffices since each root keeps only independent contacts. Each of these four extra costs is necessary even intrinsically. For a new $y$, take $z\in Z_y$ and a new witness $w$ in the graph glued on $yz$. The triple $\{y,z,w\}$ must be hit since otherwise $y,z$ form a surviving safe pair blocking the return. For the place taken by $c$ at $b$ use $\{c,z,q\}$ with $z\in Z,q\in Q$, and symmetrically at $c$. In each pair test the four triples are disjoint and miss the compulsory labels. So both prices are nine.

Together the four roots and nine distinct tips are compulsory and the six triples using fresh glued witnesses are still disjoint and untouched. These nineteen deletions suffice by (1) with the single active crossing $bc$ of multiplicity five. Thus even the full intrinsic test can realize the two-unit surcharge. At a larger actual gap the same loss might already suffice for comparison.

The construction works with $|Z|=2,3,4$, giving simultaneous losses $17,18,19$ respectively. [pairs_check.py](pairs_check.py) checks the links, mandatory sets, surviving witnesses and simultaneous returns by a separate graph implementation.

## 6. Re-pairing the six roots

**Theorem.** In §1, if the three chosen edges all have $\lambda=9$, then a crossing edge **active in one of the three two-pair tests** has $\lambda\ge11$. This holds for every choice of the original minimum covers. The new edge is measured by ambient pair loss, with no assertion about its separate $k$-test.

Fix $e_1,e_2,e_3$ in the link with hub $h$ (here a vertex). Write $D_f=T_f\setminus\{h\}$ for any root edge $f$, so $D_f$ lies outside $N[h]$ by $K_4$-freeness. Abbreviate $D_{e_i},X_{e_i}$ to $D_i,X_i$. Suppose for contradiction every crossing active in an original two-pair test has loss at most ten. It then has multiplicity at most six because both exclusive costs are positive. For any two disjoint root edges $f,g$, their test needs
$$
 \left|\bigcup_{a\ \text{crossing}}(T_a\setminus(X_f\cup X_g))\right|
 \ \ge\ 19-\lambda_f-\lambda_g+|X_f\cap X_g|. \tag{3}
$$
This is just the actual union in §2. In particular a nine paired with a price at most ten needs an active crossing, since both rows contain $h$. For new pair tests use fixed minimum covers on the new edges and keep the original rows unchanged.

**Exactly one active crossing between two original pairs is impossible.** Suppose $f=xy$ is the only one between $e_i=xp$ and $e_j=yq$. It needs at least four unpaid tips by (3), since both rows contain $h,x,y$. Hence $m_f=5$ or $6$.

At six each exclusive cover for $f$ has size one. At most two tips of $f$ are already paid by $X_i\cup X_j$, so some $t\in T_{e_i}$ is outside $T_f$. The cover at $x$ must hit the link edge $pt$, since $p$ misses $y$ and $t$ misses $y$. Neither label belongs to the remaining pair $e_k$. Likewise the other cover must spend its unit outside $e_k$. Thus $X_f$ misses $e_k$, contrary to the active crossing required for $f,e_k$.

At five, equality forces $X_i\cap X_j=\{h,x,y\}$. Both rows meet $e_k$ by the original pair tests and these hits must be disjoint singletons. Consequently each of the two other tests also has a single active crossing, and the same argument applies to both. In particular $X_j,X_k$ hit different ends of $e_i$, and $X_i,X_k$ hit different ends of $e_j$. So $X_k$ misses both $x,y$, again impossible for $f,e_k$.

**Two active crossings in each test.** The six roots $S$ now induce $K_{3,3}$, since the graph is triangle-free with nine edges (or take the three independent neighbours of a vertex, each of degree three). Each $X_i$ contains $S$ by the repeated memberships in §2. Its other three labels are exactly $h$ and the two points of $D_i$. Every crossing between different original pairs is under the assumed bound ten.

Fix $i,j$ with remaining index $k$ and put $s=|D_i\cap D_j|$. For a crossing $f=xy$ with $e_i=xp,e_j=yq$, put
$$
 b_f=|D_f\setminus(D_i\cup D_j)|,\qquad
 r_f=|\{p,q\}\cap X_f|,\qquad
 t_f=\#\{\text{active crossings between } f,e_k\}.
$$
Then $1\le t_f\le2$. For the other crossing $f'$ of the same original two pairs, (3) gives
$$
 b_f+b_{f'}\ge 6+s
$$
since $|X_i\cap X_j|=7+s$. For $f,e_k$ the intersection includes $h,x,y$, the $r_f$ original partners and at least $t_f$ endpoints of $e_k$. Thus that test needs at least $3+r_f+t_f$ unpaid tips. Each active crossing there has at most five nonhub tips. In particular $(r_f,t_f)=(2,1)$ is impossible.

If $p\notin X_f$, then all of $D_i$ lies in $X_f$. Indeed each $t\in D_i$ outside $T_f$ forces a hit of $pt$ as before. The analogous conclusion holds at $q$. Count in $X_f$ its own ends, $h$, the $t_f$ compulsory endpoints, $r_f$ partners, these forced tip sets and the $b_f$ tips outside the two sets. Since $|X_f|\le10$,
$$
 b_f\le
 \begin{cases}
 3-t_f+s,&r_f=0,\\
 4-t_f,&r_f=1,\\
 5-t_f,&r_f=2.
 \end{cases}
$$
For $s=2$ we also have $D_i=D_j\subseteq D_f$, giving $b_f\le3$ directly. Thus always $b_f\le3$. Applying the same bound to $f'$ forces $s=0$ and $b_f=b_{f'}=3$. For every crossing the only remaining possibilities are $(1,1)$ and $(2,2)$.

Suppose some crossing has $(1,1)$, naming its unique active crossing with $e_k$ as $g=xz$ where $z\in e_k$ (swap $i,j$ if necessary). It must supply five unpaid tips. So $m_g=6$, $D_g$ misses $X_f\cup X_k$ and both covers for $g$ cost one. At $z$ the partner in $e_k$ must be in the cover, since both tips in $D_k$ lie outside $T_g$. The mandatory active crossing of $g,e_j$ must therefore run through $x$, hence is $f$ by the bipartition. Again at least five unpaid tips are needed by (3), since $X_g\cap X_j$ contains $h$, both ends of $g$, the partner of $z$ and $y$. So $m_f=6$. Now the unit covers at $x$ for $f$ and $g$ consist of $z$ and $y$ respectively. Neither meets $pt$ for any $t\in D_i$. Thus $D_i\subseteq D_f\cap D_g$, contradicting disjointness from $X_f$.

Finally if all crossings have $(2,2)$, each spends at least four exclusive labels on its two original partners and the two ends of the remaining pair. Its multiplicity is at most four. But each re-paired test needs at least seven unpaid tips and the two crossing edges together have at most six nonhub tips. This contradiction proves the theorem.

**Reading the high price in the original costs.** If all three losses are nine, $g=8$ since $1+g\le9$. The crossing of price at least eleven is expensive unless both its ends have $k=4$, and in that exception it has **at least six tips**. In particular the price is expensive if the cost-four points among these six roots are independent.

Here are details allowing doubles outside $A$. At $k_x=4$ the $A$-link needs at least four cover vertices. Its independent complement is nonempty for a minimum cover, and each such independent vertex sees three independent cover points while the cover spans an edge by nonbipartiteness. Thus there is no bare cost and no other nonempty marked link part. In the full link the four cover vertices have the [78, Packing §3](https://github.com/Drefetr/open-math-agents/blob/c916d9f8913a85ffe64ab36710e451eb3e782f6a/RamseyRelative/Parallel/78-return/Packing.md) shape. Indeed, taking a cover edge $ab$ and calling the other two points $r,s$, each independent vertex sees $r,s$ and exactly one of $a,b$. Both types occur since otherwise one of $a,b$ must see all other cover points by minimum degree, giving a bipartition. Thus $ab$ is the only cover edge.

On a cheap crossing $xy$ both costs are four. If $y$ is in the independent set at $x$, then $m_{xy}=3$ and $c_{x|y}\le1$ by removing its three neighbours from the cover. For $y=r$ or $s$, the whole independent set disappears and the remaining edge needs just one cover point. For $y=a$ or $b$, two cover points suffice. The same bounds apply at $y$, so price eleven excludes the independent case. Both ends cannot use the $a,b$ case. Otherwise deleting the opposite endpoint in either link leaves the cover and independent set as a bipartition, with just one common tip on the cover side at each end. Among the tips, at most three of the four pairs of shore labels occur. Sign the spokes other than $xy$ by these bipartitions, flipping independently so the missing pair is $(+,+)$. Give $xy$ sign $+$ and leave all other edges blank. This splits every touched triangle, contradicting minimum marks. Thus $c_{x|y}+c_{y|x}\le3$ and $11\le\lambda_{xy}\le5+m_{xy}$, as claimed.
