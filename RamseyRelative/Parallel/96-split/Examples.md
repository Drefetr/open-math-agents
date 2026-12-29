# What the constructions distinguish

The graphs here test the row rule. None is asserted to arise at a first failure.

## 1. A covered spoke that does not block

Take edges $xa,xb,xc,ab,bc,ad$, root $x$, rows $\{a,b\},\{b,c\}$. Both cover both link edges. The old cap is three, since $ad$ is bare and each four-set avoiding that pair contains a triangle. The output selects $b,c,d,x_0,w_0$. Its pair $bc$ is marked by $x_1$ and $x_0b$ by $a$. Thus the cap exceeds four. Here full rows instead work.

Conversely, take just a triangle $xuv$, root $x$, and both rows empty. The link cover fails, but $uv$ is bare in the output and every selection restores. A raw conflict can also occur without any comparison failure. Two roots with a common bare neighbour in a three-point path give contradictory units and disjointness. Its cap is two and a five-cycle already gives $M(2)\ge5$.

**A strict benefit from splitting.** Take an edge $uv$ and four independent points joined to both ends. Use three of the four points as roots. The fourth witnesses $uv$ on the old domain, so identical disjoint rows cannot all cover the edge. Giving $u$ to every copy zero and $v$ to every copy one satisfies the corrected rule without deletions. The graph is $K_4$-free and has safe cap five. For a shared bare contact, take the triangle $yuv$ with a leaf $x$ at $u$. On the independent pair $x,y$, keep $u$ twice at $x$ and $v$ twice at $y$. This gives restoration despite the shared bare incidence.

## 2. A bipartite shared graph with no successful subrows

Use two independent roots $x,y$. For each $i=x,y$ take the cycle
$$
 c,\ a,\ b_i,\ d_i,\ e,\ c
$$
and join $i$ to its five vertices. The letters $c,a,e$ denote the same points in both cycles. Add $z$ seeing $a,c,e$ and $r_i$ seeing $b_i,d_i$. Add the path $x,s_x,s_y,y$. Put
$$
 D=\{a,e,b_x,d_x,b_y,d_y,z,r_x,r_y\}.
$$
For each $v\in D$ add a new point $v'$ joined to $v$. Add $a'e'$ and join both $a',e'$ to all four $b_i',d_i'$. There are no other edges. This is a 23-point graph with 46 edges. Its root links are five-cycles plus isolated path contacts, the other unprimed triangles off the roots use $z$ or $r_i$, and the primed triangles share the edge $a'e'$. The matching between primed and unprimed labels is bare. Thus there is no $K_4$.

The cap is 11. A safe selection has at most nine points from the paired labels, at most two from the path, and perhaps $c$. To get twelve it needs $c$ and at least one root. Thus neither $a$ nor $e$ can be present. Taking $a',e'$ forces all four $b_i,d_i$ by the primed triangles and the nine slots. This contradicts a chosen root. The old sets below attain eleven.

Take $P=\{x,y\}$, $X=\varnothing$. Exactly $a,c,e$ are shared, marked at both roots, and they induce the path $a,c,e$ in the shared graph. The raw clauses are feasible by colouring this path. Yet **every** choice of subrows disjoint across site edges violates the claimed cap, even without imposing covers. Some copy $i_k$ must omit $c$. Let $j$ be the other root.

* If $u=a$ or $e$ is absent or has a marked spoke at $i_k$, take
  $$
    \{c,u,s_j\}\cup\{v':v\in D-\{u\}\}.
  $$
  The pair $cu$ has witness $z$, and the primed edges still have their witnesses among old points. The only possible contact of the copy is $u$.
* Otherwise both $a,e$ are bare contacts of $i_k$, so $b_i,d_i$ are both absent from this row. Take
  $$
    \{c,s_j,a',e',b_x,d_x,b_y,d_y,z',r_x',r_y'\}.
  $$
  Each $b_\ell d_\ell$ is supported by $r_\ell$, and $a'e'$ by the old primed neighbours. There is no contact at $i_k$.

Each displayed set is safe with the two sites $i_k,w_k$, giving 13 points. Adding further unselected copies cannot spoil these selections. Adding an isolated third root raises the original cap to 12 and permits its copy on shore $k$ as well, giving 14. The 24-point version satisfies comparison by twelve disjoint edges, and the 23-point version by five disjoint pentagons and a disjoint edge at cap 11. The failure concerns a fixed choice of roots and unchanged $T$.

## 3. Sharp common deletions

Keep just $x,y$ and $k\ge1$ disjoint blocks of the two cycles of §2 with their $z,r_x,r_y$ witnesses, sharing only the roots between blocks. Omit all path and primed vertices. The shared graph is a union of paths and every shared incidence is marked. In each intact block all cycle edges are supported on the old part. Thus (2) forces each copy to contain the entire corresponding odd cycle by the two-step propagation in [the report](README.md). This violates disjointness. Every universally restoring choice therefore needs at least $k$ deletions even allowing arbitrary subrows. Deleting the $k$ centres $c$ suffices. On each path $a,b_i,d_i,e$ give the alternating classes to the two copies with $a$ at bit zero for both roots. This proves sharpness for restoration, with no inference about mere rank.

## 4. The weight-four boundary

Use independent roots $x,y$ and four independent shared points $p_{ij}$ for $i,j\in\{0,1\}$. Build a tree from an $x$-private hub to these four points with internally disjoint paths of lengths $2+i$, and another tree from a separate $y$-hub with lengths $2+j$. Use disjoint interiors. Join each root and a separate exterior twin to all vertices of its tree. There are no other edges. This is $K_4$-free since the tree union is triangle-free and no two roots or twins are adjacent. Add an isolated third root to $P=\{x,y\}$ if desired, keeping both twins outside $P$.

All link edges retain their twin witnesses. Every row must contain a whole side of its tree for universal restoration. The sides chosen at $x_0,y_1$ share some $p_{ij}$, so disjointness fails. Deleting one shared point suffices by taking at both copies the sides that met only there. This attains $n_2=4,n_3=0$ with a genuine obstruction for the fixed template. It also shows why colouring only the shared points overlooks paths through private contacts.
