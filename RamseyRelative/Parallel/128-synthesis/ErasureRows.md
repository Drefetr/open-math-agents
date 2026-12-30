# Cuts chosen from actual mark erasures

**Result.** The special column can be eliminated exactly, leaving two branches with positive clauses only within rows. Nevertheless there are arbitrarily highly connected graphs where every mark has an erasure witness and **every** cut from **every** such witness fails the row test. Even the actual original witness menus fail away from the special column. All these cuts admit strict mark descent by changing bare contacts. The graphs are below Ramsey order. This separates the information supplied by erasure witnesses from global minimal markedness.

## 1. Two orientations of one witness

Take a minimum-marked first failure $G$ of order $M(C)+1$ at safe cap $C$. Safety excludes bare edges and triangles. Fix a marked $uv$ and any $(C+1)$-set $W$ safe in $G-uv$, which exists by [minimal markedness](CrossingErasures.md). Write $D=V(G)-W$ and $L=N(u)\cap N(v)\cap W$. All original triangles in $W$ contain $uv$, and $L$ is nonempty. Every other edge of $G[W]$ has a tip in $D$ since it survives supported in $G-uv$.

Use $T=W-v$ and exterior $D+v$. The opposite orientation uses the very same $D,W,L$ and exchanges $u,v$. The top $T$ is triangle-free, so after removing crossing edges its internal edges are bare. The only [eligible triangle pairs](SpokePeeling.md) are in rows. Use the unpeeled formula, with a variable for each original crossing contact. Adjacent opposite ends in one row or column forbid selecting both. For each triangle with internal edge supported in its own shore require at least one spoke. Unused contacts may be set false and original bare contacts added freely. A solution yields descent by retaining the chosen contacts as the entire cut. Failure of this sufficient test need not mean the cut fails.

Here is an exact elimination for both orientations. Use variables $x_{id}$ for $i\in T,d\in D$ adjacent in $G$. Keep all negative clashes on these cells. Within each row require
$$
 x_{id}\lor x_{ie}
$$
for adjacent columns $d,e$ whose edge has a tip in $D$ **or** has tip $v$. The latter option must be recomputed on reversing the orientation. For each $i\in T\cap N(v)$ put
$$
 B_i=N(i)\cap N(v)\cap D,\qquad
 A_i=\{d\in B_i:N(d)\cap N(v)\cap D\ne\varnothing\}.
$$
The eliminated cell $iv$ must be off if any $B_i$ cell is on, and on if any $A_i$ cell is off. Column clashes on $v$ are exactly the star from $u$ to $L$. Hence append just
$$
 \begin{aligned}
 x_{id}&\Longrightarrow x_{ie} &&(d\in B_i,\ e\in A_i),\\
 x_{ud}&\lor x_{te} &&(t\in L,\ d\in A_u,\ e\in A_t).
 \end{aligned}
$$
The second line is a **cross-row** positive clause after elimination. Equivalently solve two branches with only row-local positive clauses. In the first force all $A_u$ on. In the second force all $A_t$ on for every $t\in L$. This is exact since either the centre has no request or no leaf has a request. Restore precisely the requested cells $iv$, then original bare contacts. The implications ensure no restored contact meets a selected neighbour in its row. In particular, if the formula before either branch is satisfiable, resistance requires that every such assignment request the centre and at least one leaf. The leaf may vary.

## 2. An obstruction on all witness cuts at once

Take any integer $r\ge2$. The core $H$ has $r$ independent copies of each two-element subset of a seven-element set. Two vertices are adjacent exactly for disjoint types. Put $n=21r$. Four disjoint types are impossible. Each edge has $3r$ common tips. In a vertex link, the types are the pairs on the five remaining symbols, adjacent for disjointness. This contains a pentagon, for example $12,34,15,23,45$ in cyclic order.

For every core vertex $x$ and every type $P$ intersecting its type, let $Y$ consist of all copies of $P$ except $x$ if present. Add a fresh complete bipartite graph with parts $U,V$ each of size $n$. Join $x$ to all of $U$ and every member of $Y$ to all of $V$. Use no further edges. Call this a block based at $x$. Write $m$ for the number of blocks and $q=mn$. The only triangles are core triangles, since $Y$ is independent and excludes $x$. Thus exactly the core edges are marked. The full graph stays connected after fewer than $r$ vertex deletions. Every type still has a representative, the core types are connected via common disjoint types, and each block remains connected with at least one of its $1+|Y|\ge r$ attachments.

Each block contributes at most $n$ points to a safe set. Selecting both $x$ and a member of $Y$ costs the whole block. Any two nonadjacent core points incur this loss somewhere, limiting total size to at most $q-n+n=q$. A core clique permits $n$ points per block by choosing a side avoiding its attachments. Consequently
$$
             C=q+2,\qquad |G|=2q+n.
$$
Every top consists of a core edge and one full side of every block. The order is strictly below $M(C)+1$, since disjoint pentagons and possibly one edge give $M(C)\ge 2C+\lfloor C/2\rfloor$.

Erase any core edge. No other edge loses its last supporting tip. The same block argument still excludes originally nonadjacent pairs from an excess set. Therefore **all** erasure witnesses are original core triangles through that edge extended by one allowed full side per block. Every such triangle admits these extensions. In particular the two cuts from any witness have exactly two core points in the top. The special column has just the centre and one leaf among adjacent top vertices, since the extension avoids every bare edge.

Fix any resulting cut and call its top core points $a,b$ and special column $v$. In row $a$ the link contains an intact pentagon outside the entire witness. Indeed $b,v$ have distinct types and at least $r-1$ copies of every link type remain. Every rim edge has an exterior tip even in $D$, since deleting $W$ removes just three core vertices. Thus all five spoke pairs require opposite choices. The same holds separately for row $b$. In fact the five types give at least $r-1$ vertex-disjoint pentagons in each row by using different copies. Neither the special column nor inter-row clashes are needed. The row obstruction also holds for tops without a specified witness, since removing only the two top core points leaves at least as many copies.

These are also genuine forced menus if one seeks cap preservation using original contacts only. For each rim edge $de$, extend $ade$ to a $(C+1)$-set by choosing compatible full block sides. Its only original forbidden clique is $ade$. Its two shore restrictions are intrinsically safe since $de$ keeps an exterior tip and the first shore contains only one selected core point. The only original crossing contacts present are $ad,ae$. Thus even allowing different witnesses in different tests forces the whole odd cycle on one installed wiring. This argument uses actual excess sets and does not presume that all of them are active for a particular one-unit objective.

## 3. A repair on every one of these cuts

Keep the two induced shores. Remove all core crossing edges. For every block based at $b$ with attachment set $Y$, its whole $V$ lies in the top and $U$ lies outside, since $b$ was selected. Move one contact $bz$ with $z\in U$ to $az$. Make the reciprocal move in every block based at $a$. Keep all other bare contacts. The number of moved contacts is constant for this choice of types, while each changed contact affects an unbounded set of possible returns.

All moved edges cross. No triangle is created since $a,b$ have no neighbours in the corresponding $V$ and the moved point loses its old base. The edge $ab$ becomes bare. All original exterior core edges remain supported. This is strict same-order mark descent provided the cap holds.

Any safe output set containing two originally nonadjacent core vertices still loses at least $n-1$ points in a block for that pair. Indeed the base excludes all but at most one point of $U$, and the other vertex excludes $V$. This gives at most $q+1$ overall. Otherwise its core points form an original clique. Three points wholly outside the top remain a triangle, and $a,b$ cannot both occur. For a triple $a,d,e$ with $d,e$ outside, at least one of $d,e$ is originally nonadjacent to $b$ by four-clique exclusion. In the corresponding block based at $b$ this point excludes $V$ and $a$ excludes the moved point of $U$. Losing one point suffices. The argument for $b,d,e$ is identical. Thus the cap is at most $q+2$.

## 4. Scope

This family has a connected marked component, arbitrarily large vertex connectivity and actual sharp erasures everywhere. It cannot be a minimum-marked first failure, both by order and by the explicit repairs. Its obstruction is internal to the rows, surviving the removal of the whole witness from the column domain. The missing information in the row tests is the loss from new bare contacts outside the core triangle. A moved contact can force an entire choice of block side to fall short even though the selected core triangle itself is never hit by an original spoke. An argument relying on the special star alone cannot force the row assignment. To obtain a universal cut it remains necessary to exploit further first-failure information or allow changes to bare contacts beyond the original menus. [Checks](erasure_rows.py) test the elimination and the construction in compressed form. These are paper proofs.
