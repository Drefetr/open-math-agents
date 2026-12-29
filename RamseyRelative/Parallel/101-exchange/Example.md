# A spanning example requiring contacts outside the intersection

For every $h\ge10$ we give a marked erasure with exactly four witnesses. Every compulsory list is empty. Even an arbitrary matching of far pairs misses at least two witnesses. Two outside stars give a strict descent. This is a local separation of methods at order $24h+12$, cap $C=12h+2$. It has an ordinary comparison since $M(C)\ge4C-4$ follows from the stated gains starting at $M(3)=8$.

## Construction

Use $x,y$ and ten tips $z,w,g_1,\ldots,g_8$ with the edge $xy$ and every tip adjacent to both ends. The tips are independent. Take two copies of the following twelve labels, each label replaced by an independent class of $h$ vertices. Use complete bipartite adjacency for each prescribed label edge and all clones for each contact to a label. Within each copy use the cycle in the indicated order and six additional edges

~~~text
a A f F d D b B e E c C a
ab cd ef AB CD EF
~~~

Write $L=abcdef$, $U=ABCDEF$ for the sides of this cycle, and $Q_0=cdAB$, $Q_1=efCD$, $Q_2=abEF$. Lowercase and uppercase are different labels. Each $Q_i$ is independent on the cycle, contains a paired edge on each side, and together they partition the labels.

In copy 1 add contacts from $w$ to $a,b$, from $z$ to $E,F$, from $x$ to $a,E$ and from $y$ to $b,F$. For the eight $g$ tips use one each of the following ordered pairs of neighbourhoods in copies 1 and 2

$$
 \{L,U\}\times\{Q_0,Q_1,Q_2\},\qquad
 \{Q_0\}\times\{L,U\}.
$$

There are no other edges. Each cycle edge is bare because no tip or centre sees consecutive labels and neither cycle has a triangle after adding the paired edges (the pairs are within sides and their ends have no common cycle neighbour). Each paired edge has a $g$ support. All $g$ contacts into the cycles are marked by pairs. All other contacts are marked by the book or by the triangles among $x,y,w,a,b$ or $x,y,z,E,F$. The marked graph is connected and spanning.

No clique of size four can avoid the tips, since $x,y$ have disjoint contacts into the copies and the contacts of each there form an independent set. A clique contains at most one tip. Each tip neighbourhood is triangle-free. Among its contacted labels there are only disjoint pairs at label level. On a tip meeting $a,b$ or $E,F$ in copy 1, just one end of the relevant pair sees $x$ and just the other sees $y$, and nothing else there sees either. Cloning independent vertices preserves the clique bound.

## Complete intrinsic family

In $G$ and $H=G-xy$ the bare cycle edges permit at most six occupied labels per copy. At six one takes exactly $L$ or $U$, since independent six-sets on a twelve-cycle alternate. With at most eleven occupied labels the size is at most $11h+12\le C$, regardless of core choices.

With twelve occupied labels each $g$ is forbidden by a paired triangle on its $Q_i$ side, for either orientation. Taking $L$ in copy 1 excludes $w$ by $ab$, and taking $U$ excludes $z$ by $EF$. Thus at most three core vertices remain, and taking all three is forbidden by the book in $G$. In $H$ the only newly bare spokes are from $x,y$ to the two $g$ tips meeting $Q_0$ in copy 1. All other spokes retain a witness in that copy. Consequently the four intrinsic $(C+1)$-sets are exactly

$$
 \{x,y,z\}\cup L_1\cup S_2,\qquad
 \{x,y,w\}\cup U_1\cup S_2,\qquad S\in\{L,U\},
$$

using every clone of the indicated classes. The retained tip has no contacts in the chosen sides and each centre has at most one contacted label there, so all four sets work. Dropping $x$ gives original tops, establishing the claimed cap.

## What hits them

Their intersection is $\{x,y\}$. In $H$ both endpoints reach every label within two steps through a $g$ tip. Every two co-occurring labels have a common $g$ neighbour. For different copies use the first side and the $Q_i$ containing the second label. For labels of the same side use a $g$ containing that side, which works also for clones.

The tip $z$ reaches $a,b$ in copy 1 through $x,y$ and $e,c,f,d$ through $E,F$. Likewise $w$ reaches $E,F$ through $x,y$ and $A,C,D,B$ through $a,b$. Neither $z$ nor $w$ has a common neighbour with a label in copy 2. Thus the only far pairs internal to any witness are its chosen tip paired with a point on the chosen second side. A matching uses at most one pair per tip and each such pair occurs in just one witness.

Use one clone of each displayed target in copy 2 and add

$$
 z a_2,\quad z E_2,\qquad w b_2,\quad w F_2 .
$$

The four pairs are far, the two leaves on each star are nonadjacent, the leaf sets are disjoint and the additions form a forest. This excludes triangles with one, two or three new edges. Each witness is hit exactly once. Thus the cap is restored with fewer marks even with a spanning marked graph and no useful contact at a compulsory vertex.

## A sharp stopping family with a compulsory tip

The reverse phenomenon also occurs. **Every triangle-free graph $J$ on $m\ge1$ vertices occurs as the exact row of remaining conflicts** in a diameter-two host with a connected spanning marked graph. Put $A=V(J)$, $a=\alpha(J)$ and $k=\max(1,m-a)$. Use the following vertices and edges only.

* Start with $xyz$ a triangle and $A$ inducing $J$. Use $k$ independent vertices $R$. Join every point of $A$ to $y$ and every point of $R$.
* Use $g=m+1$ independent guards $u$ and $v_t$ for $t\in A$. Join all guards to $z$ and all of $R$. Join $u$ to $x$. Join each $v_t$ to $y$ and $t$.
* Add $g$ disjoint edges on fresh points $P$. Join every guard to all of $P$.

The neighbourhood of $u$ induces $xz$, the disjoint edges on $P$ and isolates. In that of $v_t$ one sees $zy,yt$, all edges from $t$ to $R$ and the disjoint edges on $P$. Both are triangle-free. Off the guards the part on $A$ and $\{y\}\cup R$ is the join of a triangle-free graph and an independent set. The remaining triangle $xyz$ attaches just at $y$ and $P$ is separate. Thus there is no $K_4$. The marked graph spans and is connected by $xyz,xzu,yzv_t,yv_t t$, the triangles $v_t t r$ for $r\in R$, and all guard triangles on $P$.

Erase $xy$. Its only tip $z$ has both spokes thick. In the resulting graph the **only** far pairs are $xt$ for $t\in A$. Indeed $x$ now has neighbours $u,z$, missing $A$ and reaching all other points. Every point of $A$ reaches the other points of $A$, the $v$ guards and $z$ via $y$, reaches $u$ via $R$ and reaches $P$ via its own guard. All guards see $z,R,P$ and reach one another via $z$. The remaining pairs among $z,R,P$ use $u$, while $y$ reaches $u$ via $z$ and $R,P$ via any $v$ guard. Restoring $xy$ makes the diameter two.

Set $C=2+2g+k+a$. In either graph at most $2g$ points occur among the guards and $P$ by assigning a different pair to each guard, giving disjoint triangles. If neither $y$ nor any of $R$ is selected the total is at most $2+2g+m\le C$. Otherwise $A$ contributes at most $a$ by triangles. The original cap is at most $C$ by $xyz$. To exceed it after erasure one needs all three of $x,y,z$, hence no guards because of $xzu,yzv_t$, and the complete family is

$$
 \{x,y,z\}\cup R\cup P\cup T,\qquad T\text{ any maximum independent set of }J .
$$

Every displayed set works. All its edges have supports, including the $R$ contacts via the $v$ guards, and no triangle occurs. Dropping $x$ attains $C$ originally. The only possible useful additions therefore form one star at $x$ with leaves independent in $J$.

For $J=K_{r,r}$, $r\ge1$, each witness contains $r$ far pairs but **no** simultaneous insertion hits both witnesses. The two shores are the two maximum traces. Each edge of the row has support in the very same $R$. For $J$ a four-vertex path, the two end leaves instead give a full hit, even though neither is compulsory. This realizes the distinction in [§4](README.md) on actual graphs, without any completion choices. The order $3+m+k+3g$ is at most $2C$, so disjoint edges and restriction supply an immediate full comparison. No minimum-marked or first-failure assertion is made.

## Stopping with only the two ends compulsory

There is also a spanning obstruction with $K=\{x,y\}$, a useful far pair in **every** witness and two genuine singleton tip records. Return to the **first**, two-cycle construction, take $h\ge12$, and make these changes before erasure.

* Join both $z,w$ to the second-copy labels $a,f,d,B,E$. Add $a_2 E_2,d_2 B_2$ and $a_1 f_2,E_1 f_2$ (complete between the classes).
* Add the triangle $ypq$ on two fresh points $p,q$ and join both of them to $A,c,e,D$ of copy 1 and $A,F,D,e,c$ of copy 2.

Here are direct checks of the modified graph. The five contacted labels of $z,w$ in copy 2 were independent. The pairs $a_2 E_2,d_2 B_2$ had no common neighbour within the second copy, and are disjoint. The cross-copy edges from $f_2$ go to two nonadjacent labels. Thus the label graph is still triangle-free. For each $g$ its label neighbours contain no consecutive cycle labels. In its neighbourhood the only labels touching $x,y$ are as before, with no common label. For $z,w$ the new label neighbours induce just the two added pairs on copy 2 and an edge from $f_2$ to one member of the old first-copy pair, besides that pair itself. No two labels adjacent to the same endpoint are joined in these neighbourhoods. Thus every tip neighbourhood is still triangle-free, and off the tips the old centres have disjoint independent label contacts. Finally the combined label contacts of $p,q$ are independent even with the extra edges, and miss the neighbours of $x,y$ among the labels. Apart from each other, their neighbourhoods coincide and are independent. This proves $K_4$-freeness.

Each added edge lies in a triangle by construction, and all cycle edges stay bare. The marked graph remains connected and spanning. Erasing $xy$ still demotes just the four indicated spokes, since neither $p$ nor $q$ sees $x$ and the new label contacts of the tips miss both endpoints. Put $C'=12h+3$. At most eleven occupied labels give size at most $11h+14\le C'$. With twelve, all $g$ and one of $z,w$ are still excluded. At most one of $p,q$ can occur even without $y$, since both sides of copy 1 have a contacted label. Thus $G$ has cap at most $C'$. To exceed it after erasure one needs exactly one of the four earlier witnesses with exactly one of $p,q$ adjoined, using all clones. All eight work. The new label edges run between opposite sides of copy 2 or use $f_2$ with $a_1$ or $E_1$, the first-copy end being absent whenever the chosen tip sees it. The selected tip's label contacts within the set are independent, and no new triangle uses a selected endpoint. The contacts of $p,q$ are supported by each other in the ambient graph. Dropping $x$ gives original tops.

Each label of copy 2 belongs to or has a neighbour in $\{a,f,d,B,E\}$ there. Thus the former far pairs to $z,w$ have disappeared. Each of $p,q$ reaches all tips through $y$, all labels in copy 2 through its contacts there or directly, and all labels in copy 1 through its contacts, directly or via $y$ (in particular $b,F$ via $y$). It misses $x$ and every remaining neighbour of $x$. The only far pairs internal to any witness are therefore $xp,xq$, one per witness. They conflict by $pq$. No other insertion can help, since discarding irrelevant pairs preserves legality. The two tip records are $\{z\}$ and $\{w\}$ and the intersection is exactly $\{x,y\}$.

One can even complete the original graph to diameter two by repeatedly adding far pairs. No such pair is internal to any of the eight witnesses in the pre-erasure graph, where $xp,xq$ have the path via $y$. The three vertices $x,p,q$ already reach every vertex within two steps there. Thus completion changes none of their incidences and keeps exactly the same witnesses and useful far pairs after erasure. As before the order $24h+14$ is below the first-failure regime. This obstructs the inference from a far pair **per** witness to a simultaneous legal hit even after completion, with no claim about other erasures or unrestricted rewiring.
