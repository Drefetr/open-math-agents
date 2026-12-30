# A family without a single independent guard

For each $t\ge20$ there is a $K_4$-free host of order $2t+59$ and exact safe cap $C=t+30$ with three disjoint pairs of minimum ambient prices $(10,9,9)$ in a common link. It has **all** of the following properties.

* The ten has five tips, the union has size twenty, $J$ is empty, and the extra bare contact witnesses the opposite crossing. Both kinds of private tip at $vw$ required by [Reopening §2](Reopening.md) occur.
* Every independent auxiliary guard allowed by [Bare §2](Bare.md) misses a critical selection. All the common-neighbour tests of Bare §5 already hold and there is no nontrivial link at $p$ in $D$ to thin. Both orientations in Bare §3 also fail on this same graph.
* The transfer in [Guard §1](Guard.md) repairs the whole family with three additional spokes on just two old labels. There is no change to the graph induced on $D$.

These are examples for the local hypotheses only. In §§1–3 the two-site test of [Guard §2](Guard.md) also succeeds. The modification in §4 forces both alternating support paths, even with a common witness, and still defeats the single guard. Neither version gives a counterexample to Ramsey comparison.

## 1. Construction

Take the cycle $x,u,y,v,w,l,x$ and its hub $a$. Each set in the table is independent, with the indicated contacts on the six roots.

| Labels | Size | Root neighbours |
|---|---:|---|
| $Y$ | 4 | $y,v,w$ |
| $L$ | 4 | $v,w,l$ |
| $p$ | 1 | $u,v,w$ |
| $Q$ | 4 | $x,u,y,l$ |
| $H_0$ | 4 | $v,w$ |
| $A$ | $t$ | $u,y$ |
| $B$ | $t$ | $x,l$ |
| $z,r$ | 2 | none |

Partition $A=A_0\sqcup A_1\sqcup A_2$ and $B=B_0\sqcup B_1\sqcup B_2$, with sizes $t-10,5,5$ in that order. Here subscripts denote parts of the example, unrelated to the auxiliary guard of Bare. Write $A'=A_1\cup A_2$, $B'=B_1\cup B_2$. Make the following complete joins.

* Join $A_0$ to $B$, and $B_0$ to $A'$.
* Join $H_0$ to $A\cup Q$.
* Join $Y\cup L$ to $A'\cup B'$.
* Join $z$ to $A'\cup B'\cup\{p\}\cup Q$, and $r$ to $B_0\cup\{p\}\cup Q$.

Add three disjoint complete tripartite graphs. In each call the parts $c_i,d_i,e_i$ and give every part the indicated size. Join both of the first two parts to the common labels listed, then make the two individual joins in the last two columns. There are no further edges.

| $i$ | Size per part | Common labels | Extra at $c_i$ | Extra at $d_i$ |
|---|---:|---|---|---|
| $a$ | 1 | $a$ | $y$ | $w$ |
| $Y$ | 5 | $Y\cup\{z\}$ | $A_1$ | $A_2$ |
| $L$ | 5 | $L\cup\{z\}$ | $B_1$ | $B_2$ |

To check clique exclusion one can collapse each independent class of identical open neighbourhoods to one label. For clarity, a four-clique touching a tripartite graph cannot contain three of its vertices since $e_i$ has no external contact. An adjacent pair in the block has independent common external neighbours. At a single block vertex its external neighbours induce a bipartite graph, so a four-clique there is impossible too. Outside the blocks, the nonroot graph is triangle-free. A triangle of roots is impossible. At each root edge, its common neighbours outside the blocks are independent, by the listed joins. This exhausts the possibilities.

The minimum rows are
$$
 X_i=\{x,u,a,y,l,p\}\cup Q,\quad
 X_j=\{y,v,a,u,w\}\cup Y,\quad
 X_k=\{w,l,a,v,x\}\cup L .
$$
In each case the common tips are compulsory and the remaining exclusive links are covered by the crossing partners. After deleting common tips and the mate, each crossing partner meets a nonempty star in that link. There is just one bare root contact, $up$, compulsory separately. Thus the three prices, union size and two-row size are $10,9,9,20,15$. The exterior $D$ of the two nines retains exactly $p,Q,H_0,A,B,z,r$ and the three blocks. The permissible $A,B$ of Bare are forced here since the entire old $u,x$ neighbourhoods are the crossing sets.

## 2. Exact cap

The three blocks contribute at most $2+10+10=22$ in total. The $A,B$ contribution is at most $t$ since the two joins between the arms are bare, and $|A'|+|B'|=20\le t$. At most four points come from $Q,H_0$ by their bare join. Among $p,z,r$ at most two are possible, and at most one when $Q$ is hit, since $pz,pr$ are bare and every $Q$ label has bare spokes to $z,r$. The six roots together with the hub contribute at most six, since selecting the hub forces the chosen roots to be independent on the cycle.

The target sum is $t+22+4+1+3$. When neither $Q$ nor $H_0$ is hit the unused four units cover the possible extra unit on $p,z,r$ and three extra on roots and hub. When $Q$ is hit, it excludes $z,r$ and forbids taking either $uy$ or $xl$ in full. Hence at most four roots and hub in total are available. With $p$ selected, $u$ is excluded and $vw$ cannot be taken in full. Four then requires the hub and the alternating triple $x,y,w$. This forbids both $c_a,d_a$ by triangles and costs one point in the first block. Without $p$ the unused point pays for four.

When $H_0$ is hit, $A$ is excluded by its bare join. If $B$ is also hit then $vw,xl$ cannot be taken in full, giving the same four-point bound. If $p$ is selected the same first-block argument applies. Without $p$ there is a possible additional expense for $z,r$. We include it below.

It remains to pay for $Y,L$ and this possible additional expense. All losses in the following count use only $A,B$ and the two large blocks, disjoint from the first-block charge.

* If both arms are hit, only $A',B'$ occur. The bare joins $L$ to $A'$ and $Y$ to $B'$ exclude both private sets. Here $H_0$ is absent.
* If neither arm is hit, the unused $t\ge20$ covers all eight private tips, the two auxiliary labels and even the full root excess.
* With just $A$ hit, a point of $L$ excludes all ten of $A'$, enough to pay for both private sets. A point of $Y$ costs at least five. Indeed either an entire part $A_1,A_2$ is absent or the triangles through that point and the two parts exclude both $c_Y,d_Y$. This covers the four possible points of $Y$. Again $H_0$ is absent.
* With just $B$ hit but $B_0$ absent there is a loss of at least ten in $B$. This covers both private sets and the additional possible $z,r$ expense. With $B_0$ hit, $r$ is absent. Any point of $Y$ excludes all ten of $B'$. If $Y$ is absent, a point of $L$ **or** the point $z$ costs at least five by the two parts $B_1,B_2$ and the $L$ block, as above. This covers all of $L$ and $z$. In the $H_0$ case we may therefore charge $z$ separately, leaving the point allocated to $p$ available for a fourth root when $p$ is absent.

This proves the upper bound. Equality follows from the selections below.

## 3. Three families of maximum selections

In each block omit **any one whole part** and select the other two. Denote the resulting 22 points by $K$. All 27 choices work with each of
$$
 E_1=K\cup\{p\}\cup H_0\cup B,\quad
 E_2=K\cup\{p\}\cup Q\cup B,\quad
 E_3=K\cup\{p\}\cup Q\cup A.
$$
They are intrinsically safe on $D$. The selected within-block edges have witnesses in the omitted part. The selected edges between a block and the arm parts have witness $z$. No triangle or other edge occurs in the selection. Each has size $C-3$ and accepts $x,y,w$ in the original host, proving equality. Each is maximum on $D$ since $y,l,v$ always return.

An independent guard in $W=R\setminus(A\cup B\cup H_0)$ can touch at most one part of each block. Omit that part, making an arbitrary choice in untouched blocks. Neither $z$ nor $r$ is selected. Hence $E_1$ avoids the guard and allows four sites, for instance $0,3,6,12$. Moreover $p$ shares a neighbour with every $b\in B$ via $z$ or $r$, and every $h\in H_0$ shares one with that same $b$ via $A_0$. The link of $p$ on $D$ consists of two isolated points. No erasure or completion in Bare §5 changes the test. In the two orders of Bare §3 the selections $E_2,E_3$ respectively allow four sites. Thus all three profiles reach $C+1$. The upper bound $C+1$ follows from the one-unit shortfall in the individual cases in [Bare](Bare.md).

For the repair connect site 6 to the singleton in $c_a$ and sites 0 and 3 to the singleton in $d_a$. These are adjacent old labels. They form the entire hub neighbourhood in $D$, and $c_a$ misses $A$. Thus [Guard §1](Guard.md) applies with $a,x,y,w$. Equality at cap $C$ is also attained by $E_1$ together with any three sites outside the hit groups that miss these extra contacts, for instance $12,13,14$.

## 4. The same obstruction with both alternating support paths

For $t\ge21$ make the following changes without changing order. Continue to use $A$ for the actual tips of $uy$ in $R$.

* Remove one vertex $s_u$ from the part $A_0$ and from $A$. Replace its entire neighbourhood by the one specified below. Let $s_x$ be the singleton of $e_a$. Pick distinct $q_0,q_1\in Q$.
* Delete the joins from $A_1$ to $H_0$. Delete $q_0y,q_0l$. Join $q_0$ to $A_1,B_1$.
* Give $s_u$ the neighbourhood $\{u,q_0,q_1,z\}\cup B_0$. Add $x,q_0,q_1,z$ to the neighbourhood of $s_x$.

The last rule leaves $s_x$ in its block and misses the hub. Neither new contact creates a bare root spoke or changes the minimum rows. In particular $q_0$ misses both crossing partners and $q_1$ sees both. All four new contacts $s_u q_i,s_x q_i$ for $i=0,1$ have the common witness $z$. To check clique exclusion it suffices to inspect the new edges. The new neighbours of $s_x$ have no contact with $c_a,d_a$. At each of $s_x,s_u$ the only new link edges are from $q_0,q_1$ to its root and $z$. At $q_0$ the link joins $u,x$ to each other, $u$ to $s_u,A_1$, $x$ to $s_x,B_1$, and $z$ to $s_u,s_x,A_1,B_1$. The remaining neighbours $H_0,r$ are isolated there. These links are triangle-free. Deleting the join to $A_1$ keeps every $H_0,Q$ pair bare.

Both obstructions in [Guard §2](Guard.md) now occur. For $a_1\in A_1$, $b_1\in B_1$ the two paths are
$$
 a_1,q_0,s_u,q_1 \qquad\text{and}\qquad b_1,q_0,s_x,q_1 .
$$
They use the same two points of $Q$ and the same middle-edge witness. The first and last edges also have witness $z$ in $D$. In particular the two-site rule with a fixed extra root on either arm fails.

**Upper bound.** Count $s_u$ with the $A$ arm, so this enlarged arm again has size $t$. It has a bare join to $B_0$. If both arms are hit, only $A',s_u,B'$ can occur, of total size $21\le t$. With $A'$ hit the two private sets are excluded as before. If $A'$ is missed in this mixed case, at most eleven arm points occur, saving at least ten. The cases with only one arm hit retain the same five- and ten-point charges of §2. In particular whenever $B_0$ is hit it excludes $r$, and whenever $B$ is hit without $B_0$ and the other arm is absent there is a ten-point saving.

If $H_0$ is hit the only possible points on the enlarged $A$ arm are $s_u,A_1$. With $B$ missed the arm deficit is at least $t-6\ge15$, covering even eight tips, three extra roots and one extra auxiliary label. With $B$ hit the two forbidden root pairs are unchanged. When both arms are hit here, $B_0$ is absent and at most sixteen arm points occur, leaving at least five units for the auxiliaries if $A'$ is hit and at least ten otherwise. Thus the accounting with $H_0$ present still holds.

When $Q$ is hit, $r$ is absent. Now $z$ can replace $p$ only if the two points of $Q\setminus\{q_0,q_1\}$ are absent, saving at least two. If the only selected point of $Q$ is $q_0$, the three missing points cover the full root excess. Otherwise a selected point still forbids $uy,xl$ in full and the previous four-root argument applies. With neither $H_0$ nor $Q$ hit the four-point saving is unchanged. This proves the same upper bound $t+30$.

**Lower bound and guard failure.** Keep all 27 selections $E_1$. For $E_2,E_3$ omit the part $e_a$ when forming $K$, and include $s_u$ with the shortened $A$ in $E_3$. There are nine choices in each of these two families. In the latter two selections the added edges involving $q_0,q_1$ have witness $z$ in $D$ and create no selected triangle. These selections accept $y,l,v$, so the cap is attained. The full old contact sets on the two arms are now $A\cup\{s_u\}$ and $B\cup\{s_x\}$. Hence $E_2,E_3$ still give the two opposite orientations. For **every** permitted enlargement of $A,B$ in Bare §2 the selection $E_1$ can still omit the parts touched by the independent guard. It never uses $s_u$ and always hits $B$. Even when the second guard includes $s_x$, the pairs $p,s_x$ and $h,s_x$ for $h\in H_0$ have witnesses $z$ and $q_0$ respectively. The thinning check is unchanged. The hub repair of §3 still works since $s_x$ misses the hub and the guarded contacts at $c_a,d_a$ are unchanged.

[guard.py](guard.py) checks the actual graphs, including the minimum prices, clique exclusion, support assertions, the two paths or their absence, and all stated selections. Its exact cap solver branches on identical-neighbourhood classes in the hypergraph of bare pairs and triangles. Its returned selection is checked for safety in the graph. The three original outputs in the table use the empty auxiliary guard and the two opposite orientations. The proof above handles every independent auxiliary guard.

| Version | Order | Input cap | Each original output | Repaired cap | Marks before and after |
|---|---:|---:|---:|---:|---|
| Basic | 99 | 50 | 51 | 50 | 599 to 293 |
| Basic | 107 | 54 | 55 | 54 | 615 to 293 |
| Basic | 123 | 62 | 63 | 62 | 647 to 293 |
| Shared witness | 101 | 51 | 52 | 51 | 619 to 311 |
| Shared witness | 107 | 54 | 55 | 54 | 631 to 311 |
| Shared witness | 123 | 62 | 63 | 62 | 663 to 311 |
