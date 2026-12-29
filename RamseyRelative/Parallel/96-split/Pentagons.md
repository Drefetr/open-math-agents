# Two pentagons on one remainder

**Result.** In the both-covers equality case the two pentagons give an independent triple **two further deletions** when it can use the indicated four cover labels. At least sixteen old vertices are available to choose the triple for a suitable choice of the four labels. Section 4 gives an explicit simultaneous obstruction on *every* such triple and on every orientation of the four rows. Section 5 also tests triples taken directly from the corners and witnesses. These are sufficient constructions. I have not proved that one must succeed in general.

There is an unconditional exclusion at $C=12$. Each one-end domain has full order and an edge that no partial signing can touch. This conclusion uses the loss-nine equality hypotheses. It makes no assertion about arbitrary full-order graphs.

## 1. Fixing the two domains

Use precisely [Equality §§1–4](Equality.md), including the singleton hit $\{z\}$ and full minimum covers
$$
 A_x=\{y\}\cup F_x,\qquad A_y=\{x\}\cup F_y .
$$
The two bare sets are empty and the residual covers are disjoint triples. Write $q=C-2$, $N=M(q)$, $H=G-\{x,y\}$, $Q=R+z$ and $J_s=Q+F_s$ for $s=x,y$. A plus here means the induced graph on the indicated original labels. Write $\bar s$ for the other endpoint. We have
$$
 |R|=N,\quad M(q+1)=N+4,\quad M(C)=N+8.
$$
Use the **same** $R,F_x,F_y,z$ throughout. In particular no exchange of covers is needed. The following two ambient ranks will be useful.

* On $R$ the rank with markings from $H$ is at most $q$. A larger safe set of size $q+1$ could add $x,y$. A triangle through just one endpoint would have an opposite pair supported in $H$, contradicting its full cover. The resulting record misses $z$.
* On $J_s$ the rank with markings from $G-\bar s$ is at most $q+1$. Any such selection can take $\bar s$ in $G$, since all opposite pairs would be supported away from $\bar s$ and $A_{\bar s}$ misses the domain.

This distinction allows some bare spokes in a smaller graph to be omitted. It does not transport a signing. The initial derivation in [Equality](Equality.md) uses minimum marks. Given the record, covers, ranks and orders here, the new constructions use neither minimality nor any secondary optimization.

Index the supported cycles of [Equality §4](Equality.md) by $s$. Each is
$$
 a_s,b_s,u_s,c_s,v_s,a_s,\qquad
 F_s=\{a_s,b_s,c_s\},\qquad u_s,v_s\in Q.
$$
The only edge of $F_s$ is $a_sb_s$. Each of the five edges has an old witness in $R$ outside $N_G(s)$. A cycle may pass through $z$. The support statements refer to the indicated graph before any further deletions.

## 2. Each central edge resists every partial signing

In $J_s$ let $O_s=Q\cap N_G(s)$, writing graph names also for vertex sets. In particular $z\in O_s$. Every edge within $O_s$ is bare in $J_s$, since a second witness besides $s$ would put the edge in $D_s$ outside $A_s$.

A partial signing assigns some **marked** edges signs $+,-$ and splits every triangle touching an assigned edge, i.e. that triangle contains both signs. **No partial signing of $J_s$ assigns a sign to $a_sb_s$.** In fact for any such signing, after deleting its positive edges there is still a safe $(q+1)$-set missing $O_s$ and containing both $a_s,b_s$.

To prove this, erase the positives. Every original safe prohibition is respected by new safe sets, since every destroyed triangle has a retained negative pair, now bare. Next remove all remaining edges within $O_s$ and add one site with row $O_s$. Its spokes are bare, and the graph is $K_4$-free. Every old selection still lifts with markings from $G-\bar s$. Indeed all removed $O_s$ pairs had witness $s$ there and lay in no $J_s$ triangle, so none could remove the negative pair paying for a destroyed triangle. No previously bare pair of $G-\bar s$ has been made selectable. The old part has size at most $q+1$ by §1.

Order $M(q+1)+1$ forces a safe $(q+2)$-set. Thus it uses the site and its old part $T_s$ avoids $O_s$. This part is safe in the graph immediately after positive erasure, and therefore intrinsically safe in $J_s$. It can take $\bar s$ in $G$. If it missed either $a_s$ or $b_s$, it could add $s$ as well, up to triangles on $xy$, because its only possible neighbours of $s$ are in $F_s$. This gives a record missing $z$. Hence it contains both labels. If the edge were signed, interchange signs if necessary to make it negative. This contradicts the forced pair.

In particular each $J_s$ is unsignable, even though the two resulting tops may differ. For $C=12$ its budget is eleven and its order $M(11)\ge52$, contradicting the 49-point bound of [94 §1](../94-synthesis/Bridge.md). Thus **$C\ge13$** here.

**Location of the obstruction.** Put $W_s=N_{J_s}(a_s)\cap N_{J_s}(b_s)$. It is a nonempty independent subset of $R$ because a common neighbour in $N_G(s)$ would give a $K_4$. For either ordering $a,b$ of $a_s,b_s$, in the link at $a$ on $J_s-b$ keep edges with a witness there other than $a$. There is an odd walk between members of $W_s$, allowing equal ends. Otherwise colour every component meeting $W_s$ bipartitely with those points positive and give the corresponding spokes these signs. Give $ab$ the negative sign. Every triangle on $ab$ now splits. In a touched triangle at $a$ off $b$ the opposite edge either has a second witness, in which case its endpoints have opposite colours, or is thin in $J_s$. Indeed $b$ cannot be that second witness by $K_4$ exclusion. Sign a thin opposite edge as needed to split its unique triangle. This touches $ab$, impossible. The walk vertices are in $Q$ since $c_s$ misses $a,b$. At least one ordering has all walk vertices in $R$, since $z$ cannot see both $a$ and $b$. Its edge witnesses may use other labels of $J_s-b$.

## 3. A triple with four additional labels

Here is a reusable form. Take $P\subseteq R$ of size $t$, extra deletions $X\subseteq R-P$ and $T=R-(P\cup X)$. On shore $s$ place one copy of each member of $P$, and one site for each member of $E_s\subseteq F_s\cup\{z\}$. Alternatively use one empty site in place of $E_s$. Write $e_s$ for the number of these additional sites. Join all opposite pairs except the two copies of the same root of $P$. There are no same-shore edges. Each labelled site has a subrow of its original neighbourhood on $T$. Require the following.

1. Rows across site edges are disjoint. Keep $T$ unchanged.
2. For each shore, $P$ together with its additional labels is safe in the markings of $G-\bar s$. With an empty site require instead that $P$ is safe in $H$.
3. Apply [the binary all-edge tests](README.md#2-which-contacts-actually-block-a-selection) to the links on $T$. For a root of $P$ keep bare units from $H$ at both copies. For an additional label at $s$ keep bare units from $G-\bar s$. For every adjacent pair of labels on the same shore, at each common old point require at least one bare blocking spoke as in the common-tip clauses.

**Lemma.** Under these tests,
$$
 |X|\ \ge\ t+e_x+e_y-4. \tag{5}
$$

Indeed site edges are bare and the enlarged graph is $K_4$-free. Each new mark on $T$ has a witness in $H$, even when the witnessing site is on the unselected shore. Any selection of sites on one shore restores their labels in $G-\bar s$ by the contact, link and common-tip tests. All relevant original bare spokes are covered, since an edge bare in $G-\bar s$ is also bare in $H$ if both ends survive. Thus the selection has size at most $q+1$ by §1. With the empty-site option restore just the roots in $H$ and allow one extra for the empty site. A mixed selection uses exactly two copies of a single root. Restoring one in $H$ bounds the size by $q+1$ again. The order is $N-|X|+t+e_x+e_y$ and comparison at $q+1$ gives (5).

Taking $t=3$ and $E_s=\{c_s,d_s\}$ for either $d_s\in\{a_s,b_s\}$ gives **$|X|\ge3$**. Thus up to two deletions would still suffice for a contradiction. One pair and one empty site allow one deletion. Two empty sites recover the ordinary triple threshold. The extra labels need no independent-set hypothesis across different shores.

### Before choosing the triple

There is a second test on $Q=R+z$. Use just the two pairs $E_x,E_y$ in a complete bipartite join, with $Q$ as the old graph. The same proof works without the mixed case. Since the order is $N+5$, disjointness across the two sides must fail for every choice of valid rows. The old graph for this test includes $z$, unlike (5).

For example, normalize the link components as in [§3 of the report](README.md#3-independent-roots-and-constructive-choices), using the indicated ambient bare units. At each label take every nonbipartite component, every compulsory isolate, and one shore of each nontrivial bipartite component. For any fixed pair and orientations on side $x$, let $D$ be the union of those two rows. A $y$ label is blocked precisely if $D$ meets a compulsory contact or both shores of some flexible component. Consequently for **every** such $D$,
$$
 c_y\ \text{is blocked}\quad\text{or}\quad
 a_y\ \text{and}\ b_y\ \text{are both blocked}.
$$
Indeed the two rows within a pair can be chosen independently. This also holds with $x,y$ interchanged.

## 4. A common set of at least sixteen candidates

Orient each pentagon so $v_s\in R$, reversing the displayed order if necessary. Take $E_s=\{a_s,c_s\}$ and write
$$
 L_s=N_G(a_s)\cap R,\qquad K_s=N_G(c_s)\cap R,\qquad
 B=R\setminus(L_x\cup K_x\cup L_y\cup K_y).
$$
These four rows have size at most $q$, because each is safe in $H$ via its own label. Also $v_s\in L_s\cap K_s$. Put
$$
 \delta_s=(q-|L_s|)+(q-|K_s|)+|L_s\cap K_s|-1,\qquad
 k=|(L_x\cup K_x)\cap(L_y\cup K_y)|.
$$
The exact pool size is $N-4q+2+\delta_x+\delta_y+k$. **We claim**
$$
 \delta_x+\delta_y+k\ge3,\qquad |B|\ge N-4q+5\ge16. \tag{6}
$$
The last inequality uses $C\ge13$, $M(13)\ge63$ and the four-point steps, so $N=M(C)-8\ge4q+11$ by [94 §§1,4](../94-synthesis/Bridge.md).

### Proof of the three additional points

Every neighbourhood in $G$ is safe, hence has at most $C=q+2$ members. If $|L_s|=q$ then $N_G(a_s)=L_s\cup\{s,b_s\}$ is a top. If $|K_s|=q$, the only possible neighbours of $c_s$ outside $R$ are $s$ and at most one more.

Suppose $\delta_x=0$, so $L_x\cap K_x=\{v_x\}$. Both
$$
 K_x\cup\{a_x,y\},\qquad L_x\cup\{c_x,y\}
$$
are safe tops of $G$. Indeed each old row can add the indicated cover vertex with just one contact, marked through $x$. Thus it is safe in $G-y$ and can take $y$ by §1. Consequently

* Each of $a_y,c_y$ sees $K_x$. Otherwise its only contact with the first top would be $y$, marked through the supported pentagon on that side. Here $a_x$ has no available slot outside its displayed neighbourhood.
* At least one of $a_y,c_y$ sees $L_x$, since otherwise both would have to see $c_x$ to prevent addition to the second top. There is at most one slot. If $|L_y|=q$, then $a_y$ itself must see $L_x$, since it cannot see $c_x$.

Two further observations will be used. If both $L$ rows have size $q$ and intersect in just one point, its spokes to **both** $a$ labels must be bare in $G$. Indeed each $a$ can only meet the other's full neighbourhood in that point and therefore must be blocked there. In particular this point cannot equal $v_x$ or $v_y$.

Also $|L_x|=|K_y|=q$ and $L_x\cap K_y=\{v_x\}=\{v_y\}$ are impossible. Write $v$ for the common corner, which sees both $x,y$. The vertex $c_y$ cannot see $x$ since distinct common neighbours of $xy$ are independent. It sees $v$ on a marked spoke, so it must see $b_x$ to block addition to $N_G(a_x)$. This fills its last slot. Now $N_G(c_y)=K_y\cup\{y,b_x\}$ is a top. The only contacts of $a_x$ with this top are $v,b_x$, both marked through $x$ and nonadjacent by $K_4$ exclusion at $x,a_x$. This gives a safe $(C+1)$-set.

Suppose $\delta_x+\delta_y+k\le2$.

* If $k=0$ and either side has zero deficit, the first top above gives a contradiction. Otherwise both deficits are one. If both $L$ rows have size $q$, the full neighbourhood of $a_x$ can add $a_y$ without a contact. If, say, $|L_x|<q$, then $|L_x|=q-1$, $|K_x|=q$ and $L_x\cap K_x=\{v_x\}$. The first top $K_x\cup\{a_x,y\}$ still works by the same proof. Both $a_y,c_y$ miss $K_x$, so both must see $a_x$. Besides $L_x,x,b_x$ there is only one slot.
* If $k=1$, orient so $\delta_x=0$. Both $y$ labels meet $K_x$ and at least one meets $L_x$, so the unique crossing point is $v_x$ and lies in both $y$ rows. A full $L_y$ contradicts the bare-spoke observation. Otherwise $\delta_y\le1$ forces $|K_y|=q$ and $L_y\cap K_y=\{v_y\}$. This is the impossible common-corner configuration.
* If $k=2$, both deficits vanish. The $L$ rows meet. If they meet only once, that point is in neither $K$ row by the bare-spoke observation. But $K_x$ meets $L_y$ and $K_y$ meets $L_x$, forcing the second crossing point into both $L$ rows as well. Thus both crossing points belong to both $L$ rows. The $K$ rows meet, so their common point must be $v_x=v_y$ and is the only point of $L_x\cap K_y$, impossible.

This proves (6). In particular $B$ contains an independent triple by the elementary nine-point bound for $K_4$-free graphs. This argument permits all the support witnesses from the two sides to overlap.

### Testing the pool

Fix **any independent** $P\subset B$. In the full links on $R$ normalize one row $U_i$ per root, identical at both copies, with bare units from $H$. Choose the two additional rows on each side by the same normalization with bare units from $G-\bar s$, and call their unions $D_s'$ to distinguish them from the thick links $D_s$. These rows avoid $P$ automatically. Put
$$
 X=(D_x'\cap D_y')\ \cup\
 ((D_x'\cup D_y')\cap\bigcup_{i\in P} U_i)\ \cup\
 \bigcup_{\{i,j\}\subseteq P}(U_i\cap U_j).
$$
Restrict all rows after deleting $X$. There are no common-tip requirements on either shore, and the all-edge tests survive restriction. These are all possible collisions across site edges. By (5),
$$
                         |X|\ge |P|. \tag{7}
$$
In particular **every independent triple on this one pool must incur three distinct old labels**, even when both pentagons and all three roots charge the same points. A triple with at most two gives the requested comparison. The pool size alone does not settle the collision threshold.

For a numerical version take independent fair orientations for every flexible component of every label. For each $u\in R$ let $p_0(u),p_1(u)$ be the probabilities that zero or exactly one of the roots selects $u$. Let $r_s(u)$ be the probability that neither additional row on side $s$ selects it. These numbers use only independent Bernoulli probabilities $0,1/2,1$ at this point. A point escapes deletion exactly if zero roots choose it and some side misses it, or one root chooses it and both sides miss it. Thus
$$
 \sum_{u\in R}\left[1-p_0(u)(r_x(u)+r_y(u)-r_x(u)r_y(u))
                    -p_1(u)r_x(u)r_y(u)\right]\ge |P|.
$$
The bound also holds after pinning any subset of orientations. A strict reverse constructs a successful choice by conditional expectation. No independence between different old points is assumed.

**Safe sets in the same pool.** Formula (7) also holds for every $H$-safe $P\subseteq B$ if we use full root rows $U_i=N_R(i)-P$ and keep the additional rows as before. Indeed the whole pool misses the four additional labels. Any common old tip at an adjacent root pair is now in $X$, so the common-tip clauses hold after restriction. In particular the test applies to $P=N_H(v)\cap B$ for every $v\in H$. There also exists a safe five-set in $B$, since intrinsic cap four would give $|B|\le M(4)\le13$ by smaller-cap comparison. Thus the two cycles force at least five distinct charges on every such five-set. This deduction does not extend the fair-orientation calculation to adjacent roots.

**A local control distinguishing the gains.** In [pentagons.py](pentagons.py), take the two cycles $a_s,b_s,z,c_s,v_s$ joined to their respective centres, with $xy$ present. Witness each cycle edge with a new point seeing its ends. Use one point $h$ for both central edges $a_sb_s$ and private points elsewhere. Add three independent roots and two more points $i,j$, each seeing precisely the three roots and both $c$ labels. No other edges are present. This is $K_4$-free. The two cycles share a tip and a witness.

The bare contacts $i,j$ prevent the ordinary prescribed triple from working without both deletions. They also block the direct join of the two cover pairs on $Q$, since both $c$ rows must contain them. In (5) delete exactly $i,j$ and take $a_s,c_s$ on each shore. Copy the full remaining rows except for $h$ at the two $a$ labels. Its incidences were marked via $b_s$ and it is isolated in both remaining links. Now all required cross pairs have disjoint rows. The order increases from 16 to 21, with old ambient rank 14 and new intrinsic cap 14 by direct maximization. The control shows how the **same two deletions** pay for both conflicts. It does not have extremal order or establish the equality hypotheses.

## 5. Testing the actual pentagon witnesses

There is another source of triples outside the preceding pool. When $u_s,v_s\in R$, for every $w\in W_s$ the triple $\{u_s,v_s,w\}$ is safe in $H$. The two corners are nonadjacent by $K_4$ exclusion at $s,c_s$. Any edge from $w$ to $u_s$ or $v_s$ is marked in $H$ via $b_s$ or $a_s$ respectively. These edges can be bare in $R$. In particular the ordinary two-empty-site test of §3 applies using $H$ units, including when both edges are present. If one corner is $z$, or to test the two sides jointly, one can instead choose a corner in $R$ from each side and a distinct member of either $W_s$, checking safety in $H$ directly.

For independent triples with all shared incidences marked in $H$, the consistent component colouring of [the report](README.md) suffices whenever the relevant link union is bipartite. For an adjacent root pair a common tip needs a different test. Disjointness forbids taking it on opposite shores at different roots, while the common-tip clauses need a bare contact on each shore. Hence one root must take it bare at both copies and the other must omit it at both. In the all-edge system this pins the two relevant component orientations. In a nontrivial component the taking root must choose a bipartite shore containing the tip at both copies, and the omitting root must choose a shore missing it. An isolated incidence can be kept or dropped subject to the bare units. This gives a direct test even when a corner and the central witness are adjacent.

**Hand-off to 111.** On either supported cycle keep the cover pair through an old corner. First test the $Q$-row obstruction at the end of §3. On $R$ keep those same four labels and minimize the single union in (7) over the eligible triples and row choices. A failed identical-row attempt still leaves the separate-copy test (5). The unresolved step is to prove that some triple and choice actually violates these necessary inequalities, or to obtain a different gain from the two unsignable one-end domains.
