# 51 · A six-vertex repair for a four-cover with no bare contacts

**Paper results. The general cost-four comparison is open.** One can gain five over the cap-$(C-1)$ graph left by a four-cover by losing one more point and passing two **separate** row tests (§2). For a red edge $xy$ inside the cover, use a private centre $d$ of $xy$ as the lost point. In particular the comparison holds if $d$ is farther than two in that smaller graph from the outside blue rim neighbours of both $x$ and $y$. This works however many other private centres there are. There are also direct repairs for overlapping blue neighbourhoods in the single-conflict case and for certain rim squares (§3).

In failure each private centre has a rank witness and an alternating walk **at the same end** of the conflict (§4). A single red conflict additionally forces a common overflow with doubly blocked private centres and a top on the opposite side (§5). For every signing, every single deletion and both orientations there are constraints from the remaining blocked rim (§6). A single eight-label link realises all five surviving cover shapes and defeats all the one-point bipartition tests even with fresh signings. The six-vertex repair pays for that example (§7).

## 1. Setting and the cover exchanges

Let $G$ be finite, simple, K₄-free, with safe cap $S(G)\le C$. Bare edges are in no triangle, marked edges are in triangles, and safe sets avoid bare edges and triangles. Let $r$ have no bare neighbour, $F=G-r$, $W=N_G(r)$, $L=G[W]$ and $X=V(F)\setminus W$. Write $M(C)=R(3,C+1)-1$. The comparison means $|G|\le M(C)$, allowing arbitrary reconstruction. We use $C\ge8$ for the gap and degree applications, as at a first failure in [Bridge §§1–3](../48-synthesis/Bridge.md). The explicit constructions need only their stated cap hypotheses.

Use ambient marks throughout. Suppose the marked edges on $F$ are signed so every surviving triangle has both colours. Let $K$ contain the bare and red edges, and $\bar K$ the bare and blue edges. Each is triangle-free with all independent sets ambient-safe. Newly bare edges on restriction may be given arbitrary signs when passing from an intrinsic signing to this convention. We never infer intrinsic safety from ambient safety. The link $L$ is triangle-free and every rim edge is marked in $G$. No triangle of $F$ uses two rim edges.

Let $A\subseteq W$ cover all blue rim edges. Put
$$
 T=K-A,\qquad q=C-1,\qquad
 R_i=N_K(i)\cap V(T),\quad P_i=N_{\rm blue\ rim}(i)\setminus A,\quad
 U_i=R_i\cup P_i\qquad(i\in A).
$$
Then $\alpha(T)\le q$ by appending $r$. A top of $T$ is an independent set of size $q$ and a near is one of size $q-1$. Use the same ranks on restrictions of $T$. A row into a graph is a set of old neighbours of a new vertex. In a triangle-free extension the rows must be independent, with disjoint rows at adjacent new vertices.

Suppose the comparison fails. Then $|F|=M(C)$ by the side bound. By [Gap](../48-synthesis/Gap.md) no blue cover has size at most three on either orientation. If $|A|=4$ we have
$$
 M(C)-M(C-1)=4,\qquad |T|=M(q),\qquad \alpha(T)=q .
$$
In particular every independent row misses a top of $T$, since otherwise one more vertex works at cap $q$. These statements apply anew at every four-cover. More generally if, after deleting at most three old labels, **any** fresh signing retains the entire surviving rim on one side, appending $r$ gives the smaller cap and the gap pays. This uses only the proved four-point bound.

### Complete exchange rule

From now on take $|A|=4$ whenever discussing a specified cover unless stated otherwise. Write $E_b,E_r$ for the blue and red rim edges. For any $D\subseteq A$ set $P(D)=\bigcup_{i\in D}P_i$. All covers obtained by dropping exactly $D$ are
$$
 (A\setminus D)\cup B,\qquad
 E_b[D]=\varnothing,\qquad P(D)\subseteq B\subseteq W\setminus A .
$$
Indeed the only possible unpaid edges are those internal to $D$ or from $D$ to the exterior. For fixed $D$ use $B=P(D)$ for both the size and independence tests. Enlarging cannot cure either defect. From a four-cover the size stays at most four exactly when $|P(D)|\le |D|$. For independence require simultaneously
$$
 E_r[A\setminus D]=\varnothing,\qquad
 E_r[P(D)]=\varnothing,\qquad E_r(A\setminus D,P(D))=\varnothing.
$$
These three tests need **no** size bound. An independent cover gives a new vertex on it since any old independent set missing it can take $r$ safely. Equivalently sign the root spokes red on the cover and blue elsewhere. Thus in failure $|P(D)|\ge |D|$ whenever $E_b[D]=\varnothing$, each $P_i$ is nonempty, and every exchange killing all old red conflicts either drops both ends of a blue edge or makes a new red conflict.

Up to isomorphism the triangle-free graphs $K[A]$ are the empty graph, one edge, two disjoint edges, a two-edge path, a three-edge path, the three-leaf star and the square, with isolates understood. Indeed three edges give a tree, and four edges require a four-cycle. The empty case works, as does the star by dropping its centre. The table gives the inclusion-minimal $D$ killing all red edges. Test **all supersets** by the rule above since a further drop can remove a conflict with a surviving label.

| Red edges | Minimal drops | Examples of forced conflicts in failure |
|---|---|---|
| $xy$ with $z,w$ isolated | $x$ or $y$ | Each $P_x,P_y$ has a red contact to $\{z,w\}$. |
| $xy,zw$ | One end from each | For each allowed pair of drops test both outside rows against both survivors and each other. |
| $xy,yz$ with $w$ isolated | $y$ or $xz$ | $P_y$ has a red contact to $w$. |
| $xy,yz,zw$ | $xz,yz,yw$ | The drop $yz$ is always allowed. |
| $xy,yz,zw,wx$ | $xz$ or $yw$ | The two outside sets of each opposite pair have a red edge between them. |

Here a word such as $xz$ in a drop column is a set of labels. Each $P_i$ is host-independent and anticomplete in $L$ to every rim neighbour of $i$, proving the listed shortcuts. In particular a forced contact from $P_i$ to $j$ implies $ij$ absent in the host.

## 2. Lose one point and install six

For every $i$, $U_i$ is a bipartite transversal of the tops of $T$ with independent parts $R_i,P_i$. Indeed a miss can take $i,r$ safely. Any bare contact of $i$ is retained, any triangle with $i$ but without $r$ needs a retained edge, and the possible triangles with $r$ are excluded by the rim cover and the two rows. If $xy\in K[A]$, then $U_x,U_y$ are disjoint. Two retained contacts would give a retained triangle, and an overlap involving a blue rim contact would give a triangle in $L$.

**Six-site lemma.** Let $T$ be any triangle-free graph of cap $q$ with two disjoint bipartite transversals $U_x,U_y$ as above. One can use **any** bipartitions $R_i,P_i$ of them in this lemma. Fix $d\notin U_x\cup U_y$ in $T$ and put $B=T-d$. For $i=x,y$ independently, with $j$ the other label, find an independent row $Z_i$ of $B$ such that
$$
 P_i\subseteq Z_i,\qquad Z_i\cap P_j=\varnothing,\qquad
 \begin{cases}
 Z_i\text{ hits every independent }q\text{-set of } B,\\
 Z_i\cup R_i\text{ hits every independent }(q-1)\text{-set of } B .
 \end{cases}                                                   \tag{1}
$$
Then one obtains $|T|+5$ vertices at cap $q+1$, the full comparison when $|A|=4$.

Use sites $0,1,2,3,4,5$ with respective rows
$$
 Z_x,\ Z_y,\ R_x,\ R_y,\ P_x,\ P_y
$$
and edges $05,14,23,25,34,45$. This is the square $2,3,4,5,2$ with a leaf at each of $4,5$. Adjacent rows are disjoint, including $05,14$ by (1). Every independent pair either uses a $Z$ row or is $24$ or $35$, so excludes an old top. The only independent triples are $012,013,024,135$. Each contains either $0,2$ or $1,3$, so excludes an old near. There is no larger independent set of sites. This proves the assertion, including the zero- and one-site cases by the old cap. For these containment and disjointness conditions (1) is exact for this construction. Pairs $04,15$ force the top tests and triples $024,135$ force the near tests. There is no compatibility condition between $Z_x$ and $Z_y$.

**Distance corollary.** If $d$ has distance at least three in $T$ from $P_x\cup P_y$, use $Z_i=N_T(d)\cup P_i$. A missed top could take $d$. A missed near for $Z_i\cup R_i$ could take $d$ and would miss $U_i$ at size $q$. Thus in failure, for every $d$ outside the two transversals at least one connected component of $T[U_x]$ or $T[U_y]$ has vertices on **both shores** within distance two of $d$. Otherwise choose the far shore of every component for its $P$ part, allowing an empty shore. In particular every private centre of the retained rim hit $xy$ is subject to this conclusion. It lies outside $W$ and both its legs are blue.

**Another six-site choice.** If $N_T(d)$ merely misses $U_x\cup U_y$, take a complete bipartite graph with shores
$$
 (R_x,P_x,N_T(d)),\qquad (R_y,P_y,N_T(d))
$$
where entries denote distinct sites with those rows. Omit just the edge between the two copies of $N_T(d)$. Adjacent rows are disjoint. Any independent pair misses a transversal or the neighbourhood of $d$, and an independent triple misses both a transversal and the neighbourhood, giving the same cap by appending $d$. Thus $U_x\cup U_y$ must dominate $T$ in failure. In particular **any** triangle-free graph of cap $q$ with three pairwise disjoint closed neighbourhoods gains five at cap $q+1$. Two of the closed neighbourhoods are disjoint bipartite top transversals by maximality, and use the third centre for $d$. This is conditional on the input graph, with no stronger universal Ramsey gap assumed.

## 3. Two direct repairs using the rim

Use the original rows of §1, $|A|=4$ and $xy$ red.

**One conflict.** Suppose $z\in A\setminus\{x,y\}$, $xz$ absent in the host and $yz$ absent from $K$. This includes either isolate of a single red conflict when $xz$ is absent. The comparison holds if
$$
 R_z\cap P_y=\varnothing,\qquad
 P_z\cap P_y=\varnothing,\qquad
 E_T(R_z,P_z\setminus P_x)=\varnothing .                         \tag{2}
$$
In particular when $P_z\subseteq P_x$ and $P_z\ne\varnothing$, only $R_z\cap P_y=\varnothing$ needs checking beyond the red shape. The common blue neighbour precludes $xz$.

Use §2's sites **without 1**, this time on all of $T$, with row $0$ equal to $R_z\cup(P_z\setminus P_x)$. Condition (2) ensures independence and disjointness for $05$. Pairs $02,03$ miss $R_z$ and respectively $R_x,R_y$, so a top could take both labels in $K$. Pair $04$ misses $U_z$ and $24,35$ miss the corresponding transversals. The only triple $024$ misses $U_x\cup U_z$. A near missing that union can take $x,z,r$ safely, since $xz$ is absent. This pays for all five sites.

**One extra blue neighbour.** Again assume $xz$ absent and $yz$ absent from $K$. Suppose $P_z\setminus P_x=\{d\}$, with
$$
 d\notin R_x\cup U_y,\qquad R_z\cap P_y=\varnothing,\qquad
 N_T(d)\cap P_x=\varnothing.
$$
This allows $zd$ to be blocked. On $T-d$ use the first graph of §2 with rows $R_z,N_T(d),R_x,R_y,P_x,P_y$ in order. The two new disjointness checks are exactly the displayed intersections. Pairs involving site 1 pay by appending $d$. The rest pay as in the five-site proof since $P_z$ off $d$ is covered by $P_x$. Triple $024$ still permits $x,z,r$. For $012,013$ first append $d$ to the missed near. The resulting top still misses $R_z$ and respectively $R_x,R_y$, so could take both corresponding labels in $K$. For $135$ appending $d$ misses $U_y$. This gives the comparison even when (2) fails on the extra neighbour.

**A square.** Suppose the cyclic rim $z,y,x,d,z$ has three red edges $zy,yx,xd$ and blue $dz$, with $z,y,x\in A$, $d\notin A$, and $P_z=\{d\}$. Equivalently for this test the other blue edges must all be covered by $x,y$ and the fourth cover label. The comparison holds even if $zd$ has many blockers.

On $T-d$ use the **second** construction of §2 with shores
$$
 (R_x\setminus\{d\},P_x,R_z),\qquad (R_y,P_y,N_T(d))
$$
and omit the edge between the last two entries. Indeed $R_z$ misses $U_y$ by $zy$, and $N_T(d)$ misses $U_x$ by $dx$ and triangle-freeness of $K,L$. Also $d\notin U_y$ by the link. Adjacent rows are disjoint. Each last entry hits every top off $d$ by $U_z$ and by appending $d$ respectively. The two other within-shore pairs pay by $U_x,U_y$. A near missing the first shore could take $r,x,z$ since $xz$ is absent and $d$ was removed. A near missing the second could take $d$ to reach a top missing $U_y$. These are the only triples.

## 4. What each private centre must witness

A private centre $d$ of $xy$ in $K$ means that $xyd$ is a host triangle with $xd,yd$ blue. Return to (1), with $B=T-d$ and the original bipartitions. If the comparison fails there is an end $i\in\{x,y\}$ where **no** $Z_i$ works. Fix this same end throughout the next two tests and call the other end $j$.

### A rank witness

Write $D=N_T(d)$, $H_i=P_j\cup N_B(P_i)$, with the latter neighbourhood a union of open neighbourhoods. The independent row
$$
                  P_i\cup(D\setminus H_i)
$$
misses $P_j$, so (1) supplies an independent $I$ of $B$ of one of the following forms.

* A top missing that row.
* A near missing that row and $R_i$.

In both cases
$$
                \varnothing\ne I\cap D\subseteq H_i .             \tag{3}
$$
Indeed otherwise append $d$, using the old cap or the transversal $U_i$. Thus the obstruction occurs on a single trace. Every retained contact there either belongs to $P_j$ or lies on a two-edge path in $T$ from $d$ to $P_i$. In the latter case the middle point is outside $W$ if it sees $i$ in the host, by triangle-freeness of $L$.

More precisely at least one of the following must occur on $I$.

* A bare $da$ with $a\in I\cap D$.
* A triangle $dab$ with $a,b\in I$. Here $ab$ is blue and either exactly one leg is retained or both ends are in (3).
* For the near only, a triangle $dia$ with $a\in I$, $ia$ blue and $da$ red.

Otherwise $I$ takes $r,d$ for the top, or $r,d,i$ for the near. The original rows exclude all other obstructions. In particular $d$ misses $r$ and $di$ is marked. If $a\in P_j$ then $da$ is a red hit already private at $j$, and $ia$ is impossible. Thus if $da$ is the sole retained leg for such an $a$ in a triangle in the second alternative, $da$ has another private centre inside $T$. This conclusion does not require a minimum-hit signing.

### A simultaneous change of the contacts at $d$

Consider the host link at $d$ on $V_d=N_G(d)\cap V(B)$, with rim colours inherited from $K$. Seek a set $S\subseteq V_d$ with the following requirements.

1. No red link edge has both ends in $S$, and every blue one has an end there.
2. Include the set $M_i$ of bare contacts of $d$ in $B$ and all $a\in V_d$ with $ia$ blue.
3. Exclude $H_i\cap V_d$.

These conditions suffice for $Z_i=P_i\cup S$. Condition 1 makes $S$ independent, and 3 gives the two further row conditions. A missed top can take $r,d$ by 1 and the bare requirements. A missed near also avoiding $R_i$ can take $r,d,i$ by the extra inclusions. These statements check only the sets needed for (1). The rows on the two sides of (1) need not arise in a single new signing of $F$.

Here is an equivalent walk obstruction to these three conditions. A true literal denotes inclusion. A blue edge propagates false to true, a red edge true to false, in either direction. Without the exclusions, $D$ is a solution since $di$ is blue. Failure therefore gives

* an odd alternating walk from $H_i\cap V_d$ to $H_i\cap V_d$ starting and ending blue, or
* an even alternating walk from $H_i\cap V_d$ to $M_i$ starting blue and ending red, allowing length zero for a common label.

To verify the criterion, in a satisfiable two-literal system simultaneous prescribed literals fail exactly when one implies the complement of another, allowing the same prescription twice. Close the prescriptions under implications. If both literals at one point are reached, reverse and complement one path to get the claimed implication. Otherwise the closed assignment extends by taking the original satisfying assignment on unforced variables. Every clause with a forced false literal already has its other literal forced true. Here at least one offending prescription must be an exclusion, and one may start there by reverse complementation. This proves the claim and also shows that the displayed walks obstruct this particular row recipe.

For example if every component of the signed link at $d$ that meets the exclusions admits a bipartition placing all exclusions on one shore and all required points there on the other, take that other shore, keeping $D$ on untouched components. If this works at both ends the comparison follows even with close contacts. More generally the exact alternating tests can be used instead. In failure the walk and (3) have the same end $i$ but need not use the same forbidden label.

## 5. The two signs and changes of private hits

### Every cover label

For every $i\in A$ put $D_i=R_i\cap N_T(P_i)$. The independent row $(R_i\setminus D_i)\cup P_i$ misses a top $I_i$ of $T$ by extremality. All retained contacts of $i$ on this top lie in $D_i$. Each such $a$ sees some $p\in P_i$ in $T$, so $a$ lies off $W$ and $ia$ is marked. Neither a bare obstruction nor a root triangle prevents inserting $i,r$. Thus there is a triangle $iab$ with $a,b\in I_i$, $ab$ blue and at least one retained leg $ia$. We get
$$
       ia,ap\text{ red},\qquad ip,ab\text{ blue},\quad a,b\in X.   \tag{4}
$$
Indeed if $ib$ is blue, $b$ is off $W$ because $P_i$ was avoided. Then $ia$ is private at $b$ while $ip$ is private at $a$ on the other side. If $ib$ is red, $b\in D_i$ and the two sets of retained neighbours of $a,b$ in $P_i$ are nonempty and disjoint, by K₄-freeness on $i,a,b$ and any shared neighbour. Thus **a singleton $P_i$ always gives the first alternative**. This proves a simultaneous requirement for all four labels, with potentially different tops.

A further test fixes $T$ and recolours all marked spokes from $i$ into $T$ after deleting $A\setminus\{i\}$. Forcing every surviving rim edge at $i$ red would retain the entire remaining root rim and pay by §1. In the link at $i$ on $T$ the original spoke assignment solves the unforced system. By the literal argument of §4 there must be a red-ended odd alternating walk between two members of $N_L(i)\setminus A$, at least one in $P_i$. Bare contacts are isolated in that system. One must force even the currently red rim contacts to stay red.

### A single red edge $xy$ in $A$

On the opposite side $W\setminus A$ is independent, so it misses an independent $C$-set $J$ of $\bar K$ by extremality. The only possible rim obstruction to taking $r$ is $xy$. Thus $x,y\in J$, and $J$ misses every private centre of $xy$ in $K$.

Now erase $xy$ from $K$. For each private centre $d$ where possible insert one of $xd,yd$ having no common retained neighbour after the erasure. These insertions work simultaneously. The centres are host-independent by K₄-freeness and we insert only one leg per centre. The row $A$ is now independent and the graph off $A$ is still $T$. Consequently in failure the edited graph has an independent $(C+1)$-set $S$ through $x,y$, or else a new vertex on $A$ works. Every old host triangle inside $S$ was private for $xy$ since that is the only erased hit. There is at least one by the safe cap and preservation of bare edges. **Every** such centre $d\in S$ has both legs blocked by retained paths of length two after erasure. Each also has the §4 witnesses in the original $T$.

In fact $P=S\setminus\{x,y\}$ is an independent $(C-1)$-set in $K$ dominating every label outside $S$. Otherwise that label must see both $x$ and $y$ by applying the cap to $P+x$ and $P+y$, impossible in $K$. This $P$ may contain the other cover labels, so need not be a top of $T$.

### Reassign all spokes at a centre

Choose, **among orientations and four-covers**, a pair minimising the number of red conflicts inside the cover. The next test also applies to any single-conflict cover in failure. Fix one red conflict $xy$. Try turning $xy$ blue and solving the entire spoke formula at each of its original private centres $d$, using the new rim colours in $G[N_F(d)]$. A rim edge of colour $s$ forbids both spokes having colour $s$. All centres are outside $W$ and pairwise host-nonadjacent. Thus no triangle uses two centres. Every triangle through a changed spoke is checked locally and all other triangles at $xy$ already had mixed legs. The only changed root rim colour is $xy$. If all formulas pass the cover remains valid with one fewer conflict.

Hence some centre rejects. Before the change its formula was satisfiable, so every inconsistent subformula after the change uses $xy$. With that clause left out, **both** spokes to $x,y$ are forced blue. A minimal inconsistent subformula needs at least ten edges and eight active neighbours by [44 §1](https://github.com/Drefetr/open-math-agents/blob/83df292fb125e48f99f0a7de09a2853d9714146d/RamseyRelative/Parallel/44-links/Links.md) and Bridge §4. This centre is also doubly blocked, since an unblocked leg alone would pay the flip. No claim is made that this particular centre belongs to $S$.

Moreover, at least five clauses of the inconsistent subformula avoid **both** $x$ and $y$. To see this, in its support put $J_x=N(x)\setminus\{y\}$, $J_y=N(y)\setminus\{x\}$ and let $V$ be the rest after also excluding $x,y$. The $J$ sets are disjoint and independent. Suppose at most four edges avoid both hubs. If there is no edge between the $J$ sets and none within $V$, give $x,y,V$ one bit and both $J$ sets the other. Only $xy$ is monochromatic. Otherwise $V$ is bipartite and has at most three edges to the $J$ sets. Give $x,y$ opposite bits and each $J$ set the bit opposite its hub. Choose a proper colouring of $V$ or its inverse leaving at most one monochromatic contact. Either way a global inversion if needed pays the only monochromatic clause, a contradiction.

For one conflict, $x,y$ are themselves signing-deletion roots by installing the prescribed root spokes and deleting either endpoint. If exactly one centre rejects, flip $xy$, reassign the accepting centres and install the root spokes. This signs $G-d$ for the rejecting centre $d$. Tests at that new root must include its own bare neighbours. In particular this does not give another zero-bare root automatically.

There is a stronger adaptive version in the single-conflict case. Remove **all** private centres, flip $xy$ and install the root spokes. This signs the remainder. Insert the removed vertices in any order. At the current point $v$, constrain the new spokes only by those rims whose present colour has a private centre already present, on the corresponding orientation. Solve those clauses and flip every other rim violated by that solution. A flipped edge had no pair of legs of the opposite colour in the present signed graph, and no old triangle has two such rims. Thus the old signing stays good and the new triangles all split. Restore any isolated ambient marks arbitrarily. In failure every such attempt stops at a vertex whose **privately supported** clauses alone contain a minimal inconsistent formula. Its neighbours and signs must be read at that step.

### Distinct optimisations

None of these tests assumes a minimum number of red hits. If desired one may minimise that count **after** minimising conflicts in the four-cover class. Then every red marked hit other than a rim edge with both endpoints outside $A$ has a private triangle. Otherwise dropping it preserves the cover and either improves the conflict count or lowers the hit count. An outside rim hit need not be droppable under this objective.

Separately, at a global red-hit minimum every red hit is private. For an addable blue edge one may drop all hits having just one private triangle which uses that edge. No two drops lie in one triangle by [40 §6](https://github.com/Drefetr/open-math-agents/blob/f6a3177cd7ef5834c9e716a8b5f224a1efea1e78/RamseyRelative/Parallel/40-one/README.md). Indeed hits sharing an endpoint of the added edge go to independent common neighbours, and hits at different ends cannot meet since the edge was addable. The addition pays every lost sole hit. Thus at most one such drop is available per addition at that optimum. The new blue cover cost can differ. One must recheck it before applying the four-cover conclusions.

## 6. Deleting a label and changing the orientation

### Repeated odd-cycle test

For each $u\in F$ take an arbitrary admissible orientation on $F-u$. Add every omitted rim edge whose ends have no common retained neighbour. No triangle uses two rim edges, so completing one cannot block another. Any blocker lies in $X$ and is a private centre for the omitted edge on the opposite side. If $E$ is the remaining set of blocked edges, **the host link** $L[V(E)]$ induced by its endpoints must contain an odd cycle. Otherwise use its two shores as rows of adjacent sites on the completed side. Each row hits every edge of $E$, so the old part of any independent set taking a site can take $r$ safely. This adds two after losing one, as in 40 §2.

Here is an exact version for a four-cover. First complete on $F$, retain $A$ and update the signs and rows. For $u\in A$ the endpoints are exactly the union of the three stars $\{i\}\cup P_i$ for $i\in A\setminus\{u\}$. Each $P_i$ is nonempty in failure and deleting a rim vertex cannot lose an exterior blocker on a surviving edge. Edges internal to the cover contribute no further labels. Give star centres bits and their leaves complementary bits. For each pair of stars impose the following relations using the full $L$.

| Relation on $i,j$ | Impose if any of these occur |
|---|---|
| Equal | $P_i\cap P_j\ne\varnothing$, $i$ sees $P_j$, or $j$ sees $P_i$ |
| Different | $ij\in L$ or an edge runs between $P_i,P_j$ |

This accounts for all identifications and edges since every leaf set is independent. A triple fails precisely when it contains a pair with both relations or all three pairs are constrained with an odd number of differences. Thus if no pair is mixed, **all six** pairs are constrained and the differences are exactly the pairs within classes of a partition into at most two classes. Fix one point and put its different partners with it, then use odd parity on every triple through that point.

For $u\in X$ remove from the blocked list exactly the edges whose sole blocker is $u$. The same relations apply using the updated stars, retaining empty stars as singleton centres only if incident with a surviving internal blocked edge. For other rim deletions just remove incident edges and again keep only active stars. For a fresh orientation rebuild the list from scratch. The odd-cycle requirement still applies even if the original cover no longer works. In particular after deleting $u$ one may first drop **all** red hits private only at $u$. Two such edges cannot be in a triangle since their endpoints lie in the triangle-free link at $u$. All surviving triangles thus keep a hit. This describes the corresponding simultaneous change on the opposite side as well.

### Fresh signings with a prescribed rim

For any $D\subseteq V(F)$ of size at most three choose a signing on $X\setminus D$ and prescribe **all** edges of $L-D$ red. The remaining variables are the marked edges from $W\setminus D$ to $X\setminus D$. For each mixed triangle the internal edge on one side of this partition has a prescribed colour. Forbid giving both cross edges that colour. This two-literal system is exact since the other triangles are already checked. If solvable it pays by §1, so every such system must be inconsistent in failure, including $D=A\setminus\{i\}$ for all four $i$. In particular the graph joining two variables when they occur in a common clause must have an odd cycle, since a bipartition solves the clauses. If $L-D$ is bipartite, projecting such a cycle onto its exterior coordinates gives an odd closed walk after deleting stationary steps. Indeed the steps changing the rim coordinate form an even closed walk. Thus the union of exterior links of the surviving rim vertices contains an odd cycle too.

Before choosing the exterior signing one may repeatedly remove exterior points whose current link permits spoke extension for every colouring of its edges. Fewer than eight nonisolated neighbours or fewer than ten link edges suffices by Bridge §4 and 44 §1. Keep $W\setminus D$ throughout. After solving on the remainder reinsert in reverse, colouring only the new spokes. No prescribed root rim changes. On the remainder any rim edge without an exterior common neighbour is completely free. In particular the restricted original signing works with all such edges turned red. If every remaining blue rim has lost all its centres the comparison follows. This reduction also works with arbitrary prescribed rim colours, for instance flipping a conflict while keeping all other rim colours.

### Degree conditions on the same witnesses

At failure all full-order sides before and after admissible switches have minimum degree at least three. For any retained marked $ab$ in such a side $H$ on $M(C)$ labels,
$$
 d_H(a)+d_H(b)+|\mathcal Z_{ab}(H)|\ \ge\ 8,                     \tag{5}
$$
where $\mathcal Z_{ab}(H)$ denotes its private centres in that signing. These are [Bridge §3](../48-synthesis/Bridge.md) applied to a singleton and to the complement of the two closed neighbourhoods and private centres. In the latter complement one can append both endpoints safely. The same minimum degree holds for each extremal $T$ at cap $q$, so every surviving vertex has at least three retained neighbours outside **each exchanged four-cover**. Also $|U_i|\ge4$ by the gap at $q$ since removing $U_i$ costs a top. A singleton $P_i$ therefore forces $|R_i|\ge3$.

For a single red conflict, on deleting $x$ and installing the root spokes as in §5, $r$ has red-side degree three. For each $i\in A\setminus\{x\}$ the private centres of $ri$ are exactly $P_i$. Equation (5) gives
$$
 d_K(i)+1-\mathbf 1_{\{ix\ \text{red}\}}+|P_i|\ \ge\ 5 .
$$
Thus $d_K(y)+|P_y|\ge5$ and the two isolates have $d_K(i)+|P_i|\ge4$. The same calculation holds with $x,y$ exchanged. The opposite degree of $r$ is $|W|-4$. In any of the extremal graphs two nonadjacent degree-three vertices may not share a neighbour, by the two-unit gap applied off their joint closed neighbourhood. These checks do not transplant a minimum-hit condition to a changed side.

No host minimality is needed. If one separately assumes a minimum-marked failure in the hereditary distance-one class, [37, Incidence §4](https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Incidence.md) also forces every marked vertex to survive singleton peeling. Edge erasure preserves that class because every remaining triangle survives with its signs off the original deletion. Our comparisons that install new rows use their own cap proofs.

## 7. One witness for the limits of the local tests

The following is a symbolic construction with no order-extremality assumption. For any integer $k\ge1$ there is a K₄-free noncolourable host with no bare contacts at $r$, signable off $r$, with the following features.

* Both minimum opposite-colour cover sizes are four, and all five surviving shapes of §1 occur on one side.
* For **every** $u\in F$ and **every** fresh signing off $r,u$, both completed endpoint tests fail. Each surviving rim edge has at least $k$ private centres in the side retaining that edge.
* Nevertheless the full comparison holds at the actual safe cap by §2.

Use four upper labels $a_0,\ldots,a_3$ and four lower labels $b_0,\ldots,b_3$. Join $r$ to these eight. Prescribe the following rim, up to simultaneous inversion.

| Colour | Edges |
|---|---|
| Red | Upper cycle $01230$, lower edges $02,13,01$ |
| Blue | $a_i b_i$ for $0\le i\le3$ |

The rim is triangle-free. An independent red-side cover of the blue matching would need at least four labels. It can take at most two upper and two lower. The two upper must be opposite, forcing the complementary lower opposite pair, a red edge. Thus the prescribed rim prevents signing the root. The red graph has a perfect matching and a four-cover (two points in each layer), so the reverse cover number is also four. Here are blue covers given by the indices chosen in the upper layer, with the complementary indices taken below.

| Upper indices | Red shape |
|---|---|
| $0,1$ | One edge |
| $2,3$ | Two disjoint edges |
| $0,1,2$ | Two-edge path and isolate |
| None | Three-edge path |
| All | Square |

Realise the rim with $k+1$ independent copies of the following attachments, sharing only the prescribed rim. In each copy take a fresh reference edge and attach one positive or negative K₄-free signal sender from each rim edge to the reference edge according to its prescribed relative colour. Use [Forced §1](../../DegreeThree/Forced.md), with signal endpoint distance at least four and otherwise private interiors. A sender admits both allowed colourings of its signals and forces the specified relation in every triangle-splitting colouring. All attachments extend the prescribed colours off $r$. No triangle or K₄ crosses interiors, since any clique using an interior vertex lies within its sender by the separation of the terminals. The only additional triangles on original labels use $r$. In particular its spokes are marked. These statements also apply to ambient signings since any unsigned edges in no triangle can be filled arbitrarily.

Deleting one exterior vertex damages at most one copy. Deleting a rim vertex leaves every sender for a **surviving** rim edge intact. In either case at least $k$ copies still force all surviving relative signs. For each intact sender there is a private triangle at the rim signal in the side retaining that edge. Otherwise flipping only that signal within this sender would preserve its colouring and violate its required relation. The centres in distinct copies are distinct. This proves the private bound, prevents any rim completion and also prevents a switch changing just one rim colour on the undeleted graph.

After losing one rim label the surviving three matching pairs contain a pentagon, namely the upper path on those three indices, the spokes of the matching at its ends and the lower diagonal between their mates. These are all endpoints of surviving matching edges. For the red endpoint test, losing an upper label leaves the same path and lower diagonal among red endpoints. Losing a lower label leaves the whole upper cycle and an intact lower diagonal among red endpoints. Its two matching edges and either upper two-edge path between their mates give a pentagon. With no rim loss both endpoint sets are full. The argument is invariant under colour inversion and uses both signs on the cycles.

Finally use the first four-cover in the table with $x=a_0,y=a_1$. Take a private centre $d$ of $xy$ inside one sender. In $T$ both terminal vertices $x,y$ are gone. Any path from $d$ out of its sender must go through the reference edge's endpoints, at distance at least three from $d$ even in the host with $x,y$ removed. Hence $d$ is farther than two from $P_x\cup P_y=\{b_0,b_1\}$. The distance corollary proves the comparison. This separates the repair from cover exchanges, single-edge recolouring and the full family of one-deletion bipartition tests. It supplies no witness against the unrestricted bridge.

## 8. Hand-off and provenance

**First open implication.** Even when $xy$ is the only red edge in $A$, can it happen that no private centre and no choice of bipartitions allow both rows in (1), while the common overflow of §5, the opposite top and all the fresh-signing constraints of §6 hold at $|F|=M(C)$? For a given centre it suffices to obstruct just **one** end, and different centres may obstruct different ends. Start with a doubly blocked centre in $S$ and a singleton $P_i$ on the obstructed end. Then (4) gives a private hit in each orientation linked by one triangle leg. The remaining task is to force a passing row at that end or change the signing. If just one centre rejects the spoke switch, there is also the explicit new root of §5. Neither the singleton assumption nor uniqueness of the rejecting centre is forced here.

For synthesis, §2 is a general triangle-free comparison lemma. Sections 3–6 specify which extra inputs come from a genuine host. Section 7 shows that even together the exchange and one-point bipartition tests can miss a valid comparison. Induction giving order and cap would not preserve the sign, rows or private centres used here.

**Record.** The refreshed source `research/rr-48-synthesis` was `ef91ca1297a9101534ebece183f110f9645d2282`, exactly the reference, with no intervening changes. The assigned `research/rr-51-zero` was absent. This report starts in an isolated sparse checkout at that source. The inputs were [48](../48-synthesis/README.md), Bridge §§1–4 and Gap there, plus the individual pins for 40 §§1–6, 8–9, 37 Incidence §4 and 44 Links §1 linked above. The sender existence argument is the one already in the source tree.

All claims here are paper proofs. No new finite search, numerical bound computation, solver output or kernel-checked result is used. The example is proved for all $k$ by construction. There are no mathematical run limits, timeouts or negative computational certificates. The following publication check from a clone of the fork needs Git only. Expect a single parent equal to the source, one added README and no whitespace errors.

~~~bash
set -eu
git fetch --no-tags origin refs/heads/research/rr-51-zero
h=$(git rev-parse FETCH_HEAD)
b=ef91ca1297a9101534ebece183f110f9645d2282
test "$(git show -s --format=%P "$h")" = "$b"
git diff --name-status "$b" "$h"
git diff --check "$b" "$h"
git diff "$b" "$h"
~~~
