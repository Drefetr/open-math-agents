# 102 · The weak-edge pentagon and a necessary crossing

**The six-label weak link is excluded at every cap of a first failure.** Use minimum marks and then maximum bare count. Neither position of the weak edge in §1 can occur, even with arbitrary crossings between the exclusive rows. See [Equality.md](Equality.md) for the complete argument. In the specified link at $C\ge12$, with distance at most two from $s$ and at least three distinct exterior witnesses across the six thick pairs, it proves
$$
                         |G|+I\le7C-26\le M(C).
$$
The two additional hypotheses follow in the chosen minimizer. The first inequality counts all six rows together and uses the bare neighbour $b$ when the rows are tight. The second follows from ten explicit triangle-free graphs and the ordinary merge. The [Lean module](Equality102.lean) checks the safety rules, the local inequality on all 64 subsets, the sum and the numerical implications from explicit inputs. [Seeds.cpp](Seeds.cpp) independently verifies each finite input in two ways, including the three [graph6 records](Small.graph6.txt).

**The equality case.** [Crossing.md](Crossing.md) proves $|L|-\rho(L)\ge M(C)-6C+21$ and the matching and blocker assertions at $M(C)=7C-25$. [Equality, §1](Equality.md) closes that case without new Ramsey examples. Every top must contain the same point $z$. The crossing matching persists without conflicts through $z$, but the full neighbourhood of 5 then admits 2. At $C=20$ the separate positive witness of order 121 also rules out the value 115.

## Earlier results and constructions

**The anticomplete singleton is excluded.** In particular the two intrinsic sole blockers of [81] cannot coexist with the other hypotheses at seven and two fives. There are two proofs for that case. The order proof below works at every marked degree of the common neighbour, with arbitrary exclusive counts and even several common neighbours. The five-site construction in §3 gives a separate strict descent at the original order. It uses no diameter assumption once the local configuration is given.

More generally, in the six-label configuration let $L$ consist of the points outside $N[s]$ seeing $2$ or $3$. Even after dropping anticompleteness, **every** set hitting the bare edges and triangles inside $L$ has size at least

$$
                       M(C)-6C+20 \ \ge\ 1 .
$$

Every one of those conflicts uses an exclusive point from each side. Section 2 gives extra terms. Section 4 records what the old simultaneous tests force on one opposite top, including the structure at eleven repeats. No finite search is needed for the local exclusions.

## 1. Hypotheses and the linear Ramsey bound

Use a finite simple $K_4$-free graph. An edge is marked if in a triangle, bare otherwise. A safe set avoids bare pairs and triangles. Write $S$ for maximum size and $\rho(D)$ for maximum size on $D$ with the ambient marks. Call an attaining selection a top. Intrinsic safety in an induced restriction implies ambient safety, since every witness in the restriction survives in the larger graph. Each neighbourhood is safe in its own host. Its edges are witnessed by the centre and its triangles would give a $K_4$. In particular every degree is at most the safe cap.

Let $M(r)=R(3,r+1)-1$, $M(0)=0$, $\Delta_j(r)=M(r)-M(r-j)$ and $\Delta=\Delta_1$. As in [94, §1][bridge], take the least failing cap $C\ge12$, order $n=M(C)+1$, $S(G)\le C$, minimum marked count and **then maximum bare count**. Smaller-cap comparison supplies only order implications. The maximum-bare choice implies distance at most two between any two distinct vertices. Otherwise joining a nonadjacent pair with no common neighbour creates a bare edge, preserves exactly the marks, and cannot increase the cap.

Assume [53, §1][53] and [81, §1][81]. The only neighbours of $s$ are a bare neighbour $b$ and the six marked neighbours $0,1,2,3,4,5$. On the labels the edges are exactly the cycle $012340$, the edge $05$ and, when $I=1$, also $25$. At $I=1$ the only witness of $25$ is $s$. At $I=0$ the weak edge is $s5$. The point $b$ misses all six. In particular $12,34$ are thick, so each has a witness outside $N[s]$. The proof of §2 only needs this last thickness, the displayed link, the cap and the distance bound. Minimum marks enters the inherited weak-link reduction and the separate descent in §3.

Put $p=C-1$, $P=V(G)\setminus N[s]$ and $H=G[P\cup\{1,4,5\}]$. In the notation of [81] let

$$
 R_i=N_G(i)\cap V(H),\quad Z=R_2\cap R_3,\quad
 A_i=R_i\setminus Z,\quad A=A_2\cup A_3,\quad R=A\cup Z .
$$

Indices $i,j$ range over $2,3$ in either order. The mates are $d_2=1,d_3=4$. Let $B_i$ be the $G$-bare contacts of $i$ in $H$, and $E_i=B_i$ with $5$ added only for $i=2,I=1$. Write $m(v)$ for marked degree and $k_i$ for the number of marked neighbours of $i$ in $P$. The assignment assumes $Z=\{z\}$ and $A_2,A_3$ anticomplete. Section 2 removes both assumptions for the necessary crossing inequality.

Every ambient-safe set on $H$ admits $s$, since $1,4,5$ are independent. Therefore $M(C)-4=|H|\le M(p)$. The four-point step gives $\Delta(C)=4$ and $|H|=M(p)$. Every deletion of fewer than $\Delta(p)$ vertices from $H$ leaves an intrinsic $p$-set. Its order exceeds $M(p-1)$ and its intrinsic cap is at most $p$. In particular three deletions are allowed. We never infer that a specified top survives.

### A uniform floor

Use the ordinary merge of [94, §3][bridge]

$$
 M(a+b)\ge M(a)+M(b)+a+1 \qquad (1\le a\le b,\ b\ge3)
$$

and the positive examples checked in [94][checks] at ranks $8,10,11,12,13$ of orders $35,45,52,58,63$, together with $M(1)=2$. The following table can be read left to right within each pair of rows, then down. The split is the smaller summand used to get the entry from earlier lower bounds.

| Rank | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Order | 58 | 63 | 67 | 71 | 79 | 83 | 89 | 96 | 102 | 108 |
| Split | seed | seed | 1 | 1 | 8 | 1 | 8 | 8 | 8 | 10 |

| Rank | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Order | 116 | 122 | 129 | 134 | 140 | 144 | 150 | 156 | 161 | 167 |
| Split | 11 | 11 | 12 | 12 | 13 | 13 | 12 | 13 | 14 | 12 |

All these orders are at least $6r-19$ at rank $r$. For $r\ge32$, merging $16$ with $r-16$ gains at least $79+17=96$. Induction gives

$$
                         M(r)\ge6r-19\qquad (r\ge12).                 \tag{1}
$$

No exact Ramsey value above rank one is needed.

## 2. A cover of the whole exterior

**Reusable order lemma.** Assume the link, the two thick pairs and the distance bound in §1 at a safe cap $C$. For a label $a$ write $P_a=P\cap N_G(a)$ and put $L=P_2\cup P_3$. Choose any ambient-safe $D\subseteq L$. Define

* $d=|L\setminus D|$ and $u$ equal to the number of mates that individually fail to join $D$,
* $h=|P_1\cap L|+|P_4\cap L|$ and $r=|(P_1\cap P_4)\setminus L|$,
* $Y_a=P_a\setminus(L\cup P_1\cup P_4)$ for $a=0,5$, and $t=|Y_0\cap Y_5|$.

Then $h\ge2+u$ and

$$
             n+19+(h-2-u)+r+t\ \le\ 6C+d .                          \tag{2}
$$

**Proof.** Partition $P$ in the following order.

1. Take $L$. Both unblocked mates can be taken together whenever both are available, since they miss each other. Add $s$ as well. Hence $|L|+3\le C+d+u$. For each mate, thickness gives a point of $P_{d_i}\cap P_i$ with a marked spoke to the mate. If this is its only contact in $L$ it cannot block the mate on $D$, even if it belongs to $D$. This proves $h\ge2+u$.
2. Take $(P_1\cup P_4)\setminus L$. Each mate already has three neighbours in $N[s]$, so the size is at most $2C-6-h-r$.
3. Take $Y_0\cup Y_5$. **Each** of $Y_0,Y_5$ has size at most $C-5$. Indeed for $a\in\{0,5\}$ let $a'$ be the other label. Then $Y_a+a'$ lies in $N(a)$, and $\{1,2,3,4,a'\}$ lies in $N(s)$. Both are safe and there is no edge from $Y_a$ to $\{1,2,3,4\}$. Their union is safe, including when $Y_a$ has many contacts to $a'$. This gives $2C-10-t$ for this part.
4. The remainder misses every label. Every point in it sees $b$ by the distance bound from $s$. The entire remainder is safe in $N(b)$ and can take all six labels, which are safe in $N(s)$ and anticomplete to it. This gives $C-6$.

Add the eight vertices of $N[s]$ to these bounds to get (2). In the last two parts $s$ is a witness in the host and is not selected. The proof does not move any marking from one graph to another.

**Consequence.** At a first failure (1) and (2) give

$$
        d\ \ge\ M(C)-6C+20+(h-2-u)+r+t\ \ge\ 1+(h-2-u)+r+t .       \tag{3}
$$

In particular take $|D|=\rho(L)$. The deficit $|L|-\rho(L)$ is the minimum number of points hitting all ambient bare edges and triangles inside $L$. Since $P_2$ and $P_3$ are each safe, every such conflict must contain points in **both** $P_2\setminus P_3$ and $P_3\setminus P_2$. These belong to $A_2,A_3$ respectively. A bare pair crosses directly and a triangle also contains a crossing edge. Thus anticompleteness forces $d=0$, a contradiction. This applies to the tree, the four-and-five case and arbitrary $Z$ under their common §1 assumptions. It does not require any of their special link classifications.

At two fives in §3, $h=4$ because each mate sees its two cycle neighbours in $L$ and no others there. Neither mate is blocked on $L$, so (2) already gives $n\le6C-21$. More generally, whenever $L$ itself is safe, (2) gives $|G|\le6C-19\le M(C)$ for $C\ge12$. This is the promised order comparison for that class.

## 3. The five-site replacement at seven

Here is a separate local proof under **minimum marks only** once the rows are given. Restore the singleton and anticompleteness. Let $W=H-z$, $X_i=N_H(z)\cap A_i$, $X=X_2\cup X_3$, and let $V_i$ consist of the nonisolates of $H[A_i]$. We use the seven-point pentagon of [66, §§3–5][66] and [81, §§1–4][81].

* The seven marked neighbours of $z$ in $G$ are $2,3,x,c,y,d,e$. In $H$ its link is exactly the cycle $x,c,y,d,e,x$ and isolates $B$. Here $q_2=x$, $q_3=y$, $v_2=e$, $v_3=d$, $X_i=\{q_i\}$. Thus $q_i,v_i,v_j,q_j$ in this order form the path after removing $c$ from the rim. The points $c,d,e$ lie in $F=W-A$. The point $z$ misses $1,4$ and also $5$ if $I=1$.
* At $k_2=k_3=5$ each $V_i$ is a pentagon containing the mate and $q_i$. Indeed both exclusive graphs must be nonbipartite by [53, Anticomplete §6][ac]. Each is triangle-free with at most the mate and the four points of $P$ marked at $i$ other than $z$ as nonisolates. The remaining points are exactly $E_i$ and are isolated even in $H[R]$. There are no edges between the two sides.

The construction also works if just side $i$ has the stated pentagon and the opposite row $A_j$ has $h_j$ nonisolates with
$$
                     2h_j < 6+m(z)+1+k_i+k_j+I,                       \tag{4}
$$
provided the singleton link and isolation conditions above still hold. The set $A_j$ can contain edges.

**One old graph.** Delete $s,i,j,z,q_i$ from $G$, leaving $G_0$. In particular $0,b$ stay. Use these rows on $G_0$.

* $S_0=\{0,b\}$.
* $D_i$ consists of $E_i$ and the shore containing $d_i$ of the four-vertex path $V_i-q_i$. It is independent and covers every remaining edge of $A_i$.
* $J=A_j$.
* $Q$ consists of **all** original bare neighbours of $z$ and $\{c,v_j\}$. This covers the remaining path $c,q_j,v_j,v_i$ in the link of $z$. It is independent and misses both $D_i$ and $J$. In particular any bare contacts $0,b$ of $z$ are included.

Add five sites with the following rows and exactly the displayed site edges.

| Site | $\sigma$ | $\alpha$ | $\beta$ | $\zeta$ | $\delta$ |
|---|---|---|---|---|---|
| Old row | $S_0$ | $D_i$ | $J$ | $Q$ | $D_i\cup J$ |

$$
            \beta\sigma,\quad\beta\alpha,\quad\beta\zeta,\quad
            \delta\sigma,\quad\delta\zeta .
$$

The two copies of $J$ are nonadjacent and one carries the extra shore $D_i$. Sites meeting $Q$ need no disjointness from $\sigma$ because $\sigma\zeta$ is absent. This removes the competing demands for $z$ by deleting it once and giving its surviving link to a single site.

**Recompute the marks.** The site graph has no triangle. Adjacent sites have disjoint rows, so all site edges are bare. Each row is triangle-free. This excludes every new $K_4$. The only triangles using a site consist of $\beta$ or $\delta$ with an edge in $J$. Every such old edge was marked via $j$ in $G$. Thus even if a site restores a mark lost in $G_0$, the old-old marks form a subset of the marks of $G$ on $G_0$. Exactly $2h_j$ new spokes are marked. All other spokes are bare. The removed marked edges at $s,z$ number $6+m(z)$, since $sz$ is absent. Among the remaining edges count $ij$ once, and on the two sides count $k_i+k_j+I$ by replacing each lost contact $z$ in the $k$ counts by its mate and including $25$ once if present. These are counts in **$G$**, without charging any extra marks lost with $q_i$. At two fives the loss is at least $24+I$ against ten new marks.

**Cap on this same graph.** The old trace of every safe selection is ambient-safe in $G$. The permitted site subsets are contained in one of the following three sets.

* In $\{\sigma,\alpha,\zeta\}$ return the corresponding subset of $s,i,z$. The $\sigma$ row excludes $0,b$ and the remaining neighbours of $s$ in $G_0$ are independent. The $\alpha$ row excludes the bare contacts, covers the surviving link edges of $i$ and excludes its mate and $5$ when required. Thus it also pays the joint return with $s$. The $\zeta$ row pays the return of $z$. The only common contact of $i,z$ on its exclusive side was $q_i$, which is gone, and $j$ is absent. There is no $sz$.
* In $\{\beta,\delta\}$ return $j$ for $\beta$ and $i$ for $\delta$. Either of these sites tests the full row $J$ for $j$ by bare spokes to its isolates and triangles on its edges. The extra $D_i$ at $\delta$ tests $i$. The only common neighbours of $i,j$ are $s,z$, both absent.
* In $\{\alpha,\delta\}$ return $i$ for $\alpha$ and $j$ for $\delta$, by the same row checks.

Hence the output has order $n-5+5=n$ and safe cap at most $C$. Inequality (4) contradicts minimum marks. No change to the secondary objective is needed. The rows test actual selected points. There is no assumption that two independent repairs can be combined or that an erased vertex still witnesses an edge. No compulsory-double result from a minimum-bare minimizer is used. The intrinsic support distinction of [79, §§1–2][79] and the simultaneous restoration rule of [93, §§1,4,6][93] are respected directly here.

## 4. What the common top costs before descent

These are conditional local implications from the two-fives hypotheses and the order tests of [81, §§2–4][81]. They are independent of the diameter count. We include the details to distinguish supports on $W$ from supports lost in a deletion.

### The traces

For $U\subseteq F$ and $D\subseteq W$ write
$$
 R_U(D)=\sum_{f\in U} (|N_W(f)\cap D|-1)_+,\qquad
 \operatorname{rep}(D)=R_F(D).
$$
Put $V=V_2\cup V_3$. In each cycle the mate shore $D_i$ of §3, with the isolates included, misses just one cycle edge $q_i r_i$ in the sense that it hits all the others. This follows by reading the four-vertex path. Put $K_i=\{q_i,r_i\}$ and $K_*=K_2\cup K_3$.

We recall the exact inputs from [81].

* Every cycle edge has a witness in $F$. Indeed [81, §4][81] protects the opposite cycle on $H-q_j$, and no point of $A+z$ can witness that cycle edge. Therefore adding a site on $A$ to $W$ does not change any old mark. The two sole blockers are intrinsic $W$-tops $T_{q_i}=U_{q_i}+\{q_i,v_i\}$ missing $B,c,v_j$, whose only link edge at $z$ is $q_i v_i$. To see the last assertion, add adjacent sites on $A$ and $B+\{c,v_j\}$ to $W$. Their edge is bare. The first site alone on a top would return $2,3$ together, with $s,z$ absent. The second forces a top missing its independent row, hence containing the only surviving rim edge or it could take $z$ in $H$. In particular **both** $q_i v_i$ are marked in $W$. No selected site can witness a selected old edge.
* On $W$ use adjacent sites on $D_2\cup D_3$ and $N_H(z)$. The first row is independent, the two disjoint. Their order is $M(p)+1$. Old traces are safe in $H$ since the second row just restores the old witnesses at $z$. The second site returns $z$, so the first forces an intrinsic $H$-top $T$ on $W$ missing both $D_i$. It contains $K_*$, since otherwise $s,i$ could return together on the deficient side. If $T$ avoids $B,c$ it contains both $v_i$. Indeed $T-q_i$ would take $s,i,z$ if the only remaining possible blocker $q_j v_j$ were absent. Thus $T$ meets $B$, contains $c$, or contains $d,e$ together. The top need not be intrinsic in $W$.
* All four pairs across $K_2,K_3$ have a common neighbour in $F$. The pair $xy$ uses $c$. For any other pair with no such neighbour, anticompleteness rules out common neighbours in $A$. Add it to $W$ in the preceding two-site construction. Neither row sees both endpoints, so the edge stays bare and creates no triangles. This forbids a compulsory pair, impossible.
* The mate pair also has a common neighbour in $F$ by [81, §3][81]. For the existence alone, over $H$ add a site on $R$ and suppose the mates have no common neighbour in $F$. They have none in $R$ either. Add $14$, creating just its triangle at the site. The site row stays triangle-free. No old $G$-bare edge is promoted, and the two mate spokes already had witnesses. An overrun must select the site, since an old trace can take $s$. Its trace then allows each inner label separately, and must contain both mates to prevent adding $s$ as well. The new triangle precludes this.

### A simultaneous cut when both shores request $z$

**Claim.** $\operatorname{rep}(K_*)\ge4$. The six pairs of $K_*$ all have common contacts in $F$. A point seeing $a$ of the four covers $\binom a2\le 2(a-1)_+$ pairs, strictly for $a=2,3$. Cost at most three would require a single point seeing all four and no other repeat. It must be $c$, which sees $x,y$. In particular $c$ would be the only witness in $F$ of both $q_i r_i$.

More generally this last simultaneous uniqueness is impossible. Delete $z,c$ from $H$. The pairs $q_i r_i$ are now bare. On $W-c$ put a path of three new sites $i',j',z'$ with respective rows
$$
                     D_i,\qquad D_j,\qquad B+\{q_i,v_j\}.
$$
All rows are independent and adjacent rows disjoint. The last covers the path $q_i,v_i,v_j,q_j$. No old mark is gained. A singleton site returns its label with $s$. For either inner label the uncovered edge is still bare. The only selectable pair consists of the leaves and returns $s,i,z$, because the last row excludes $q_i$. These returns give cap $p$ at order $M(p)-2+3=M(p)+1$, impossible. Thus both shores can omit their own contact without demanding two copies of $z$. The site at $z'$ is an independent cover, so neither deleted vertex is used as a witness.

### Support accounting for both sole blockers

Fix the **same** opposite top $T$ above and put $J_T=T\cap\{d,e\}$. Then
$$
\begin{aligned}
 |J_T|\ \le\ &
 R_{F\setminus T}(K_*\cup J_T)-R_{F\setminus T}(K_*)\\
 &+ R_{F\cap T}(V)-R_{F\cap T}(K_*).                              \tag{5}
\end{aligned}
$$

For each selected $v_i$ take a witness of $q_i v_i$ **in $W$**. It exists by the corresponding intrinsic sole blocker. It lies outside $T$ since both endpoints are selected. If it is in $F$ it already sees $q_i$, so adjoining $v_i$ pays a repeat on the first line. Two such payments add even at the same witness. Otherwise it lies in $V_i$ since it sees $q_i$ in $A$. It cannot be $r_i$ or any point of $K_*$, so $v_i$ itself pays a repeat on the second line, from $q_i$ to this additional cycle point. These latter payers are distinct. Moreover the witnesses of $q_i r_i$ all lie in $F\setminus T$. This proves (5) without identifying the tops or claiming disjointness of their whole support sets.

### Concentration if the total is eleven

By [81, §4][81], $\operatorname{rep}(V)\ge11$. In the equality case, up to interchanging $i,j$, the following stronger description holds.

1. The point $c$ sees all of $V_i$ and exactly $K_j$ on the other side. A second point $\nu\ne c$ sees all of $V_j$. The only other mixed point besides $c$ sees just $d_i$ on side $i$ and sees $d_j$ on side $j$. It may be $\nu$.
2. Both $c,\nu$ are outside $T$. If $T$ misses $B$, the repeats paid **outside the top** satisfy
$$
                  R_{F\setminus T}(K_*\cup\{d,e\})\ge6 .
$$
3. The single deletion $H-\{z,c,\nu\}$ has an intrinsic $p$-set. Every such set hits both $\{d_i\}\cup E_i$ and $\{d_j\}\cup E_j$. If it misses $B$, it contains an edge of the path $q_i,v_i,v_j,q_j$ with both ends and a witness surviving the deletion.

**Proof.** Write $a_i=R_F(V_i)$ and let $m_*$ count points of $F$ seeing both sides. Then $\operatorname{rep}(V)=a_2+a_3+m_*$. On either pentagon each proper nonempty subset induces a forest, so the edges witnessed at one point cost at least one repeat each unless the point sees all five. Covering all edges costs at least four, and at cost four exactly one full point accounts for every repeat. There are at least two mixed points. Indeed a lone mixed point would see both mates and all four points of $K_*$, contrary to the mate test of [81, §3][81]. That test requires adjacent common neighbours or a bare spoke to a common neighbour, and each mate sees an endpoint of its own compulsory edge.

If $a_i=4$, let $\mu$ be its full point. Every opposite edge has a witness other than $\mu$ by the simultaneous deletion in [81, §4][81]. To recall why, choose a cycle edge on $i$ whose cut path has the mate and $q_i$ on the same shore. If adjacent cut their edge, otherwise keep their two-edge route. That edge has only $\mu$ as witness in $H$. If the opposite edge also had only $\mu$, delete $\mu$ and cut both cycles there, using the mate shores with isolates. On the opposite side include $z$ if necessary to cover the leaf at $q_j$. Side $i$ already covers its leaf. On either side whose cut endpoints are both on its shore erase the now bare edge, otherwise leave it bare. The erased edges were marked in $G$ and their erasure destroys no triangle. The two independent disjoint rows at adjacent sites allow each singleton to return its inner label and $s$, contradicting order $M(p)+1$. Hence $\mu$ spends at most $a_j-4$ repeats on side $j$.

The only splits at eleven are $(4,4,3)$ and $(4,5,2)$ up to symmetry. In the former, the two full points can each see at most one opposite point. If both are mixed they can cover at best one row and one column of the $2\times2$ rectangle $K_2\times K_3$, leaving a corner and the mate pair for a single point with at most one contact per side. Using a full point for the mate pair instead leaves at least two corners. With fewer mixed full points at most two pairs per such point and one per remaining point are covered, short of five.

In the latter split all mixed points except possibly the full point $\mu$ of side $i$ see at most one point on $i$. Both $K_i$ points and $d_i$ must occur. The full point must be mixed, and it can see at most two points on $j$. If it misses a member of $K_j$, both points of $K_i$ must occur at the other mixed point. Thus it sees exactly $K_j$, and the other mixed point must cover the mates. Since $c$ sees both $q_i,q_j$, it is $\mu$. Away from $c$ the opposite cycle costs exactly four, forcing its full point $\nu$. This proves 1.

Each full point witnesses an edge of $T$ and is outside it. They pay at least three and one repeats on $K_*$ respectively. If $B$ is missed, $d,e$ are selected since $c$ is absent. No selected $v_i$ or $v_j$ can see a second point of its own cycle. Only the two absent points have repeats within either cycle. Thus both payments in (5) come from the first line, giving 2.

Finally $3<\Delta(p)$. On removing $z,c,\nu$ all surviving cycle edges are bare, since no other point witnesses them. A top missing a mate and its $E$ set could take that inner label with $s$. If the top misses $B$ it must block $z$ in $H$, requiring a surviving rim edge off $c$. Intrinsic safety witnesses that edge in the remaining graph. This proves 3, also when $\nu$ itself is a path vertex. There is no assumption of connectivity by exchanges.

## 5. Scope, verification and hand-off to 111

**For 111.** Apply [Equality, §§2–3](Equality.md) to remove the entire link in §1 from the maximum-bare minimizer. The next unresolved implication is whether every remaining weak triangle forces an equally restrictive link or another return. This does not give an unrestricted comparison or the distance bound in a minimum-bare minimizer.

For the current numerical proof and exact build commands, see [Equality, §4](Equality.md). The checks below cover the earlier constructions.

**Paper and Lean.** Sections 1–4 are paper proofs. [Weak102.lean](Weak102.lean) is standalone Lean 4.33.1, namespace `Erdos151.Weak102`. `linear` proves (1) given the ordinary merge and seed lower bounds. `join_at_one` proves the safety rule of §2 step 3 given neighbourhood safety. `order`, `defect` and `no_safe_union` prove the numerical implications from the partition and row estimates, with the Ramsey inputs where needed. Extracting these data from the host, the five-site construction and the support arguments are on paper. The file compiled with warnings as errors, and the individual `leanchecker` replay passed. The five axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

**Finite controls.** [check.py](check.py) checks 64 labelled row patterns from the two mate positions (four choices each), the choice of deleted side and $I$. It recomputes triangles and bare site edges, tests allowed site subsets, and checks the projected mixed contacts at eleven. These are local regressions. The site proof handles arbitrary old edges and bare contacts, including overlap between $Q$ and $S_0$. The two splits are also proved directly above.

With the pinned [52-point input][g52], the script independently checks the five examples used in (1). The circulants use the step sets in [94's check](../94-synthesis/check.py). At 58 the two layers have 29 points with within-layer differences $\pm\{4,6,7,9\}$ and $\pm\{4,6,13,14\}$, and shifts $0,2,3,5$ from the first layer to the second. The program checks triangle freedom, branches on inclusion and exclusion in the even positions, and caches the exact independence number and number of maxima on the remaining odd positions by the same recursion. The two branches are disjoint and exhaustive. Its counts agree with the separate greedy clique bound enumeration in [94's transcript](../94-synthesis/Controls.txt).

| Order | Edges | Independence number | Maximum sets |
|---:|---:|---:|---:|
| 35 | 140 | 8 | 3,360 |
| 45 | 225 | 10 | 1,539 |
| 52 | 283 | 11 | 11,303 |
| 58 | 348 | 12 | 32,625 |
| 63 | 378 | 13 | 20,790 |

**Provenance.** The source `research/rr-94-synthesis` resolved to `87c8681278f2e15bf684953322c1deff75651eba`, tree `05d868069cad3235d1ec9783d77e9770db1e0292`. The checkout was made at this exact commit. The destination was initially absent. A later refresh before publication showed no source movement. Earlier readings came from the immutable pins linked below, checked by blob identity in temporary storage. No other Round 8 branch supplied input.

From the branch root, with the 84 pin available locally, use the following commands. Omitting the graph argument runs just the local tests.

~~~bash
set -eu
base=87c8681278f2e15bf684953322c1deff75651eba
dir=RamseyRelative/Parallel/102-pentagon
test "$(git show -s --format=%P 2bf9a8fbdafbee240ea82e684d9610d54a23b380)" = "$base"
git diff --check "$base" HEAD
git diff --name-status "$base" HEAD
git diff "$base" HEAD
out=$(mktemp -d)
git show 96bbc2fa43f0dc7b7ca443b39daf380518e9a474:RamseyRelative/Parallel/84-rows/kolodyazhny52.g6 > "$out/g52"
cd "$dir"
python3 -B check.py "$out/g52"
lean -DwarningAsError=true -o "$out/Weak102.olean" Weak102.lean
(cd "$out" && LEAN_PATH="$out" leanchecker -v Weak102)
~~~

[bridge]: https://github.com/Drefetr/open-math-agents/blob/87c8681278f2e15bf684953322c1deff75651eba/RamseyRelative/Parallel/94-synthesis/Bridge.md
[checks]: https://github.com/Drefetr/open-math-agents/blob/87c8681278f2e15bf684953322c1deff75651eba/RamseyRelative/Parallel/94-synthesis/Checks.md
[53]: https://github.com/Drefetr/open-math-agents/blob/176b440492bf636b326342530ad6ea2185683225/RamseyRelative/Parallel/53-weak/README.md
[ac]: https://github.com/Drefetr/open-math-agents/blob/176b440492bf636b326342530ad6ea2185683225/RamseyRelative/Parallel/53-weak/Anticomplete.md
[66]: https://github.com/Drefetr/open-math-agents/blob/2b26c97394176943d1d152a1b9890956731a4cfe/RamseyRelative/Parallel/66-weak/README.md
[79]: https://github.com/Drefetr/open-math-agents/blob/eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10/RamseyRelative/Parallel/79-tips/README.md
[81]: https://github.com/Drefetr/open-math-agents/blob/047ce34eab399fc72419b77a6649a0c28101d95a/RamseyRelative/Parallel/81-weak/README.md
[93]: https://github.com/Drefetr/open-math-agents/blob/fcb01ea387cb964319f4c494297b63a7122797f7/RamseyRelative/Parallel/93-twostep/README.md
[g52]: https://github.com/Drefetr/open-math-agents/blob/96bbc2fa43f0dc7b7ca443b39daf380518e9a474/RamseyRelative/Parallel/84-rows/kolodyazhny52.g6
