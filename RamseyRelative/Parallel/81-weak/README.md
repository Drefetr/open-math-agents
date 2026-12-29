# 81 · Simultaneous returns at the weak triangle

**Partial exclusion.** The singleton remains open. The following bounds count contacts on the *same* old domain. They apply in the unrestricted comparison, minimizing marks and then maximizing bare count.

Write $W=H-z$ and let $V_i$ consist of the nonisolates of $H[A_i]$. For $D\subseteq W$ put
$$
 \operatorname{rep}(D)=\sum_{q\in W-A} (|N_W(q)\cap D|-1)_+ .
$$
Thus an outside point seeing three specified vertices contributes two. The centres $s,2,3,z$, the labels $0,b$, and the entire row $A$ contribute nothing as witnesses.

| Hypotheses in addition to §1 | Necessary in a failure |
|---|---|
| Seven, pentagon, $k_2=k_3=5$ | $\operatorname{rep}(V_2\cup V_3)\ge11$. Both sole obstructions are intrinsic in $W$. A single top omitting both mates contains prescribed blocking edges on **both** sides. |
| $k_i=4,k_j=5$, $X_j$ a singleton | $\operatorname{rep}(V_i\cup V_j)\ge10$ at any $m(z)$. At eight, eight edges survive together in one subgraph of $W-X_j$ resistant to partial signing. |
| Seven, pentagon, arbitrary counts | Each intrinsic top after deleting $z,x,y$ loses a point from **each** of the two bodies in §2. For each body either the common top loses a point too or every intrinsic top deleting its triangle loses a point. The simultaneous row test of §3 does not need an exchange path of tops. |
| All singleton cases | Opposite private $23z$ bodies omit both mates. At $I=1$ they contain $b$ and are at least **three** changes from every original common body. At $I=0$ the extra possibility needs both $0,5$. See §5. |

In the tree the two shores force intrinsic tops sharing exactly one bare contact at $z$. Section 6 also gives a simultaneous hit test on the fixed core of 66, including a necessary condition on every vertex of a minimum residual row. Neither test assumes an upper bound on the opposite side.

## 1. Domain and inputs

Use a least failing cap $C$ for finite simple $K_4$-free graphs with $S(G)\le C$, at order $M(C)+1$, where $M(r)=R(3,r+1)-1$. A safe set avoids triangles and bare edges (edges in no triangle). Other edges are marked. For ambient rank use markings of the stated host even outside the selection. Recompute marks in every constructed host. Intrinsic safety on an induced restriction implies ambient safety. Choose fewest marked edges at this cap and order, then most bare edges in a tie. We never use minimum bare count, a signing deletion, a separator or a prescribed graph supplied by induction.

Use the exact configuration and results of [66 §§1–6][66], [53 §§1–6][53] and [AC §§1–6][ac]. The only neighbours of $s$ are its bare contact $b$ and the six marked labels inducing $012340$, $05$, and $25$ exactly at $I=1$. At $I=1$ the only witness of $25$ is $s$. At $I=0$ the weak edge is $s5$. In particular $b$ misses all six labels. Put
$$
 p=C-1,\quad P=V(G)-N_G[s],\quad H=G[P\cup\{1,4,5\}],\quad
 R_i=N_G(i)\cap V(H),\quad Z=R_2\cap R_3=\{z\},
$$
$$
 A_i=R_i-Z,\quad A=A_2\cup A_3,\quad R=A+z,\quad
 X_i=N_H(z)\cap A_i,\quad X=X_2\cup X_3 .
$$
Use $i,j$ in either order on $2,3$. Assume $A_2,A_3$ anticomplete. The mates are $d_2=1,d_3=4$. Put $B_i$ equal to the bare contacts of $i$ in $H$, and $E_i=B_i$ with $5$ adjoined **only** for $i=2,I=1$. These points are isolated in $H[R]$. Write $m(v)$ for marked degree and $k_i$ for the number of marked neighbours of $i$ in $P$. The sets $X_i$ are nonempty, $X$ is independent, and $z$ misses the mates and, when $I=1$, also $5$. Both exclusive graphs cannot be bipartite.

By the cited inputs $\Delta(C)=4$, $|H|=M(p)$, $p\ge7$, and $\Delta(p)\ge4$. Every ambient-safe set in $H$ can take $s$. Smaller-cap comparison supplies a safe $(p+1)$-set in every constructed $K_4$-free graph of order $M(p)+1$, and an intrinsic $p$-set in $H$ after any three deletions. A top below on an old domain has size $p$ unless specified. A site on an old graph is a new vertex with the stated old neighbourhood (row). A selected site cannot supply a triangle witness for a selected old edge. All unlisted site edges are absent.

## 2. The two deletions and their separation

Here $m(z)=7$ with old link $x,c,y,d,e,x$ in $H$ up to isolates, $X_2=\{x\}, X_3=\{y\}$. Let $B$ denote the bare contacts of $z$ in $H$. Freeze the marks of $K=H+a$, row $R$ at $a$, on the old domain $V(H)$. Its rank is $p$. Every promoted old edge was marked in $G$. As in AC §1 a forced $(p+1)$-set in $K$ is $O+a$ with $O$ intrinsic in $H$, containing $1,4,z$, omitting $x,y$ and also $5$ at $I=1$. Indeed its trace admits either inner label, so each mate must block the addition of $s$, and $z$ must block the double return. Write $L_0=O-z$.

For clarity, reconstruct [66 §5][66] on $W$. Add adjacent sites with rows $A$ and $B+\{c,d\}$, then repeat with $B+\{c,e\}$. They are disjoint and the second row is independent. An overrun uses exactly one site. The first would allow both $2,3$ on its trace, impossible. The second gives a top in the old domain of $K-z$ avoiding its row. It must contain a link edge at $z$ or it could take $z$ in the frozen domain. Thus we obtain
$$
 T_x=U_x+x+e,\qquad T_y=U_y+y+d
$$
with sole blockers $xe,yd$, respectively. Those edges are marked in $W$ since $a$ misses their outside ends. In general other selected edges can use $a$. In the same frozen domain $T_x+z,T_y+z$ violate just $zxe,zyd$ respectively. In particular erasing only $zx$ or only $zy$ in $K$ actually gives the corresponding old overrun. The spoke to $e$ retains witness $d$, or the spoke to $d$ retains witness $e$. The other selected old edges were already witnessed without $z$.

The opposite requirements of the two rows can also be stated without the auxiliary minimization of 66 §4. Assign each of $x,y$ to deletion at one of the two sites of rows $A,N_H(z)$ on $W$. On red (row $A$) designate one $A$-edge in each intrinsic $H$-top on $W$ missing the original isolates of $K$'s row. On blue designate one link edge per old top of $K-z$ avoiding $B$. Such edges exist by the two returns above. Propagate deletion across designated edges to retention, and retention across all row edges to deletion. Both propagations cannot be consistent. Otherwise erase the deleted contacts and join the sites. Every retained-by-propagation contact is bare, the site edge is bare, and the remaining old marks are a subset of the frozen ones. A red overrun has its trace intrinsic in $H$ (only blue can help it), and a blue overrun has a trace safe in $K-z$. Each designated edge is either still a triangle with the selected site or hits a bare retained contact. Initial deletions at $x,y$ do not erase any required original isolate. In particular the independent blue choices $\{x,d\},\{y,e\},\{x,y\}$ with $B$ leave respectively $cy,cx,de$ or a red collision, now using just intrinsic $W$ tops for red. No simultaneous choice of witnesses on different edited domains is presumed.

### A common deletion test

For either $T_q=U_q+q+v$ let $q'$ be the opposite contact, and $D_q=\{z,q,v\}$. In the frozen domain $U_q$ takes any two points of $D_q$. If an outsider $f$ extends $U_q$, it sees exactly two of the triangle. Otherwise it could join the two it misses or make a $K_4$. For each of its two neighbours it must form a triangle with a point of $U_q$, by also adding the missed vertex. Both spokes are marked and there is no other possible conflict. Two outsiders missing the same point cannot exist, since they would be nonadjacent as common neighbours of an edge and could join $U_q$ with the missed point.

**If $q'\notin U_q$, no such outsider can see $z$.** Indeed a witness in $U_q$ to its conflict with $z$ would have to be on the pentagon. The only possible remaining pentagon point of $U_q$ is $q'$. It follows that any top avoiding $z,q$ must lose a point of $U_q$ in this case. If it kept $U_q$, the two additions could be neither two outsiders missing $z$ nor $v$ with an outsider conflicting with $v$.

* Every intrinsic top of $H-\{z,x,y\}$ loses a point of **each** $U_q$, since in the other case the deleted $q'$ itself belongs to $U_q$.
* If $O$ contains $U_q$, then $q'\notin U_q$, so **all** intrinsic tops of $H-D_q$ lose at least one point of $U_q$, dropping at least three points of $T_q+z$. Conversely any top of that deletion retaining $U_q$ forces $q'$ in the body and hence $O$ loses it. In that short case the only possible outsider seeing $z$ and $q$ is $c$, and the one seeing $z$ and $v$ is the opposite outside endpoint ($d$ for $q=x$, $e$ for $q=y$). At least one occurs.

If both bodies lie in $O$, then $O-z$ avoids the whole pentagon. Indeed each body then misses it, and the sole addition to each body must be its $v$ or an outsider missing $z$. The possible $v$'s are different. Thus both additions must be outsiders, with the conflicts just proved.

There is a matching path, with a precise limitation. Compare any two frozen maxima by joining their differences across bare pairs and edges of triangles in their union. Every subset of the first difference can replace all its conflict neighbours in the second maximum, since every new conflict meets both differences. The rank gives Hall's inequalities and hence a perfect matching. Put $L_q=U_q+v$. For any top $Q$ missing $z,q$, match $Q-L_q$ to each of $(L_q-Q)+z$ and $(L_q-Q)+q$ using the maxima $L_q+z,L_q+q$. In the two-coloured multigraph only $z,q$ have degree one and the other vertices have one edge of each colour. Following the path from $z$ therefore ends at $q$. This applies twice to the **same** top deleting $z,x,y$. It does not turn intermediate sets into maxima.

## 3. Returning three labels after dropping one point

Here is a useful form of the opposite requirements for arbitrary singleton links. Suppose an independent row $D_i\subseteq A_i-X_i$ contains $d_i,E_i$ (meaning $d_i$ and every point of $E_i$). Suppose the only edge left in $A_i-D_i$ is $q_i r_i$ with $q_i\in X_i$, $r_i\notin X_i$. For the next return assume a trace missing $D_i$ and containing that edge contains **no other point** of $X_i$.

If an ambient $W$-top $T$ misses $D_i$, it contains $q_i r_i$ or it could take $s,i$. When it has no other $X_i$, the set $T-q_i$ must already block $z$. Otherwise $T-q_i+s+i+z$ works. In particular in the seven-point pentagon, with such a row at each side, **every** $T_x$ hits $D_2$ and every $T_y$ hits $D_3$, since deleting the corresponding contact removes the sole blocker. The same hitting rule holds with any independent $D_i$ containing the mate and $E_i$ and covering all edges off the single contact, without uniqueness of the leftover edge.

### One graph forcing the opposite trace

Take the following two small patterns.

* At five with $X_i=\{q_i\}$ and $H[A_i]$ nonbipartite, the nonisolates are a pentagon on all five possible points by triangle-freeness. Remove $q_i$. Use as $D_i$ the shore of the resulting four-point path containing $d_i$, together with all isolates. Exactly one edge $q_i r_i$ survives. The mate sees at least one of $q_i,r_i$. Write the path $a,l,n,t$ with ends adjacent to $q_i$. For the shore $a,n$, the survivor is $q_i t$ and $a$ sees $q_i$, $n$ sees $t$. For $l,t$ reverse the path.
* At four use [66 §6][66]. The marked path in $P$ is $r,z,u,w$ and $V_i$ induces $r,d_i,w,u$. Here $X_i=\{r,u\}$, $D_i$ is $d_i$ and the isolates, and $q_i r_i=uw$. The mate sees $w$. The second contact $r$ might still occur, so do not apply the three-label return above without checking it.

Install adjacent sites on $W$ with rows
$$
                    D_2\cup D_3,\qquad N_H(z).
$$
These are disjoint, the first independent and the second triangle-free. The site edge is bare. Old traces lift to $H$. The second site cannot give an overrun since it returns $z$ in $H$. Therefore the first gives **one intrinsic $H$-top** on $W$ avoiding both rows $D_i$ and containing the four points $q_2,r_2,q_3,r_3$. It may use $z$ as a witness. In the seven-point pentagon this top meets $B$, contains $c$, or contains both $d,e$. Indeed after excluding $B,c$, the individual returns after dropping $x$ and $y$ force $d$ and $e$ respectively. This gives simultaneous hits of $B+\{c,d\}$ and $B+\{c,e\}$, precisely the sets missed separately in §2.

**Old edges may change.** Each of the pairs
$$
                    q_2 r_3,\quad r_2 q_3,\quad r_2 r_3                 \tag{1}
$$
has a common neighbour in $W-A$. Otherwise add the missing pair to $W$ before the same construction. It remains bare, since neither row sees both ends. The rows induce exactly the same graphs as before. The new prohibition preserves every old trace implication and kills the forced set. Anticompleteness puts any old common neighbour outside $A$.

There is a stronger two-edge check. For either $i$, try adding **both** edges from $r_j$ to $q_i,r_i$. For at least one of the two pairs the common neighbourhood in $W$ contains an edge or a spoke to it is bare in $G$, **or** there is an old common neighbour of the three points in $W$. Otherwise the two new edges create no $K_4$ (check one new edge, then both), the rows are unchanged internally, and no original ambient bare edge is promoted. For the second-site return here use ambient safety in $G$ and add $s,z$, since an old edge marked in $G$ could have been bare in $H$. All original bare $z$-contacts in $W$ stay isolated in its row and the old link is tested. The forced four points now contain a triangle, impossible. Both constructions leave the placement of $25$ unchanged in the return tests.

**Several possible neighbours.** In the seven-point pentagon, allow arbitrary $k_i$ and take independent $D_i$ as above covering every edge off $q_i$ on its side, with $q_2=x,q_3=y$. There may be many edges left through $q_i$. For each $i$ add all missing pairs from $q_j$ to
$$
       \{r\in A_i-D_i:r\sim q_i,\quad N_W(r)\cap N_W(q_j)=\varnothing\}.
$$
These two stars are vertex-disjoint. Their leaves on each side are independent by triangle-freeness in $A_i$. Thus all added edges remain bare, including after the two sites are added. The same argument forces **one** intrinsic $H$-top containing $x,y$ and a selected neighbour on each side. Every such selected neighbour now has a common contact in $W-A$ with the opposite $q_j$. The top still hits $B+\{c,d\}$ and $B+\{c,e\}$, since dropping $q_i$ clears its entire side of blocking edges. This supplies a simultaneous test even when the counts exceed five. If no such independent $D_i$ exists the test for that pair of rows makes no assertion.

### At least two common exterior contacts

Apply the mate test of [AC §5][ac] to $1,4$ in $K$. For completeness their common neighbourhood in $H$ misses $R$ and lies in $W-A$. Unless it contains an edge or a spoke to it is bare in $G$, add $14$ to $K$. The common neighbourhood including $a$ is independent, so no $K_4$ occurs. No old bare edge of $G$ gets promoted. The site spokes to the mates were already marked. An old overrun could take $s$ in $G$, and a site overrun still admits either inner label on its trace and therefore needs both mates. This last possibility is killed by the new triangle.

Return to the two small patterns. Call a point of $W-A$ mixed if it sees $V_2,V_3$ both. If there were only one, the first two pairs of (1) would force it to see all four points. The mate test forces that same point to see both mates with a bare spoke. But each mate sees an endpoint on its own side, so both spokes are marked. Thus there are **at least two distinct mixed points**. This uses actual returns and edge insertions even when the original diameter-two test could have used $0,b$ or $s$.

## 4. Forcing the witnesses to survive together

Call a partial signing admissible if every triangle touching a signed edge has both signs. We sign marked edges only unless explicitly lifting a column. To erase one sign, keep all other edges. Every retained signed edge becomes bare, every lost triangle has such a payment, and previously bare edges persist. Thus intrinsic safe sets lift. This is the elementary erasure argument of [37][37] and [Six §5][six].

### Two sites on a one-point deletion

Suppose side $i$ is one of §3's patterns. Its link on $R_i$ is a pentagon $C_i$ possibly with a leaf and isolates. At five the cycle is $V_i$ with $z$ a leaf on $q_i$. At four it is $d_i,r,z,u,w,d_i$. Delete a point $t$ of the other side such that $H[R_j-t]$ has an independent vertex cover containing $d_j,E_j$ and omitting $z$. Use the following choices.

* If the opposite side has five, take $t=q_j$ on the five side. The remaining pentagon path has its mate shore, and $z$ is isolated on that side.
* To test the five against the four, delete $r$ on the four side. Its path $d_j,w,u,z$ has shore $d_j,u$. In each case include $E_j$.

**Every edge $f$ of $C_i$ is marked in $H-t$ and no admissible partial signing there touches it.** Take the $d_i$-shore of the path $C_i-f$ and include $E_i$. At five also include $z$ if $q_i$ is outside this shore. For the two ends of $f$ there are just two options, both in the shore or both out. If $f$ is bare in $H-t$ erase it in the first case and leave it bare in the second. It is marked in $G$ via $i$ and its erasure loses no triangle. If there is a signing touching $f$, orient it to erase $f$ in the first case and retain it bare in the second, applying the erasure rule above.

Install the two indicated covers as rows of adjacent sites over the edited $H-t$. They are independent and disjoint, since only $z$ could be common and the opposite row omits it. Every old trace is ambient-safe in $G$. The preserved bare pairs and triple payments certify this even when old edges changed. For a selected site every original link edge on the remaining domain hits its row or is the retained bare $f$. Each singleton therefore returns its own label and $s$, using the omitted mates on the corresponding side and the exclusion of $5$ when required. This gives cap $p$ at order $M(p)+1$, impossible.

Remove the support of a largest admissible partial signing from the marked columns. Keep all remaining columns and the triangles wholly on them. There is no nonempty admissible signing there, since it could be appended. In particular no isolated column remains. All protected edges stay **together**. This argument gives no lower bound of two witnesses per remaining edge.

At seven with two fives, any signing of $W-q_j$ lifts over $z$ to $H-q_j$ by alternating spokes along the remaining path, ignoring isolates. Thus all five edges of $V_i$ are protected together in $W-q_j$. Already the preceding $H-q_j$ result gives markedness in $W-q_j$, since $z$ sees only one cycle point on that side. In particular the old markings of $K-z$ on $W$ agree with those of $W$ itself. Both sole blockers of §2 are now intrinsic $W$ tops.

### Simultaneous deletion of a shared witness

Write $F=W-A$. Every edge of either $H[V_i]$ has a witness in $F$ by the two-site proof. Indeed $z$ sees no such edge, the cycles and path are triangle-free, the sides anticomplete and the other points isolated within $A$. At five call a cycle edge exposed if the $d_i$-shore after cutting it contains $q_i$. At least one is exposed. If $d_i,q_i$ are adjacent, cut their edge. Otherwise retain the two-edge route between them by cutting the other route.

**No point $t\in F$ can be the unique witness in $F$ of both an exposed five-side edge and any opposite edge.** In $H-t$ the two edges are now bare. Cut the two pentagons at those edges, taking the mate shore on each. On the exposed side $q_i$ covers the leaf edge to $z$, so $z$ is not needed there. The opposite side may use $z$ undisturbed. Include the $E$ sets. Erase each of the two bare edges if its endpoints belong to its shore and otherwise leave it bare. The two independent rows are disjoint and the same two-site proof gives the order contradiction. This is an old-edge modification with both returns checked after the *same* vertex deletion.

### Counting repeated contacts

Let $a_i(t)=|N_W(t)\cap V_i|$, $R_i^*=\sum_{t\in F}(a_i(t)-1)_+$, and let $m_*$ count the mixed points. Then
$$
 \operatorname{rep}(V_2\cup V_3)=R_2^*+R_3^*+m_*,\qquad m_*\ge2.
$$
Write $e_i$ for the total number of incidences of points of $F$ with edges they witness in $H[V_i]$. At four, $R_i^*\ge e_i\ge3$, since a path induces forests. At five, $5R_i^*\ge4e_i\ge20$, since only the full pentagon can contribute more edges than repeats. In particular if $R_i^*=4$ then **one** point $\mu$ sees the whole pentagon and all other points see at most one vertex each. Every edge of this pentagon has sole witness $\mu$ in $F$.

Suppose the sum were the preliminary lower bound $10$ for two fives or $9$ for four and five. Use a five as side $i$. By the simultaneous deletion test every edge on side $j$ has a witness other than $\mu$. Those witnesses alone already cost the lower bound on $R_j^*$, so $\mu$ sees at most one point of $V_j$.

There must now be at least **three** mixed points. If $\mu$ is not mixed, each mixed point sees at most one point of $V_i$, and the two cross pairs $q_i r_j,r_i q_j$ and the mate pair require three distinct points. If $\mu$ is mixed and sees just $d_j$ there, neither cross pair can use it and the other points see at most one point of $V_i$ each. If it sees another single point, a different mixed point must see both mates. This second point sees only $d_i$ on side $i$. The two cross pairs cannot both use $\mu$, since their side-$j$ ends differ. This proves the strict improvement to **11 and 10**.

More generally let $s_i$ be the number of edges on side $i$ with a single witness in $F$. For two fives the bound is at least
$$
 \max\left(11,\ 2+\sum_{i=2,3}\left\lceil{4(10-s_i)\over5}\right\rceil\right).
$$
For a four and a five it is at least
$$
 \max\left(10,\ 2+6-s_i+\left\lceil{4(10-s_j)\over5}\right\rceil\right)
$$
with $i$ the four. Thus 18 and 16 are the **conditional** bounds with no single witnesses. The one-point argument is essential at the other extreme.

### The eight-neighbour pentagon

With four and five and $m(z)=8$, [66 §6][66] gives $X_j=\{h\}$ and the $z$-link in $H-h$ is the pentagon $r,c,u,d,e,r$ up to isolates. In $W-h$ all eight edges
$$
                 d_i r,\ d_i w,\ wu,\ rc,\ cu,\ ud,\ de,\ er
$$
are marked and protected together. Indeed the first three remain marked without $z$. If a $z$-rim edge is bare in $W-h$, freely give it a sign there. Any admissible signing touching a rim edge extends across $z$ by alternating all spokes along the path omitting one signed edge, both ends opposite its sign. This would sign $zr$ in $H-h$, already forbidden. If no rim edge is signed the spokes can be blank, so a signing of any of the first three also cannot work. Take a maximum support as above.

There are intrinsic sole blockers $cu$ and $er$ on this very $W-h$. Install three sites on that domain. In both tests the $i$ row is $E_i+\{d_i,u\}$. Write $J$ for the $d_j$-shore of $V_j-h$ together with $E_j$, and $B'$ for the isolates in the remaining $z$-link.

| Site path | $j$ row | $z$ row | Only possible failure |
|---|---|---|---|
| $i,j,z$ | $J$ | $B'+\{r,d\}$ | $cu$ |
| $j,i,z$ | $J+r$ | $B'+\{c,d\}$ | $er$ |

The rows are independent, adjacent sites have disjoint rows and all new edges are bare. Each inner site permits its label and $s$. The $z$ site permits $z,s$ unless the indicated edge occurs. The two leaves together, in the absence of this failure, also permit their two labels with $s$. In the first line $r,u$ are excluded between them, in the second $h$ was deleted. In the failure the other leaf is excluded by $u$ or $r$ respectively. Thus a forced $(p+1)$-set uses just the $z$ site and an intrinsic $W-h$ top containing the indicated edge, with all other link edges hit. No claim about a sole $ud$ trace is needed.

## 5. Changing both opposite rows at full order

This part works at every $m(z)$ for the singleton of §1. Put
$$
 F_0=G-\{s,2,3,z\},\qquad Z_0=N_G(z)\cap V(F_0).
$$
Here $0,b$ are in the core. For each $i$ choose **any** independent $L_i\subseteq A_i-X_i$ containing $d_i$ and $E_i$. The minimum choices work, since a mate misses the isolates. Use the following four rows over $F_0$.
$$
 \sigma:\{0,b\},\qquad \delta_i:A_i\cup L_j,\qquad \zeta:Z_0 .
$$
Use just the site edges $\sigma\delta_i,\zeta\delta_i$ for both $i$. In particular the two inner sites are nonadjacent. The two edges at $\sigma$ are bare, and $\zeta\delta_i$ has common row exactly $X_i$. All rows are triangle-free, common rows on adjacent sites independent, and there is no site triangle. No old bare edge of $G$ is promoted. The opposite additions $L_j$ are isolates at $\delta_i$, even after the site joins.

The removed marked edges number $6+m(z)+1+k_2+k_3+I$, counting $23$ once, $25$ in its actual position and the two mate spokes together with the $k_i-1$ remaining exterior spokes on each side. New marks number at most $k_2+k_3+(m(z)-2)+2$. The $I=1$ contact $25$ has no new witness. Hence a safe $(C+1)$-set is forced by marked minimality.

The old trace is ambient-safe. A selection using $\sigma$ can return $s$ and, if needed, $z$, since $0,b$ and both inner sites are absent. Individually each other site returns its old label. The two inner sites return $2,3$ together because their common contacts $s,z$ are absent. An inner site with $\zeta$ returns $i,z$ together because every point of $X_i$ is excluded by a triangle. Thus the only overrun selects $\delta_2,\delta_3,\zeta$ together. Its old trace $L$ satisfies
$$
 |L|=C-2,\qquad L\cap(X\cup L_2\cup L_3)=\varnothing,\qquad
 L+\{2,3,z\}\text{ has only the violation }23z .
$$
The trace is intrinsic in $F_0$, since the only unselected site is independent on its row. **Every** pair from $2,3,z$ gives an ambient maximum with $L$. In particular $L$ alone blocks each missing mate $d_i$ by comparison with $L+j+z$. When $I=1$ it also blocks $5$ by using $L+3+z$.

Now try $L+i+z+s$. Both mates are absent, and so is $5$ at $I=1$. Consequently $L$ contains $b$, or $I=0$ and $0,5$ both occur. In the former case $bz$ cannot be bare. At seven and in the indicated eight-neighbour configuration $bz$ is then absent, since all marks at $z$ are accounted for. For $I=0$ one can also force the first alternative if $5$ can be added as an isolate to one inner row, missing $Z_0$ and with no neighbour in that row. This adds no marks or site intersections.

Compare $L$ with $L_0=O-z$ from §2 (the same original common top exists by AC at arbitrary $m(z)$). Both admit each pair of the triple. If $b\in L$, it is blocked by $L_0$ alone since $L_0+2+3$ is maximum and $b$ misses both labels. It misses $1,4$ as well. Some point in $L_0-L$ other than the two mates is therefore necessary, or the conflict would survive inside $L$. Thus $|L_0-L|=|L-L_0|\ge3$. This compares actual private bodies in $G$ without requiring one-point swaps.

## 6. The tree and a simultaneous hit

At seven in the tree use [66 §3][66] with $X_i=\{x,u\}$ and $X_j=\{h\}$. In $H$ the nonisolated link at $z$ is $x-v-t-u$ with $h$ attached to $v$. Write $B$ for the isolates of this link.

**Shared bare contact.** Over $W$ use adjacent sites on $\{x,h,t\}$ and $\{u,v\}$, distributing $B$ arbitrarily between the two. The rows are independent and disjoint. Thus one site gives an intrinsic $W$ top avoiding its row. Consider for each shore all intrinsic $W$ tops missing the shore, and take their intersections with $B$. Every such trace is nonempty, or $z$ would return. Neither family is empty by putting all of $B$ on the other shore. Choose an inclusion-minimal transversal $S\subseteq B$ of the first family and put $S$ on that shore. Some second trace is contained in $S$. For each of its points there is a first trace meeting $S$ just there. The corresponding tops share exactly that one contact **in $B$**. This applies to any bipartite old link on $H$ and in particular excludes $B=\varnothing$ independently of the size of $A_j$.

**Fixed core.** Retain $F'=G-\{s,i,z\}$, the fixed first row $\{0,b,j\}$ and the fixed third row $Q=\{j,u,v\}$ together with all $G$-bare neighbours of $z$. The middle row is $L'_i\cup D$, where $L'_i$ contains the nonbipartite components of $H[A_i]$, its isolates and a chosen shore in every other component. Only the first and middle sites are joined. Write $h_i$ for the number of points in those nonbipartite components. By 66 the middle site can spend
$$
                   b_* =14+I+k_i-h_i
$$
nonisolates in $D\subseteq A_j$. For every such choice there is a forced set of size $C+1$ selecting just the middle and third sites in addition to its old trace $T$. This uses the bare-count optimization in the tie. With all $A_j$ isolates in $D$, $T$ is intrinsic in $F'$, has size $p$, misses $Q$, contains $x$, and $T+i+z$ is private at $izx$. It blocks $j$ by an edge internal to $A_j$. Also $T+z$ is maximum, so $T$ contains $b$ or $0$ together with at least one of $1,4,5$ in the latter alternative.

Freeze the trace list $\mathcal L$ at $D$ equal to all $A_j$ isolates. Enlarging $D$ simply stops a trace if it hits an isolate of $H[D]$ or contains both ends of an edge of $H[D]$. Indeed both sites are selected, so cannot witness a selected old edge. Neither change of row can introduce new old traces. Anticompleteness and the listed site edge make the test exact.

Here is a simultaneous test using only this list, valid on arbitrarily large sides. Choose a stopping $D$ minimizing the number of nonisolates while retaining all original isolates. Such a $D$ exists since $A_j$ works. Put $P_0$ equal to its isolates and $U=D-P_0$. Restrict to traces avoiding $P_0$. Every one contains a $U$-edge and $|U|\ge b_*+1$.

* For **each** $a\in U$ some residual trace has all its $U$-edges in a nonempty star centred at $a$. Each selected neighbour in that star has degree at least two in $H[U]$. Indeed removing $a$ strictly lowers cost, so a trace survives and misses every newly isolated point.
* For **every nonempty independent** $S\subseteq U$ some residual trace misses $S$ and all its $U$-edges meet $N_U(S)$. Replace $U$ by $S\cup(U-N_U[S])$. This makes $S$ isolated and strictly lowers cost. In particular there is no bipartite component in $H[U]$, since one whole shore could be retained at zero cost in place of that component, still hitting all its edges.
* A convenient sufficient exclusion is to designate one $A_j$-edge on each initial trace, with union of edges $E$. Find an independent $P'$ containing the original isolates such that $N_E(N_{A_j}(P'))\subseteq P'$ and $A_j-N_{A_j}[P']$ induces at most $b_*$ nonisolates. Use $P'$ and this remainder as $D$. Every designated edge either hits an isolated point of $P'$ or survives inside the remainder. Thus even if the full nonbipartite part is large the smaller simultaneous hit suffices.

These are necessary conditions and a sufficient test. There is no bound here on the minimum stopping cost from above in general.

## 7. Handoff to 94 and verification

**Comparison consequence.** At seven both sides are nonbipartite with $k_i\ge5$ by AC §6. Thus in the pentagonal link either $k_2+k_3\ge11$ or the two pentagons must pay at least 11 repeats in $W-A$, with the more precise single-witness bound of §4. At eight with a four and a five the corresponding threshold is 10. A violation excludes that configuration in the specified minimizer by smaller-cap comparison or marked descent. The arguments do not exclude every minimizer or prove the general order comparison.

**First unresolved implication.** In the seven-point pentagon it is still open whether the opposite requirements can coexist. Even at two fives one must rule out two intrinsic $W$ sole blockers meeting their respective mate shores, the common $O$ and the simultaneous trace of §3 missing both shores, with the repetitions paid in $W-A$. Try the one-point deletion of §4 on a shared witness of two edges neither of whose mate shores covers its own contact. Then both shores can request $z$, and the disjoint-row proof needs an additional change. At four and five the eight protected edges need not themselves admit any nonempty partial signing. At arbitrary $m(z)$ retain §5, the conditional row tests, the four-and-five bound when $X_j$ is a singleton and the bipartite-link test if applicable. The tree criterion in §6 still needs a stopping set within budget. There is no assumption of connectivity by individual swaps.

**Interface for Lean.** Enumerate $F=W-A$ without duplicates. For each point record membership of its neighbours in two masks, the four-point path in order with last bit false or a five-cycle in cyclic order on the left, and a five-cycle on the right. The two predicates in `Cross` mean seeing both ends of the first and second pairs of (1). The mate alternative comes from §3. For `Extra` take witnesses for those two pairs and the mate pair. The three pairs have different endpoints on each side. If two witnesses coincide this point has at least two contacts on each side. If it sees the whole right cycle at total right cost at most four, it alone accounts for all right-edge witnesses. The joint deletion then supplies the full left edge count away from it. This proves the interface inputs on paper.

[Contacts81.lean](Contacts81.lean) proves the resulting list inequalities in namespace `Erdos151.Weak81`. Theorems `eleven` and `ten` take the above inputs and total edge incidences at least $(5,5)$ or $(3,5)$. Theorems `eighteen` and `sixteen` use the stronger incidence hypotheses $(10,10)$ or $(6,10)$ and do not need the extra deletion input. The graph-to-mask reductions, graph constructions and exchange arguments are paper proofs. All four reports list only `propext`, `Classical.choice`, `Quot.sound`.

**Finite controls.** [control.py](control.py) uses exhaustive shore choices for four mate placements and twenty cuts, 16 path masks, 32 cycle masks and seven labelled link tests. The checks are local regressions. The path and cycle bounds also follow from the forest argument and Lean case proof. The sole edges and surviving shores follow by reading the displayed paths. No computational nonexistence claim, solver premise or new order endpoint is used.

**Provenance.** The refreshed synthesis [77][77] was exactly `2769369847204c86047042aa5c5c99864268f210`, also the isolated checkout base. No later source changes were observed on refresh. The destination branch was absent. Earlier readings were fetched separately from the pinned commits below and checked against their Git blob IDs, without an overlay in the checkout. Read [77's bridge][bridge] with its [verification scope][checks]. See [37][37], [Six][six], [53][53], [AC][ac] and [66][66] for the earlier arguments.

From the root of the published checkout use Python 3 and Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6). The build writes only to a fresh temporary directory.

~~~bash
set -eu
base=2769369847204c86047042aa5c5c99864268f210
git fetch --no-tags origin research/rr-81-weak
head=$(git rev-parse FETCH_HEAD)
test "$(git show -s --format=%P "$head")" = "$base"
git diff --check "$base" "$head"
git diff --name-status "$base" "$head"
git diff "$base" "$head"
cd RamseyRelative/Parallel/81-weak
python3 -B control.py
out=$(mktemp -d)
lean -o "$out/Contacts81.olean" Contacts81.lean
LEAN_PATH="$out" leanchecker Contacts81
~~~

[77]: https://github.com/Drefetr/open-math-agents/blob/2769369847204c86047042aa5c5c99864268f210/RamseyRelative/Parallel/77-synthesis/README.md
[bridge]: https://github.com/Drefetr/open-math-agents/blob/2769369847204c86047042aa5c5c99864268f210/RamseyRelative/Parallel/77-synthesis/Bridge.md
[checks]: https://github.com/Drefetr/open-math-agents/blob/2769369847204c86047042aa5c5c99864268f210/RamseyRelative/Parallel/77-synthesis/Checks.md
[37]: https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/README.md
[six]: https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Six.md
[53]: https://github.com/Drefetr/open-math-agents/blob/176b440492bf636b326342530ad6ea2185683225/RamseyRelative/Parallel/53-weak/README.md
[ac]: https://github.com/Drefetr/open-math-agents/blob/176b440492bf636b326342530ad6ea2185683225/RamseyRelative/Parallel/53-weak/Anticomplete.md
[66]: https://github.com/Drefetr/open-math-agents/blob/2b26c97394176943d1d152a1b9890956731a4cfe/RamseyRelative/Parallel/66-weak/README.md
