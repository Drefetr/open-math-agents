# 66 · Two returns at a weak triangle

**Partial exclusion, on paper.** Use the unrestricted first failure, with the optimizations below. The two exclusive neighbourhoods are anticomplete. For a single common neighbour $z$ the following are necessary.

* **At most one exclusive graph is bipartite.** In particular $k_2=k_3=4$ is impossible at **every** marked degree of $z$. A bipartite side needs a genuine bare contact, even on the side of a weak $25$. Two maxima share such a contact across a change of rows (§2).
* **At $m(z)=7$** the old link at $z$, ignoring isolates, is either a pentagon or a tree. In the tree case write $i$ for the side with two contacts at $z$, $j$ for the side with one. The nonbipartite components of $H[A_j]$ alone have at least **$15+I$ vertices**, so $k_j\ge15+I$. The proof gives a family of private witnesses for one fixed triangle, even after paying for any $14+I$ marked spokes on side $j$ (§3). In the pentagon case two prescribed edges must each be the sole link obstruction on a realised top (§§4–5).
* **At $k_i=4$** the opposite side has $k_j\ge5$. If $k_j=5$ and $z$ has just one contact on side $j$, deleting that contact must leave an odd cycle in the link component specified in §6. With $k_i=4,k_j=5,m(z)=8$ this forces a pentagon through both contacts of side $i$. Section 6 also forces individual loops using intrinsic tops without the extra site as witness.

The argument in §4 places the two walks and the deletion maxima in a common domain. In the tree, a short exchange supplies both odd steps of a blue walk on one common body. Otherwise every top for the specified deletion needs a larger exchange. Section 7 gives a separate test for arbitrary common sets. **I have not excluded all singleton configurations.**

## 1. Setting and inputs

Write $M(q)=R(3,q+1)-1$. Edges in triangles are marked, edges in none are bare. A safe set avoids triangles and bare edges. Assume the least failing cap $C$ for finite simple $K_4$-free hosts, order $n=M(C)+1$, fewest marked edges, then most bare edges among those tied. All graphs used for order comparison have their own intrinsic marks. When a domain in a fixed graph is specified, witnesses may be outside that domain. Intrinsic safety passes up an induced inclusion. We use smaller-cap comparison only for order and assume no signing deletion.

Use [53 §§1–2,5–6](https://github.com/Drefetr/open-math-agents/blob/176b440492bf636b326342530ad6ea2185683225/RamseyRelative/Parallel/53-weak/README.md) and [53, Anticomplete §§1–6](https://github.com/Drefetr/open-math-agents/blob/176b440492bf636b326342530ad6ea2185683225/RamseyRelative/Parallel/53-weak/Anticomplete.md), abbreviated AC. The vertex $s$ has one bare neighbour $b$ and six marked neighbours inducing $012340$ and $05$, with $25$ added just when $I=1$. At $I=1$ the sole triangle on $25$ is $s25$. At $I=0$ the weak edge is $s5$. In particular $b$ misses all six labels. Write
$$
 p=C-1,\quad P=V(G)\setminus N_G[s],\qquad H=G[P\cup\{1,4,5\}],
 \qquad R_i=N_G(i)\cap V(H)
$$
for $i=2,3$. Put $Z=R_2\cap R_3$, $A_i=R_i\setminus Z$, $A=A_2\cup A_3$, $R=A\cup Z$. Assume $A_2,A_3$ anticomplete. The outer mates are $d_2=1,d_3=4$. Write $m(v)$ for marked degree. Let $F_i$ be the marked neighbours of $i$ in $P$, $k_i=|F_i|$, and $B_i$ its bare neighbours in $H$. We use $i,j$ in either order on $\{2,3\}$, always retaining the actual position of $25$.

The inputs give $C\ge8$, $|H|=M(p)$ and $M(C)-M(p)=4$. Every ambient-safe subset of $H$ can take $s$ in $G$. Every $K_4$-free graph of order $M(p)+1$ has a safe $(p+1)$-set, and order $M(p)$ guarantees an intrinsic $p$-set even after any three deletions, since $M(p)-M(p-1)\ge4$. See [48 §6](../48-synthesis/Bridge.md) and [60 §§1–2](../60-synthesis/Bridge.md). Call a safe $p$-set a top on the smaller domain.

Until §7 let $Z=\{z\}$, $W=H-z$ and $X_i=N_H(z)\cap A_i$. The only common neighbours of $2,3$ in $G$ are $s,z$. By AC, $z$ misses $1,4$ and also $5$ when $I=1$. Both $X_i$ are nonempty and $X_2\cup X_3$ is independent. In particular $z\in F_i$ and the nonisolated vertices of $H[A_i]$ are among $\{d_i\}\cup(F_i-\{z\})$. Every $B_i$ contact is isolated in $H[R]$, as is $5$ when $I=1$. Edges within $A_i$ have an original witness $i$.

A site with row $L$ is a new vertex adjacent to precisely $L$ on the old domain. Unless specified, sites are nonadjacent. A triangle-free row creates no $K_4$ on its own. A selected site cannot witness an edge between two selected old points. An unselected site can do so, a distinction used below.

## 2. Two disjoint rows after deleting $z$

Suppose $H[A_i]$ is bipartite. Partition the nonisolates into shores $L,N$ with $d_i$ on $L$ if nonisolated. Put all isolates except $B_i$ on $L$ as well. In particular $5$ goes there when $i=2,I=1$. For any partition $B_i=B_L\sqcup B_N$, put two adjacent sites on $W$ with rows
$$
 L\cup B_L,\qquad N\cup A_j\cup B_N .
$$
Call them $l,r$. Their edge is bare. The first row is independent, the second is triangle-free, and all edges it can promote were marked in $G$. Thus old traces are ambient-safe and can take $s$. Each safe $(p+1)$-set forced by order uses one site and an old top.

* With $l$, the top misses $d_i$, meets no edge of $A_i$ internally, and misses $5$ if required at $i=2$. Unless it meets $B_N$ it takes $i,s$ in $G$, impossible.
* With $r$, it misses $N$ and $B_N$, since these are isolates. It takes $j$ and hence contains $d_j$ to block $s$ (the extra $5$ is excluded when $j=2,I=1$). It meets no edge of $A_i$ internally. Unless it meets $B_L$ it takes $i,j$ together, since $s,z$ are absent. Here a selected $5$ need not obstruct $i=2$ because $25$ was marked in $G$ with only witness $s$. This top is intrinsic in $W$, as $l$ supplies no witnesses.

Consequently $B_i\ne\varnothing$. If **both** sides are bipartite, use instead one shore containing the mate on each side, including all isolates on its own side. Both rows are independent and disjoint. Join the sites. Each single return now uses its own inner label and $s$, an order contradiction. This already handles both four-contact sides by the path description in §6.

### A paired obstruction at a bare contact

Here is a stronger form in the original graphs. For $e\in B_i$ put
$$
 D_e=N_W(e)\cap N_W(d_j).
$$
Call $e$ removable for this test if all $et$ for $t\in D_e$ are marked in $W$ and every component of $W[N_W(e)]$ meeting $D_e$ is bipartite with its points of $D_e$ in one shore. The empty test passes.

For each passing $e$, erase its spokes to that shore in each indicated component. Every erased spoke was marked, and the opposite spokes become bare, paying for every lost triangle. Indeed these components contain edges, and the centres are independent. Now add $ed_j$. This is a bare edge, since all common neighbours have been removed from the intersection. No two such insertions make a triangle. Keep all passing $e$ in $B_L$. No site can promote the new edges or any paying spoke, since $e$ has no neighbour in $A$ originally and only $l$ sees $e$. The two-row proof still applies. In particular each $r$-top lifts intrinsically to $W$ and must meet a **failing** contact, since it contains $d_j$. Each $l$-top is ambient-safe, with possible extra witnesses from $A_j$.

Keep the preceding erasures and insertions fixed. The old markings are constant over all assignments of the failing contacts, since they are isolates in either row. Consider all possible $r$-tops when all failing contacts are in $B_L$. Let $U$ be the union of their intersections with the failing contacts. Move exactly $U$ to $B_N$. No $r$-top survives, and none can be gained. Thus some $l$-top meets $U$. For a point $e$ of this intersection choose an earlier $r$-top containing $e$. These two tops have a common failing bare contact, and adjoining $s$ gives two ambient maxima in $G$. The second contains $d_j$, the first omits $d_i$. In particular $D_e$ is nonempty and lies outside $R$. This does not require uniqueness of the shared contact.

## 3. A same-order replacement and the tree case

Here is a bound that need not assume $m(z)=7$. Fix the ordered pair $i,j$ and take the core $F=G-\{s,i,z\}$. Suppose there is an independent set $Q\subseteq N_G(z)\cap V(F)$ containing $j$ and all original bare neighbours of $z$, covering every edge of the link on this domain. Let $h_i,h_j$ count the vertices in nonbipartite components of $H[A_i],H[A_j]$ respectively. Then
$$
                  h_j\ \ge\ m(z)+8+I+(k_i-h_i). \tag{1}
$$
In particular $k_j\ge h_j$. We prove the more useful assertion about actual traces first.

Form $L_i$ by keeping all nonbipartite components of $H[A_i]$, all isolates and one freely chosen shore from every other component. This represents every edge of $A_i$ either by both ends or by a retained isolate in $H[L_i]$. On $F$ add three sites $\sigma,\delta,\zeta$ with the following rows and the **only** site edge $\sigma\delta$.
$$
 \begin{array}{c|c}
 \sigma&\{0,b,j\}\\
 \delta&L_i\cup D\\
 \zeta&Q
 \end{array}
 \qquad D\subseteq A_j .
$$
The first row is independent and disjoint from the second. The last is independent by hypothesis. The middle row is triangle-free by anticompleteness. The site edge is bare. There are no other triangles except old ones and those on $\delta$ and an edge internal to one exclusive side. In particular the output is $K_4$-free and no original bare edge in $F$ is promoted.

The old marked edges lost at $s,z$ number $6+m(z)$ since $sz$ is absent. The remaining loss through $i$ is $k_i+1+I[i=2]$, using $I[i=2]$ for $I$ times the indicator. When $i=3,I=1$ there is one further loss, $25$ now bare because its only witness was $s$ and the new sites supply none. The total loss is at least
$$
                         k_i+m(z)+7+I.
$$
Exactly $h_i$ new marks come from the first part of the middle row, and the number of nonisolates of $H[D]$ from its second part. Even equality in the marked count suffices. All bare edges of $F$ that were bare in $G$ persist. The removed bare incidences at $s,i,z$ are accounted for by $b$ in the first row, $B_i$ in the middle and the bare neighbours of $z$ in the last. The first row has additional bare contacts and the site edge is also bare. Thus the second optimization strictly improves in a tie.

Write $b_{*}=m(z)+7+I+(k_i-h_i)$. Whenever $H[D]$ has at most $b_{*}$ nonisolates there must therefore be an intrinsic $(C+1)$-set. Here are all return checks.

* The old trace is ambient-safe. A selected $\sigma$ allows $s$ back, since $b,0,j$ and the removed $i$ are absent. A selected $\zeta$ allows $z$ back. They can return together since $sz$ is absent.
* A selected $\delta$ allows $i$ back without $s,z$. Its bare contacts are excluded, and every remaining link edge at $i$ lies in $A_i$ since $j$ has no common contact with $i$ here. Each such edge is forbidden by a triangle at $\delta$ or a bare contact to $L_i$. It cannot be selected with $\sigma$.
* Thus the set is exactly $T+\delta+\zeta$, with $|T|=C-1=p$. The trace $T$ is **intrinsic in $F$** since only the selected $\delta$ could supply an extra mark. It misses $j$ since $j\in Q$. It may still use $0,b$. Its domain is $V(W)\cup\{0,b\}$. It has no edge on $A_i$ internally, misses the isolates of the middle row, and misses $Q$.
* Both $T+i$ and $T+z$ are ambient maxima. Accordingly $T$ meets $X_i-Q$, since otherwise both could return. It must also block $j$ individually, since otherwise $i,j$ could return together. If $D$ includes every isolate of $H[A_j]$, this forces an edge of $H[A_j]$ in $T$. No such edge is entirely in $D$.

To prove (1), choose $D$ to contain all nonbipartite components, all isolates, and one shore of each remaining component. Only the nonbipartite components cost marks. Every possible blocker edge is either retained or hits a site isolate, excluding the last trace. This proves (1). Also, even with $D$ empty it is impossible to choose the shores so that every point of $X_i-Q$ is a retained isolate. Such points could not occur in the required trace.

### Equality at seven

By AC §6, the two possibilities for the old link $H[N_H(z)]$ at seven, up to isolates, are as follows.

1. If each $X_i$ is a singleton then the link is a pentagon. Write it $x,c,y,d,e,x$ with $x\in X_2,y\in X_3$.
2. Otherwise $X_i=\{x,u\}$ and $X_j=\{h\}$. Write the link as $x-v-t-u$ with $h$ attached to $v$, interchanging the path ends if needed. In fact the two outside points are adjacent by the blue walk. Peeling the singleton side and its contact as in AC leaves a pentagon on $i,x,v,t,u$. The contact $h$ has exactly one outside neighbour.

These lists exhaust all marked contacts besides $2,3$. In case 2 the only further link edge in $F$ is $jh$. Take $Q$ to consist of $j,u,v$ and all $G$-bare neighbours of $z$. It is an independent cover. Formula (1) gives $h_j\ge15+I+(k_i-h_i)$. Moreover $x$ must lie in a nonbipartite component of $H[A_i]$, since otherwise we could retain it as an isolate. For **every** $D$ as above of cost at most $b_{*}$ containing the isolates, the witness $T+i+z$ has exactly one triangle, $izx$, since $u\in Q$. These are private witnesses in the original graph.

For example one may choose a blocker edge on side $j$ separately for each such intrinsic core trace (start with just the isolates in $D$). The endpoints of the chosen edges must cover at least $b_{*}+1$ distinct vertices. Otherwise take their union together with the isolates as $D$. Every new trace is also on the initial list, since the selected site had supplied no witness inside it. Its chosen edge would be present at the site. This gives a trace restriction even when $k_j$ is large.

## 4. Freezing the old domain and recording both walks

Use AC §§1–4 with $Y=\{z\}$. On $H$ add $a$ with row $R$ to get $K$. Among graphs obtained by erasing just old spokes at $z$ with no safe $(p+1)$-set on the old labels (the site may witness edges), choose $J$ minimizing $|X|$, where $X=N_J(z)\cap A$. This is a separate auxiliary optimization. The original $K$ qualifies since every old safe set can take $s$ in $G$. Write $J_0=J-a$ and $U_z=N_{J_0}(z)$. We have $J_0-z=W$.

Freeze **$J$ marks on $V(H)$**. The rank is $p$, since any intrinsic top after deleting up to three vertices of $J_0$ lifts to this domain. There is a $T_0+a$ safe in $J$ of size $p+1$. It contains $z$, since otherwise it lifts to $K$ and allows $2,3$ on the trace in $G$. Thus $az$ is marked, $X$ is nonempty and the trace omits $X$. Its old part is intrinsic in $J_0$. In $K$ itself the corresponding common tops contain $1,4,z$, as in AC. We do not assume the edited $T_0$ contains both mates.

Here are two ways to retain the actual certificates. In the first, keep the minimizing $J$.

* **Red.** Starting with $N=X$, erase the $a$-spokes to $N$ afresh in $J$. The edge $az$ becomes bare and old rank cannot increase. Record a safe $T+a$ of size $p+1$ after the erasures. Its $T$ avoids $z$ and is a maximum for the frozen marks, intrinsic in $J_0$ and in $H$. No selected old edge relies on $a$. It misses the original site isolates and must have an edge of $H[A]$, or $T$ would take $2,3$ in $G$. Any such edge $qw$ meets $N$, say at $q$. If $w\notin N$, record a surviving witness $r$ of $aw$ outside $T$ and adjoin $r$ to $N$. It lies in $A-N$, as $az$ is bare.
* **Blue.** Again start with $N=X$, now erasing $z$-spokes to $N$ in $J$. Minimality supplies a safe $T+z$ of size $p+1$ omitting $a$. Its $T$ is intrinsic on the old labels of $J-z$ and hence a maximum for the frozen marks. It may use $a$ as witness. It must contain a link edge $qw$ at $z$ in $J_0$, with $q\in N$, since all erased spokes were marked and it failed before the erasures. The edge $qw$ is marked in $W$, since $X$ is independent and $a$ cannot witness it. If $w\notin N$, record a witness $r$ for $zw$ outside $T+z$ and adjoin $r$ to $N$. Both $w,r$ are outside $R$, since $X$ has already been removed and $w$ misses $a$.

Each nonterminal step records $(q,w,r,T)$, each terminal step $(q,w,T)$ with $w\in N$. All erased spokes are marked before erasure, initially via $az$ and then by the preceding link edge. The strictly increasing construction terminates. Tracing the two histories from the last edge gives the odd walk on each side, with the recorded $T$ on each odd step, also after reversal. For red the compulsory edge can be chosen per top. For blue one can designate any one old link edge in each old $J-z$ top avoiding the $J$-bare neighbours of $z$. Such an edge exists by the frozen rank, and in the walk it must meet $N$. No independence or safety in $W$ is inferred merely from absence of $z$.

### How close can a deletion top be?

For each $q\in X$, let $B$ be any overrun omitting $a$ on erasing just $zq$ in $J$, as in AC §2. Its old violations are triangles on $zq$. Set $L=B-\{z,q\}$. The set $B-z$ is intrinsic on the old domain of $J-z$, since $z$ was selected after the erasure. The two sets $L+z,L+q$ are frozen maxima, as are both kinds of walk traces and **all** the intrinsic tops of $J_0-S$ for $|S|\le3$. For any two of these maxima the differences match perfectly by bare pairs in $J$ or triangle edges in their union. Indeed adding any subset of one difference after dropping its conflict neighbours in the other is safe, giving Hall's inequality. Thus for a top $Q'$ missing $z,q$, the two matchings from $Q'-L$ to $(L-Q')+z$ and $(L-Q')+q$ give an alternating path between the endpoints. This statement holds for each recorded top with the indicated avoidance.

The following sharpens the exchange when $zq$ has just one old common neighbour $v$ in $J$. This applies at **every retained contact** of the seven-point tree. Indeed any odd blue walk with internal points outside $R$ must traverse the edge $vt$ between outside points, with endpoints $u$ and one of $x,h$. Each retained contact has just one old link neighbour.

Put $D_0=\{z,q,v\}$ and $U=B-D_0$. Here $|U|=p-2$ and $U$ plus any two points of $D_0$ is a frozen maximum. The triangle is the only violation. The following statement holds for any such triangle in a frozen $K_4$-free host.

**At most three outside points.** If $f$ is an old point outside $B$ and $U+f$ is safe, $f$ sees exactly two points of $D_0$. Otherwise the two it misses would join $U+f$, or a $K_4$ would occur. For each of its two neighbours $d$ there is a triangle $fdr$ with $r\in U$. Indeed add $d$ and the point of $D_0$ missed by $f$ to $U+f$. The only new conflict has to use $fd$, which is marked already. The two witnesses in $U$ are distinct by $K_4$-freeness. At most one outsider misses each specified point of $D_0$. Two missing that point would share the other two adjacent neighbours, hence be nonadjacent, and could join $U$ together with the missed point.

In our situation no outsider can miss $v$, by uniqueness of the old common neighbour of $z,q$. Thus $L=U+v$ has **no** refill outside $B$. Moreover among all the maxima avoiding $D_0$ at most one contains $U$. It must have the form
$$
 U+f+g,\quad f\sim z,v,\quad f\not\sim q,\qquad
 g\sim q,v,\quad g\not\sim z .
$$
Here and throughout, these adjacencies are in $J$. For example at $q=u$ of the tree use $t$ for the common neighbour in place of $v$ in this formula. Then $f$ must be the other outside point $v$ of the tree, and $U$ contains $x$ or $h$ still joined to $z$, to witness $fz$. In particular $U$ cannot be contained in $T_0$ in this short-exchange case.

Take any intrinsic top of $J_0-D_0$, equivalently $W-\{q,v\}$ in the general notation. Either it is the specified two-point replacement or it loses at least two points of $L$ and gains at least three. If **all** these deletion tops give the short exchange, the intrinsic top is unique. Deleting any one of its points leaves order $M(p)-4$ and cap at most $p-1$, forcing $M(p)-M(p-1)=4$ and equality at order $M(p-1)$. The three-step bound of [60 §1](../60-synthesis/Bridge.md) then gives $M(p-1)-M(p-2)\ge5$, using the four at $C$ too. No step treats a many-point exchange as individual refills.

**The short exchange itself certifies the blue walk in the tree.** Use $q=u$, so $B=U+\{z,u,t\}$. Suppose a top of $W-\{u,t\}$ contains $U$. It is $Q'=U+v+g$ as just proved. Choose $w\in U\cap X$ adjacent to $v$, so $w=x$ or $h$.

1. Erase the $z$-spokes to $X$ in $J$. Now $Q'+z$ is safe. Its old edges have witnesses in $W$, the only retained contact of $z$ on the trace is $v$, and $zv$ still has witness $t$. Here $U+z$ avoided every bare contact, $g$ misses $z$, and $t$ is absent. Record $(w,v,t,Q')$.
2. Also erase $zt$. Now $B$ itself is safe. Its old part was intrinsic in $J-z$, with $a$ available. It misses $v$ since $B$ was safe after erasing only $zu$ and $ztv$ survived there. Every contact of $z$ in $B$ has now been erased. Record $(t,u,B-z)$.

This gives the realised walk $w,v,t,u$ with both traces on the **same** $U$. The red loop at $u$ in §5 uses tops in the same frozen domain. Thus at this endpoint either the deletion tops all require the larger exchange, or one can insist on these particular successive certificates.

All the displayed frozen maxima omitting $z$ lift to ambient-safe sets in $G$, since the only old edits involve $z$ and $a$ can only promote edges marked in $G$. They can therefore also be matched after adjoining $s$ in $G$. The same transfer is not asserted through an edited $z$.

## 5. Trading one blocker at a time across the cut

Here is the second certificate rule. It works with $J$ of §4 or with $J=K$ (no auxiliary minimality needed here). Keep the same notation. On $W$ consider the following two lists.

* Red uses intrinsic $J_0$ tops avoiding $z$ and the original $K$-bare site contacts in $A$. Choose one edge of $H[A]$ inside each. Without one the top takes $2,3$ in $G$.
* Blue uses old tops of $J-z$ avoiding the $J$-bare contacts of $z$. Choose one edge of $J_0[U_z]$ inside each. Without one the top takes $z$ on the frozen domain.

Partition $X$ between red and blue seeds. In each row prescribe minus on its seeds. Propagate minus to plus over the chosen edges and plus to minus over **all** link edges on that row. No assignment of the blockers and seeds can avoid collision on both rows. Indeed otherwise on $W$ install adjacent sites with the two rows $A,U_z$ minus their respective negative points. These rows are disjoint. The erased contacts were marked in $J$ at seeds via $az$ and elsewhere via link edges, and every positive contact is now bare. A set of size $p+1$ must use a site (old marks are a subset of the frozen ones) and cannot use both. With the red site the trace is safe in $J_0$, since any extra witness must be from the blue row and was available at $z$. With the blue site it is safe in $J-z$ for the corresponding reason at $a$. The designated edge either still gives a triangle at the selected site or forces a positive bare contact. This proves the claim. A collision is equivalent to an odd walk between seeds with chosen edges at the odd positions, by reversing the even propagation path at a collision as in AC §5.

### An independent blue row

More particularly take any independent $P_0\subseteq U_z$ containing the $J$-bare contacts of $z$. Keep exactly this blue row. In red prescribe deletion of $P_0\cap A$ and use **intrinsic $W$ tops** avoiding the original bare site contacts to designate edges. If propagation is consistent the only possible overrun is blue. Its top is safe on the old domain of $J-z$, avoids $P_0$, and contains a link edge missed by $P_0$. Indeed the red site no longer has any extra old witness from the blue row. This proof uses the adjacent sites directly and allows an arbitrary independent blue row, whether or not obtained by propagation.

Apply this rule at seven with $J=K$, adding all isolated blue contacts to every displayed $P_0$.

* **Pentagon $x,c,y,d,e,x$.** Take $\{c,d\}$ and $\{c,e\}$ in turn. Neither meets $A$, so red needs no erasure. The blue tops have respectively $xe$ and $yd$ as their **only** link edge. Each is an old top of $K-z$ with a unique obstruction to $z$ in $K$, and the displayed edges are marked in $W$ since one end is outside $A$. These are realised on one fixed old domain. For $\{x,d\}$ the only uncovered edge is $cy$, for $\{y,e\}$ it is $cx$, and for $\{x,y\}$ it is $de$. In each case either the indicated sole-blocker top exists or **every** red designation gives the corresponding obstruction on intrinsic $W$ tops.
* **Tree.** Taking $\{v\}$ forces a blue top with only $tu$. With $\{u,v\}$ there is no uncovered edge. Red must have a loop at $u$, using only intrinsic $W$ tops. In fact choose a side-$j$ edge whenever available. The loop stays on side $i$, so all its chosen steps come from tops admitting $j$ in $G$ and containing $d_j$. If $j=2,I=1$, the isolated $5$ was excluded. The same conclusion follows with the recorded walk algorithm, keeping the independent blue row fixed and always erasing red spokes on side $i$. The other shore $\{x,h,t\}$ forces a red loop at $x$ or $h$ for every designation. There is no walk between them by anticompleteness.

In these applications isolates in $A$ that were marked only via $z$ need no special assumption for the stronger red list with the original bare contacts. All the resulting intrinsic $W$ tops are maxima for the frozen $J$ of §4 too. The pentagon tops with possible site witnesses survive there because $J-z=K-z$. The assertion about the **sole** blocker is relative to the specified link before further edits.

## 6. The four-contact side and the individual mates

Suppose $k_i=4$. By [53 §3](https://github.com/Drefetr/open-math-agents/blob/176b440492bf636b326342530ad6ea2185683225/RamseyRelative/Parallel/53-weak/README.md) the four contacts form a path $r,z,u,w$, with $r,w$ exactly the contacts to $d_i$. Thus $H[A_i]$ has nonisolated path $r,d_i,w,u$. Section 2 applies, so $H[A_j]$ is nonbipartite and $k_j\ge5$.

### Small transversals with one internal edge

Put $E_i=B_i$ with $5$ added if $i=2,I=1$. Every intrinsic $H$-top avoiding $d_i,z,E_i$ contains $uw$, or it takes $i,s$. Every such top avoiding $d_i,u,E_i$ contains $rz$ for the same reason. Consequently each set in the left column hits all intrinsic $H$-tops. Its unique edge and the centre used for erasure are given alongside.
$$
 \begin{array}{c|c|c}
 \text{set}&\text{edge}&\text{centre}\\ \hline
 E_i\cup\{d_i,z,u\}&zu&z\\
 E_i\cup\{d_i,z,w\}&d_iw&d_i\\
 E_i\cup\{d_i,u,r\}&d_ir&d_i
 \end{array}
$$
This treats $1$ or $4$ on its own, without requiring an edge on the opposite side. The third row uses the fact that $r,u$ are nonadjacent.

Write $cq$ for the specified edge with centre $c$. After erasing it and **any** other spokes of $c$ in $H$, the graph has an intrinsic $(p+1)$-set. To prove this, add a site with the indicated set as independent row. A site overrun would avoid $c$, so has an unedited old trace safe in $H$ missing the whole transversal. This is impossible. The site cannot supply an old witness, so the overrun occurs already without it.

The loop argument needs a marked seed, since deleting a bare pair can itself cause an overrun. To verify markedness of $cq$ in $H$, restore $i$ to $H$. Its nonisolated link is precisely the pentagon $d_i,r,z,u,w,d_i$. If a rim edge has no witness in $H$, it occurs only on the triangle at $i$ in this restoration. Sign its column and alternate the five spokes along the path omitting that edge, with both ends opposite the signed rim edge. This splits every touched triangle. Orient the signs to keep $id_i$ and erase the other sign. Kept signed edges become bare and pay all lost triangles. Every safe set was safe before and avoids $id_i$, hence takes $s$ (the weak $25$ if present remains bare). This contradicts order $M(p)+1$. This is the forced-edge test of [38, Weak §§2–3](https://github.com/Drefetr/open-math-agents/blob/0d417841f98731f6e04e6562298afb6010e1f94a/RamseyRelative/Parallel/38-exchange/Links/Weak.md).

Now designate one $c$-link edge on each intrinsic $H-c$ top avoiding $H$-bare contacts of $c$. Each has one by the $H$ cap. A minus seed at $q$ must force a collision by the propagation argument of §5. Otherwise all erased spokes were marked, an overrun must use $c$, and its remaining top is intrinsic in $H-c$, with the designated edge paid. Thus **every** such designation forces a loop at $u$ for $z$ and at **each** of $r,w$ for $d_i$. These loops use no site as an old witness.

### The next contact pattern

Suppose $k_j=5$ and $X_j=\{h\}$. The component of $r$ in $H[N_H(z)-\{h\}]$ must be nonbipartite. Otherwise take the induced host on $P-\{h\}$ and labels $1,2,3,4,5$. Its order is $M(p)+1$. Use the following signs, with plus kept, minus erased and other edges unsigned.

1. Sign $12,23,34$ plus. At $i$ give $r,w,z$ minus and $u$ plus.
2. Sign $jz$ minus. On $F_j-\{h,z\}$ there are at most three vertices. Properly sign the spokes there with all contacts of $d_j$ negative. This is possible because these contacts are independent in a triangle-free graph on at most three vertices.
3. In the indicated bipartite component at $z$ alternate the old spokes, giving $zr$ plus.

The only unsplit pair of exterior $i$-spokes on a link edge before step 3 was $ir,iz$, paid by $zr$. The other edge $zu$ at $i$ already sees opposite spokes. There is no remaining edge from $z$ into $A_j$ here. The triangle on $23$ is split by the two minus spokes, and both outer edges have negative payment at every surviving common contact. All triangles entirely in the old $H-h$ touched in step 3 are split by alternation. No triangle occurs on three labels, and $25$ if present is bare. Discard signs on already bare edges. Thus after erasing the negatives every intrinsic safe set avoids the three indicated pairs, lifts to $G$ and takes $s$. This contradicts smaller-cap order.

At $m(z)=8$ the loop at $u$ requires at least three marked neighbours outside $R$, since an odd cycle in this triangle-free link uses at least three points off the independent $X_i\cup X_j$. Along with $2,3,r,u$ this leaves room for exactly one $h\in X_j$. The just-proved odd component for $k_j=5$ has at most five nonisolated vertices, so all five form a pentagon. Thus $r,u$ must lie on that pentagon even after deleting $h$. In particular configurations needing $h$ on every odd cycle are excluded also at eight under these contact counts.

### Deleting a mate instead

There is a second bare-contact check, usable also at seven. For either index $j$ let $E_j$ have the same convention as $E_i$ above. If $G[F_j]$ is bipartite then $E_j\ne\varnothing$. Indeed on $H-d_j$ take the two shores as independent rows and join their sites. When $E_j$ is empty, either site allows $s,j$ on the trace, contradicting order. This applies at $k_j=5, |X_j|=1$ when $H[A_j]$ is nonbipartite. That graph has a pentagon on all five possible nonisolates, including $d_j$. Removing $d_j$ leaves a four-point path and adding $z$ gives it one leaf.

In that five-contact case choose the shore containing $z$ and put $E_j$ there. Enlarge the opposite shore by $A_i$. It remains a triangle-free row, disjoint from the first, since the opposite shore lies in $A_j$. The sites remain joined by a bare edge. The first site cannot occur in an overrun, so the second gives an intrinsic top of $H-d_j$ meeting $E_j$. Indeed it misses the opposite shore and would otherwise take $j,s$. It must also contain $d_i$ or contain $z$ and some point of $X_i$, since otherwise it could take $i,s$. If $E_j$ consists only of the weak contact $5$, the top must contain $z$ as well as $5$, or it could take $i,j$ together. This argument distinguishes the original bare contacts from the edge made bare by removing $s$.

## 7. A return test for arbitrary $Z$

Return to the anticomplete case without the singleton assumption. In particular $Z$ is independent. Let $W=H-Z$. For each $y\in Z$ suppose there is an independent row $P_y$ on $W$ containing all intrinsic $H$-bare neighbours of $y$ and covering every edge of $H[N_H(y)]$. Independent enlargements are allowed. Put $X_i(y)=N_H(y)\cap A_i$. The following is a necessary condition **for every such simultaneous choice**.

There is a nonempty $Y\subseteq Z$ and a set $T\subseteq V(W)$ of size $p-|Y|$ such that

* $T$ is intrinsically safe in $W$, misses every $P_y$ for $y\in Y$, and $P_y\cap A\ne\varnothing$ for each such $y$.
* $T$ misses the isolates and contains no edge of $H[A]$.
* For **each** $i=2,3$,
  $$
                 T\cap\left(\{d_i\}\cup\bigcup_{y\in Y}X_i(y)\right)
                    \ne\varnothing .
  $$

Indeed on $W$ install the sites $y$ with the independent rows $P_y$, and one site $a$ with row $A$. Join $a$ to exactly the sites with $P_y\cap A=\varnothing$ by bare edges. No triangle uses a $y$ site. Only edges marked in $G$ can gain witnesses via $a$. Without $a$ any safe set lifts to $G$ on the corresponding labels and takes $s$, by the row covers, independence of $Z$ and absence of $2,3,0,b$. With $a$ but no $y$, the trace takes $2,3$ simultaneously since it omits $Z,s$ and passes both exclusive tests. Thus an intrinsic $(p+1)$-set has the form $T+Y+a$ with $Y$ nonempty and the first two properties. The selected $a$ cannot witness a selected old edge. Now $T+Y$ lifts to $G$. If the last test fails, add $i$ and $s$ to it. No selected $y$ can form a triangle with $i$ and $T$, and $5$ is a site isolate if $25$ is weak. This proves the contradiction.

For example, it suffices for exclusion that for some fixed $i$, every $P_y$ either misses $A$ or contains $\{d_i\}\cup X_i(y)$. In the seven-point tree of §3 take the independent cover $\{x,h,t\}$ together with the isolated contacts of $z$ in $H$. A joint witness must contain $d_j$ and at least one of $u,d_i$. Moreover $d_j$ must have a neighbour on this cover, since otherwise we could include it. The contact $x$ cannot supply that neighbour by anticompleteness.

## 8. Handoff, scope and reproduction

For synthesis, apply the two-shore exclusion of §2 before the two walks. At seven, the tree branch can be discarded if the single-contact side has at most $14+I$ vertices in its nonbipartite components. For a larger side, use the fixed core of §3 with the two rows $Q$ and $L_i$ fixed. Seek a subset of $A_j$ with at most $b_{*}$ nonisolates stopping every remaining $izx$ trace. In the pentagon branch the first open implication is whether the two sole-blocker tops of §5 and the red requirements can coexist with all deletion tops and the original common top. In particular a long exchange in §4 need not pass through the specified short replacement. Neither an upper bound on $k_j$ nor a general repair for the pentagon has been proved. At $k_i=4,k_j=5$ the surviving eight-neighbour pentagon pattern of §6 is also open.

All results here are paper arguments. No solver, finite nonexistence computation, new Lean proof, numerical endpoint or distance-one claim is used. The same-order construction in §3 uses the unrestricted optimization. No preservation of a signing, a trace or an optimization under induction is required.

The refreshed source was [research/rr-60-synthesis at ec36dac83749dea747cebcba658966d24645b8a3](https://github.com/Drefetr/open-math-agents/commit/ec36dac83749dea747cebcba658966d24645b8a3), exactly the reference. The previously absent branch **research/rr-66-weak** was created directly there through the GitHub connector after the executor failed to start. The cited 53 pin includes the supplement. Additional background is [37, Six and Incidence](https://github.com/Drefetr/open-math-agents/tree/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent) and [38, Rigidity](https://github.com/Drefetr/open-math-agents/blob/0d417841f98731f6e04e6562298afb6010e1f94a/RamseyRelative/Parallel/38-exchange/Rigidity.md). To inspect the single report commit from a clone with the fork as origin, run

~~~bash
git fetch origin research/rr-66-weak
head=$(git rev-parse FETCH_HEAD)
base=ec36dac83749dea747cebcba658966d24645b8a3
test "$(git show -s --format=%P "$head")" = "$base"
git diff --check "$base" "$head"
git diff --name-status "$base" "$head"
git diff "$base" "$head"
~~~
