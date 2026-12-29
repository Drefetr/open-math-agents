# 104 continued · Common rows at thirteen

**Theorem.** Every unsignable induced domain of ambient safe rank at most thirteen in a finite simple $K_4$-free host has order **at most 71**. In fact at order $N\ge72$, the first count below requires a witness on at least 30 vertices and the reverse count allows at most 30. Equality fails by counting repeated contacts.

A checked example gives $M(13)\ge66$. Consequently a full-order unsignable domain requires $66\le N=M(13)\le71$. For a first failure at thirteen one instead needs $67\le N=M(13)+1\le71$. **Neither interval has been excluded here.** Section 7 gives a relative improvement and a large-partner consequence at sixteen.

## 1. Common notation and small inputs

Use [104 §§1–3](README.md) and its pins. The absolute theorem uses no first failure, minimum marks or bare optimization. Recompute the markings on the whole induced domain first. This preserves unsignability and cannot increase safe rank. All further counts use these fixed markings, except where intrinsic safety of a smaller graph is explicitly invoked. Take the same edge-minimal unsignable $Q$ throughout. Its support is $S$, of order $q$, with exterior $Y$. At $v\in S$ abbreviate

$$
 P=N_Q(v),\quad h=h_v=|P|,\quad m_v=|E(Q[P])|,\quad s=13-h,\quad e_v=h-8.
$$

Actual degree, bare degree and marked degree are $d_v,b_v,p_v$. Put $\delta_v=13-d_v$, $g_v=p_v-h_v$ on the support. The witness inputs of 104 (1) give $h_v\ge8$, $q\ge19$, $E=\sum_S e_v\ge16$, $I=\sum_S(2m_v-3h_v)\ge0$. Neighbourhoods are safe, so $d_v\le13$. Each $Q$-edge has at least two tips in $Q$.

Write $l_v$ for bare degree from $v\in S$ into $S$, $k_y$ for bare degree from $y\in Y$ into $S$. Define
$$
 U=\sum_S(g_v+\delta_v),\quad L=\sum_S l_v,\quad
 K=\sum_Y k_y=5q-E-U-L.
$$
For $y\in Y$ let $a_{v,y}$ be its bare contacts into $P_v$, and put
$$
 D=\sum_{v\in S,y\in Y}(a_{v,y}-1)_+ \ \ge\ \sum_{y\in Y}(9k_y-q)_+ .
 \tag{11}
$$
Indeed the contact sum for $y$ is at least $8k_y$, and its $k_y$ bare neighbours have zero such contacts by bareness.

**Small triangle-free edge floors.** Let $f_s(z)$ be the following lower bounds for the number of edges at order $z$ and independence at most $s$. The last index in each row is an order ceiling $M_s^+$.

| $s$ | Entries from $z=0$ |
|---:|---|
|0|0|
|1|0, 0, 1|
|2|0, 0, 0, 1, 2, 5|
|3|0, 0, 0, 0, 1, 2, 3, 6, 10|
|4|0, 0, 0, 0, 0, 1, 2, 3, 4, 7, 10, 15, 20, 26|
|5|0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 8, 11, 15, 19, 25, 31, 38, 45|
|6|0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 9, 12, 15, 20, 24, 29, 35, 42, 49, 57, 66|

To reproduce the table at each positive $s,z$, take the least integer edge count $a$ with $z$ degrees $d$ summing to $2a$, each in $[0,\min(s,z-1)]$ and with $z-1-d$ in the previous table, such that
$$
 za\ \ge\ \sum_d \big[d^2+f_{s-1}(z-1-d)\big]
$$
where the sum counts the degree list with multiplicity. Off each closed neighbourhood the independence drops by one. The edges removed are exactly the sum of degrees of the neighbours, since they are independent. Summing gives the test. Stop at the first impossible size by heredity. The recurrence and a second calculation using discrete convexity are in [thirteen.py](thirteen.py).

## 2. Slack five and the missing ten-edge group

For each fixed $v$ let $\ell$ count single safe extensions of $P$ outside $P+v$, and let $Z$ be the no-contact set, of order $z$. Thus $b=b_v\le z\le\ell$. Any safe subset of $Z$ takes $P$, so $Z$ has rank at most $s$. In particular $z\le M_s^+$ and the total unordered edge weight inside $Z$, two per bare pair and one per mark, is at least $2f_s(z)$. Indeed the restriction is signable by the witness degree bound. Include all working bare pairs on both sides and distribute all marks by the signing, assigning signs arbitrarily to marks now outside triangles. Independent sets on either side are safe.

Use these upper bounds $B(s,b)$ on $\ell$ in increasing order of $b$.

|$s$|0|1|2|3|4|5|
|---:|---:|---:|---:|---:|---:|---:|
|0|0||||||
|1|3|2|||||
|2|9|6|5||||
|3|19|13|10|9|||
|4|34|24|19|15|13||
|5|45|40|31|27|21|19|

Here are the details extending 83 §2. The $b$ bare neighbours of $v$ are independent centres in $Z$. Each has at most $s$ bare leaves among the extensions, because these leaves are independent and can take $P$ together. At most $s-b+1$ leaves are exclusive to any centre by taking all other centres too. The number of noncentres hit is at most $\lfloor(bs+b(s-b+1))/2\rfloor$. The unhit noncentres have independence at most $s-b$ by adjoining the centres and $P$. Use the Pascal ceiling $\binom{s-b+3}{3}-1$ for them. For $s=5,b=0$ use degree at most thirteen and at most 31 nonneighbours of any extension among the others. Indeed $R(4,3)\le9$ by the small table at three, $R(4,4)\le18$ and $R(4,5)\le32$ by the Ramsey recurrence.

When $s=b=4,5$, equality in the star bound would give one private leaf at each centre and all other leaves double. A pair of centres receives at most one double, since two plus the private at one end are independent and replace both centres. Thus every pair has a double. The corresponding two private leaves must be adjacent. Otherwise they and that double replace the two centres. The double misses both leaves by bareness. The resulting clique is forbidden. At two centres and slack two we still allow five.

**Group lemma with extra extensions.** Use the requests of 104 §2, with two changes. A point with one bare and one marked contact also goes to its bare endpoint. It is isolated among neighbours of that endpoint. For a point with just two marked contacts and no bare ones, when the contacts are nonadjacent, offer it at each endpoint in the group indexed by the other contact. Call these latter points the additional extensions. If there are $p$ of them then the total size of the simultaneous families $X_u$, $u\in P$, can exceed the original requested total (including the new bare rule) by at least $2p/3$.

Fix the isolated contact $y\in P$ indexing a group. As in 104 put one edge between the two other contacts of each old half-requester. Each offer from an additional extension contributes a single incidence at its other contact. Write $n$ for the number of edges and $t$ for the number of single incidences. The underlying simple graph of the edges is triangle-free, since it lies in $P$.

In fact **$n+t\le8$**. Put $A=N_Q(y)\cap P$. The vertex $y$ already sees $v$, the at least two points of $A$, and at least two further $Q$-neighbours outside $P+v$ adjacent in $Q$ to members of $A$. For the last assertion, each $ya$ with $a\in A$ has a second tip off $P+v$ by clique freedom. If the union of these extra tips consisted only of $w$, erase $yv$ and all $ya$. Sign the remainder by minimality, give $yv$ the sign of $yw$ and all $ya$ the opposite. This splits every affected triangle, a contradiction. None of those neighbours can be a requester with isolated $y$. In particular the apparent ten-edge case never occurs.

Let $\alpha_u$ denote independence among incident requesters at $u$ in this group. We show $\sum\alpha_u\ge n+t/3$. With all incidence degrees at most four, half of each degree suffices by triangle freedom. Otherwise take a maximum incidence degree $D_0=d+t_u\ge5$, consisting of $d$ ordinary incidences and $t_u$ single ones at $u$. Neighbours of $u$ in the multigraph supply at least $d$ by taking the parallel classes, independent by clique freedom. Their incidence degrees sum to at most $n+t-t_u$. All positions outside the closed neighbourhood have degree at most $8-D_0\le3$. Hence
$$
 2\sum\alpha_i\ge 2n+2\alpha_u+D_0-8 .
$$
If $D_0\ge6$ this gives $n+2$ as $\alpha_u\ge3$. For $t\ge7$ use $n\le1$ and the additional active endpoint if $n=1$. If $D_0=5$ we get $n+1$ by integrality. For $t\ge4$ at most two degree-five positions occur, so we also get $n+\lceil t/2-1\rceil$. Only $t=4$ needs inspection. Failure needs two degree-five positions each with independence two. This requires $n\ge3$. At $n=3$ all three edges would be parallel. At $n=4$ the two remaining incidences must occur at one position of independence one. The degree-five positions share at least two requests, hence exactly two parallel edges. The other two edges must meet the third position. Parallelism there contradicts independence one and distinct partners give a triangle.

Sum over $y$, noting that each additional extension offers twice. At $u$, take the selected independent groups and all integral requests. As in 104 each point separately works with $P-u$. Any triangle through two added points would have its old vertex outside $N(u)$, hence in a common isolated-contact group, or would use a bare requester isolated in $N(u)$. This proves simultaneous safety with $P-u$ and the lemma.

## 3. Count the no-contact set against every assignment

Retain $v,P,s,b$ and put $m=s+1$. For points $x$ outside $P+v$ write $a_x,t_x$ for bare and marked contacts to $P$, and $j_x$ for requests before offering the additional extensions. Thus $j_x$ includes the new bare rule and counts the two old halves as one. Set
$$
 H=\sum_{u\in P} b_u=\sum_x a_x,\qquad D_v=\sum_{y\in Y}(a_y-1)_+,\qquad
 R=\sum_x\left(3a_x+t_x+j_x+2[P+x\text{ safe}]+2[x\in Z]-4\right).
$$
The point estimate of 104 gives $R\ge2D_v$. Define
$$
 A=\sum_{u\in P}(m-|X_u|),\quad
 \epsilon=\sum_{u\in P}|X_u|-\sum_x j_x,\quad
 T=A+\epsilon+R=mh-\sum_x j_x+R .
$$
In particular $A\ge0$, $\epsilon\ge2p/3$. If $B_1,B_2$ count labels assigned exactly once and twice, then
$$
 2B_2=mh-A-B_1,\qquad H+\ell-z\le B_1+R+p. \tag{12}
$$
For the second inequality a point with one bare contact either goes singly to it or has slack at least one. At least two bare contacts give slack at least their number. A nonzero-contact extension goes singly if it has one mark, belongs to the $p$ if it has two, and has slack at least one for three or more.

**Reusable exchange bound.** A maximal safe row of size $t$ in a domain of rank at most $m\le13$ has total deficit at most $2t(m+1-t)$, with deficit $(4-w)_+$ on outside points of contact weight $w$. Use 104 §3 without exempting a centre. Each blocked point with weight below four gives the indicated charges to positions permitting its exchange. At one position take integral requesters and independent groups of half-requesters as in 104. The bound on a group of size $j$ is still $\alpha\ge j/4$ through thirteen by the six- and nine-vertex bounds. Thus total charge there is at most twice the number taken, at most $2(m+1-t)$.

For each $u$ the working rank of $Z\cup X_u$ is at most $m$. Every safe subset takes $P-u$ since $Z$ misses $P$ and $X_u$ works simultaneously. Put $a=m-|X_u|$ and extend $X_u$ to a maximal safe row by $i\le a$ members of $Z$. In this row $t=m-a+i$. Each added point can supply at most $2s$ weight inside $Z$ by neighbourhood safety. The weight from $Z$ to $X_u$ is therefore at least
$$
 4(z-i)-2t(m+1-t)-2si \ \ge\ 4z-2m-(2s+4)a.
$$
Summing over $u$, the supply from $Z$ to distinct recipients is at most $26z-4f_s(z)-2b$. The last term removes its bare contacts to $v$. A duplicated label sees at most $s$ members of $Z$ by neighbourhood safety. Thus
$$
 (4h-26)z+4f_s(z)+2b-2mh\le (2s+4)A+2sB_2 .
$$
Insert (12) and use $(s+4)\epsilon\ge sp$ for $0\le s\le5$. We get
$$
 (s+4)T\ge X+8D_v,\qquad
 X=(4h-26)z+4f_s(z)+2b+s(H+\ell-z)-(s+1)(s+2)h. \tag{13}
$$
In particular $2T\ge2(X)_+/(s+4)+3D_v/2$, using $T\ge2D_v$ when $X<0$. The slack $R$ is used only through this combined estimate.

**First projection.** The first contact inequality of 104 §2 with the actual assignment slack gives
$$
 8N+4m_v+2T
 \le 8+2(17+s)h+4(\ell+z)+4H-2\sum_{u\in P}\delta_u .
$$
Sum on the same $Q$. Use $\sum H=\sum h_vb_v$ and $\sum4m_v=6\sum h_v+2I$. The following expression, including a term summing to zero, bounds the local summand after reserving $6(s-b)$ and $3D_v/2$ on the left and discarding the separate nonpositive degree correction.
$$
 8+2(27-h)h+4(\ell+z)+4hb+6(s-b)
 +\tfrac9{10}(H-hb)-2(X)_+/(s+4).
$$

|$h$|8|9|10|11|12|13|
|---:|---:|---:|---:|---:|---:|---:|
|Upper bound|$29669/50$|$11209/20$|$3706/7$|$4977/10$|$466$|$861/2$|

To check this table, use $\ell=B(s,b)$ by monotonicity. Take $0\le b\le s$ and $b\le z\le\min(B(s,b),M_s^+)$. In $0\le H\le5h$ only the endpoints and the break $X=0$ need testing. Each entry is at most $(4748-255(h-8))/8$. Since $s-b=g_v+\delta_v$, this proves
$$
 \boxed{64Nq+255E+12D+48U\le4748q.} \tag{14}
$$

## 4. Pruning the whole bare row

Start now at $V=N(v)$, $d=|V|=d_v$, and put $T_v=N_{\rm bare}(v)$. In counting contacts into $V$ from points outside $V+v$, omit all marked contacts into $T_v$. These positions are isolated in $V$. Denote the resulting weight by $w_V(x)$ and put $F_v=\sum_x(w_V(x)-4)_+$.

**Pruning lemma.** For a maximum safe extension $V\cup J$ of $V$, $j=|J|$, the sum of deficits $(4-w_V(x))_+$ is at most
$$
 d M_{14-d-j}^+ +32j . \tag{15}
$$

Let $B$ be all individual extensions of $V$ and $\ell'=|B|$. The centre itself cannot extend $V$ since its link contains an edge. Every point of $B-J$ sees $J$. At most two see just a given $a\in J$ there, since two nonadjacent such points could replace $a$ jointly and a clique in $N(a)$ has size at most two. If there are two, both spokes to $a$ are marked by their triangle. To prevent adding either point, $a$ then needs a contact in $V$ witnessing a triangle with it. Therefore the contacts from $J$ to $B-J$ and to $V$ together number at least $2(\ell'-j)-j$. At most $16j-2\ell'$ nonextensions can see $J$ by the degree bound. Each nonextension has contact weight at least two even after pruning. The deficits of these points and all of $B$ cost at most $2(16j-2\ell')+4\ell'=32j$.

For a remaining nonextension of weight below four, charge the deficit as in 85 §2. A unique bare contact is charged one or two. Two marks closing a triangle charge one each. With three marks take a common endpoint of the edges they span. Omitted marks cannot block any individual exchange with $V$, and the point misses $J$. At a position any independent set of charged points can replace it in $V\cup J$, so has size at most $14-d-j$. They lie in a triangle-free neighbourhood. A point charged twice is isolated there by bareness and may be doubled into a disjoint edge without increasing independence. The small order ceilings now prove (15).

For $8\le d\le13$ and $0\le j\le13-d$ direct substitution gives
$$
 4+20d+d M_{14-d-j}^+ +32j\le290+16(13-d).
$$
Write $\eta_u=e_u+g_u+2\delta_u$ on $S$. Each $u\in P$ has total weight $18-\eta_u$, loses the spoke and contributes to a further loss of $2m_v$ across the row. Each other marked neighbour supplies at most 24. A bare neighbour in $S$ supplies at most eight after pruning and one in $Y$ supplies $2b_y-2$ at most. Starting with allowance 16 per neighbour gives
$$
 4N+F_v\le290+16\delta_v+h-2m_v-\sum_{u\in P}\eta_u
       +8g_v-8l_v+\sum_{y\in T_v\cap Y}2(b_y-9).
$$
Reverse the sum on $Q$. The $g_v,\delta_v$ terms are paid by $h_v\ge8$ and $2e_v+h_ve_v\ge11e_v$ by integrality. Hence
$$
 (4N-274)q+11E+8L+\sum_S F_v\le\sum_Y 2(b_y-9)k_y . \tag{16}
$$

## 5. The reverse paths and order 72

Assume $N\ge72$. For $y\in Y$ put $b=b_y$, $k=k_y$, $H=N_{\rm bare}(y)$. Each two-step path from $y$ to $v\in S$ with first edge bare and second edge either bare or in $Q$ supplies two units from $y$ into the pruned row at $v$. In particular $y$ cannot see $v$ and is outside the row. There are at least $8k$ paths with second edge in $Q$.

Suppose $b\ge10$. Let $c_0,c_1$ count points of $S-H$ with respectively zero and one bare contact into $H$. Since $H$ is independent, an independent family among the zeroes takes all of $H$. Thus $c_0\le17,8,3,0$ for $b=10,11,12,13$ respectively by $R(4,4)\le18$, $R(4,3)\le9$ and clique freedom. At each position the single-contact points there are independent and can replace it together. Hence, with $l(H)=\sum_{u\in H\cap S}l_u$,
$$
 c_1\le (14-b)(b-k)+l(H).
$$
The paths with bare second edge number at least $2(q-k)-2c_0-c_1$. After allowing four at each of $q-k$ possible endpoint rows, the contribution of $y$ to $\sum F_v$ is at least
$$
 (16k-2(2c_0+c_1))_+ . \tag{17}
$$

**The special case $b=12,k=3$.** Here $2c_0+c_1\le22+l(H)$. Otherwise the three zeroes form a triangle, since any nonadjacent pair takes $H$. At least 17 singles use the nine positions of $H\cap Y$. All nine are occupied and at least eight receive two each. Every zero must see at least one single at every double position. Otherwise the zero and the two singles replace that position to give fourteen. Consequently a double position cannot see a zero by bareness of both its spokes to the singles.

Every pair of zeroes needs a common neighbour in $H$ to block adding the pair, since their edge is marked. If such witnesses occurred only outside $S$ for a pair, there would be just one, a position with one single. That single misses both zeroes by bareness. Removing the unique witness and taking the pair and the single now gives fourteen. So each of the three pairs has a witness in $H\cap S$, necessarily distinct by clique freedom. Each zero has at least twelve neighbours in $S$, counting the two mates, two witnesses and eight distinct singles.

We record the short local calculation excluding this configuration. Every $Q$-link has minimum degree two and cannot be made bipartite by removing one edge, by the spoke-signing argument of 83 §1. Hence $m_v\ge h+1$. Indeed at equality with minimum degree two the link is a union of cycles. A single cycle component could be signed on its spokes separately after deleting those spokes, alternating along the cycle and choosing a flip for the one possible exception. At $h=8$ one even has $m_v\ge10$. A disconnected link on eight vertices with minimum degree two has a bipartite component unless there are two odd cycles of length at least five. In a connected link with nine edges the two fundamental cycles of a spanning tree cannot both be odd and edge-disjoint. If only one is odd delete its non-tree edge. If both are odd delete an edge common to both, leaving only even cycles since every cycle is a binary sum of the fundamental cycles.

At degree thirteen with twelve or more supported neighbours use the full row. Every supported neighbour off $P$ supplies at most 16 even without pruning. A bare one loses its spoke of weight two and a marked extra has total weight at most 17 before losing the spoke. The one possible exterior neighbour supplies at most 24. Thus $4N\le290+h-2m_v+8<288$ by the link bounds. All three zeroes must therefore have degree twelve and their entire neighbourhoods in $S$. If such a neighbourhood is maximal safe, the unpruned exchange bound gives
$$
 4N\le 4\cdot13+48+16\cdot12+h-2m_v<288 .
$$
Otherwise extend it by one point. The two mates of the centre have degree twelve, so each supplies two less than the previous allowance. On $P$ this follows from $\eta\ge2$. Off $P$ a bare neighbour of degree twelve has weight at most 16 before losing the spoke and an extra marked neighbour has weight at most 15. Thus
$$
 4N\le 4\cdot14+26+26+16\cdot12+h-2m_v-4<288 ,
$$
using 26 for the exchange and 26 for the added point. This proves the special case.

**Second projection.** In (17) use $2c_0+c_1\le B+l(H)$ with $B=2c_0^{\max}+(14-b)(b-k)$, replacing $B$ by 22 in the special case. For $10\le b\le13$, $0\le k\le b$, substitution gives
$$
 2(b-9)k-(16k-2B)_+\le 2k+8 .
$$
For $b<10$ no saving is required. The cost of the terms $2l(H)$ summed over $y$ is at most $8L$, since any $u$ with $l_u>0$ has at most four exterior bare neighbours. Apply (16) to obtain
$$
 \boxed{(4N-274)q+11E\le2K+8(N-q).} \tag{18}
$$

At $N\ge72$, (14) requires $140q\ge255\cdot16$, hence $q\ge30$. In (18) the left grows faster with $N$ than the right for fixed counts. At 72 it requires
$$
 12q+13E+2(U+L)\le576 .
$$
Thus $q=30$, $U+L\le4$ and $E=16$ (even without parity). Increasing $N$ by one costs $4q-8$, so $N=72$. But $K\ge130$ on 42 exterior points. In (11) each $k_y>3$ costs at least $6(k_y-3)$, whence $D\ge24$. This contradicts (14), which requires $12D+48U\le120$. This proves the theorem.

## 6. A proper support is necessary

For **every** minimal witness at the remaining orders the following ceilings hold. They exclude a spanning minimal witness, even if the marked component containing it spans.

|Order $N$|66|67|68|69|70|71|
|---:|---:|---:|---:|---:|---:|---:|
|Maximum $q$ allowed|53|52|50|49|48|47|
|Minimum exterior size|13|15|18|20|22|24|

First sharpen (15). In place of $M_a^+$ for $a=14-d-j$ one can take $C_a=\min(M_a^+,2a+2)$, giving $(2,5,8,10,12,14)$ for $a=1,\ldots,6$. Indeed each marked requester charged at a position $u$ sees another point of $V$ adjacent to $u$. If there are at most two possible such positions, use them as colours. A colour class is independent by clique freedom. Otherwise the marked requesters number at most nine since $u$ already sees the centre and at least three points of $V$. A triangle-free graph on at most nine points has size at most twice its independence plus two, by the small bounds in §1. Bare requesters are isolated and cost at most two each. This proves the claim without needing any restriction on $Q$ at the centre.

For $d=8,\ldots,13$ the saving from $290+16(13-d)$ over the maximum of $4+20d+dC_{14-d-j}+32j$ is respectively $30,24,18,10,2,0$. Write it as $r_d$. Every supported extra marked neighbour off $P$ supplies at most 16, saving eight. An exterior marked neighbour $y$ supplies at most $24-p_y$ since it loses its spoke and at least one marked contact inside $V$. Write $j_y$ for its marked degree into $S$. We can therefore subtract the row savings $r_d$ and eight per internal non-$Q$ neighbour, bare or marked, **in place of** the $8L$ term of (16). Since $r_d+8(d-8)\ge30$, these savings total at least $30q-8E-8\sum_Y(k_y+j_y)$. Consequently
$$
 (4N-244)q+3E+\sum F_v
 \le \sum_Y [2(b_y-5)k_y+(8-j_y)j_y]. \tag{19}
$$

At an exterior centre $y$ with $d_y\ge8$ the same pruning proof applies. The centre cannot extend its own neighbourhood, by a bare spoke or a triangle. Each position supplies at most 24, with the supported bare and marked ones saving respectively at least 16 and eight. Maximizing $4+28d+dC_{14-d-j}+32j$ gives 404, so
$$
 4N+16k_y+8j_y\le404.
$$
For $b=b_y\ge10$ subtract the unconditional contribution $(16k_y-4c_0^{\max}-2(14-b)b)_+$ from (17), using just $c_1\le(14-b)b$ and no special case. For smaller $b$ subtract zero. For $0\le k_y\le b$, $0\le j_y\le13-b$ with the preceding degree test when $b+j_y\ge8$, the resulting per-point upper bound is 87 at 66 and 67, and 84 at 68 through 71. Substitution in (19) gives the table. In particular if $Q$ spans, (19) already forces $N\le60$.

## 7. Consequences and first open case

The 66-vertex triangle-free graph of M. Kolodyazhny ([source](https://www.ramseygraphs.org/graph/3-14-66-1), [graph6](https://www.ramseygraphs.org/graph/3-14-66-1/graph6.g6)) is stored in [sixtysix.txt](sixtysix.txt). Two checks give independence thirteen. This uses no exact Ramsey value.

* At a smaller budget thirteen in a least failure, use the deficit $\max(0,M(13)-71)$. At any first failure with $C>13$, a return to budget thirteen leaving an unsignable subgraph must lose at least $M(C)+1-71$. Equivalently any return of loss strictly below the domain order minus 71 must hit every unsignable subgraph. These claims use [104 (10)](README.md).
* At $C=13$ comparison follows if $M(13)\ge71$. The strict deficit follows if $M(13)\ge72$. An arbitrary full-order unsignable domain at thirteen also needs $\Delta(13)\le10$ by returning a point with four independent marked neighbours, using comparison at twelve. For a first failure use $\Delta(13)\le9$. A loss strictly below $N-59$ leaves a signable restriction at twelve.
* In a tight sixteen-cut with smaller rank thirteen, 104 §7 forces a full-order unsignable thirteen-domain, possibly after adjoining one label. Hence $M(13)\le71$ and the other rank $a$ satisfies $M(a+13)=M(a)+M(13)+14$. Two ranks thirteen are impossible, since $M(26)\ge M(23)+13\ge163$ by the checked 150-point graph in 104 and the three-step gain, whereas $2M(13)+14\le156$. This uses neither global edge optimization nor any secondary bare objective.

There is also a large-partner exclusion in this last case. On the 66-point example (zero-based graph6 order), the following seven pairs together with the six singleton anchors induce just the indicated matching.
$$
 (13,24),(1,25),(27,38),(43,46),(18,49),(50,58),(53,60);
 \qquad 10,12,40,41,56,57 .
$$
Put $B=M(a)-28(a+1)$. If $B\ge6(a+1)$ and $B^3>112a^4(a+1)$, [89 §§4,6](https://github.com/Drefetr/open-math-agents/blob/124e15a2c18e23d1e6425cbbfcb5c98dfd05f4ea/RamseyRelative/Parallel/89-unequal/README.md) gives $M(a+13)\ge M(a)+66+14+6=M(a)+86$, strictly too large. Indeed the supply argument needs only seven witnessed edges. Each choice discards at most $4(a+1)$ labels from availability. In the absence of a four-cycle the available graph supplies at least $B^3/(8a^2)$ neighbour pairs at centres of degree at least three, exceeding the $14(a+1)a^2$ pairs that could also have a discarded common neighbour. Witnesses are tested on the full extremizer. At the end six independent anchors suffice. The matching and anchors used on the small side are verified directly.

**Hand-off to 111.** The first outstanding full-order test is $N=M(13)=66$. The first outstanding counterexample order at thirteen is 67. The numerical projections do not by themselves exclude these. For example $N=66,q=28,E=16,U=L=0,K=124$ allows 28 exterior counts of three and ten of four, giving lower bound 80 in (11). Taking $D=80$ passes (14) and the numerical inequality (18). This is only a scalar check. One next step is to keep the actual signed side edge counts on the one-point restrictions of order above 59. Every such side has independence at most twelve, and the same edge-floor recurrence applies there. No compatibility of the signings is assumed.

## 8. Checks and scope

The combinatorial extraction and transfer arguments are paper proofs. [thirteen.py](thirteen.py) computes the triangle-free floors both by minimizing over degree strings with a fixed sum and by testing the two adjacent degrees at each sum after checking convexity. It checks the continuous maxima and independently loops over integral extension, degree and excess counts, as well as the pruning and reverse constants. The graph6 file is read twice. One test checks common neighbours and extends independent sets in increasing order. The other tests all triples and applies pivoted Bron–Kerbosch to the complement as in 104 §8. Both count 69,092 maximum sets, with 420 graph edges.

[Thirteen.lean](Thirteen.lean) imports only Init. The theorem eliminate combines (12) with the contact supply and demand to give the scalar implication in (13). The theorem ceiling excludes $N\ge72$ from the mass identity, witness floors, projections and repeated-contact inequality at support 30. Its hypotheses are explicit. The support refinement in §6 is a paper result with arithmetic controls. The graph inputs and finite checks are outside Lean. Both proofs replayed with only propext, Quot.sound and, for ceiling, Classical.choice.

From the repository root with Python 3.12 and Lean 4.33.1 run

~~~bash
set -eu
p=RamseyRelative/Parallel/104-deficit
python3 -B "$p/thirteen.py"
out=$(mktemp -d)
cp "$p/Thirteen.lean" "$out/"
(
  cd "$out"
  export LEAN_PATH=.
  lean -j2 -DwarningAsError=true -o Thirteen.olean Thirteen.lean
  leanchecker -v Thirteen
  leanchecker -v --fresh Thirteen
)
~~~

This continuation starts at a271b6e440239b7359a351402ae13a7ff285dc94 on research/rr-104-deficit, directly above the original reference 87c8681278f2e15bf684953322c1deff75651eba. The refreshed source still matched that reference. No other Round 8 branch was used.
