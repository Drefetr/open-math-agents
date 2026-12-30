# 124 · Cutting the paid exterior

These are paper proofs. The strengthened cut bound (6) in §5 excludes the entire old boundary $|P|=m+1$. At the new boundary §7 strengthens the necessary odd-cycle test and rules out the particular guard of §6 by counting the right contacts. Section 8 gives a replacement using the family of possible right projections. Section 9 constructs such transversals by a two-literal clause test. Section 10 reduces contradictions caused by the returning top to single vertices and pairs, then changes the auxiliary host to avoid conflicting pairs. The cut uses crossing bare edges and triangles, allowing marked edges between the blocks. Section 4 starts a Trace argument without knowing the rank sum.

Use the [joint repair base](https://github.com/Drefetr/open-math-agents/tree/6c673c32fa0c636a110600bbd9a2e112e86d5bea/RamseyRelative/JointRepair). Work at a least failing cap $C$, order $M(C)+1$, minimizing marks globally there. Graphs are finite, simple and $K_4$-free. An edge in a triangle is marked. Safety forbids triangles and unmarked (bare) edges. All ranks $\rho$ and tops use **ambient** safety. On restriction, intrinsic safety implies ambient safety, since surviving marks have surviving witnesses. We use smaller-cap induction only for order. Write $M(i)=R(3,i+1)-1$, $M(0)=0$, $\Delta_j(C)=M(C)-M(C-j)$.

We use the ordinary free Ramsey merge
$$
 M(i+j)\ge M(i)+M(j)+\min(i,j)+1
 \quad(i,j\ge1,\ \max(i,j)\ge3)
$$
and $\Delta_3(C)\ge13$. We may take $C\ge13$. No labelled structure is passed to a Ramsey extremizer.

## 1. Testing seven first

In [Trace §§1–5](../../JointRepair/Trace.md) take two blocks of actual ranks $a\le b$, $a+b=C+1$, and $s=a-2$ other points. Seven crossing bare edges or triangles covering every pair of tops require at failure seven disjoint constraints. On each side of rank $i$ write $c=|\text{side}|-M(i-1)$. The cost pairs are $(4,4),(3,5)$ up to equal-rank symmetry. In particular **no two vertices on either side can hit all its tops**. Deleting them would bound its order by $M(i-1)+2$. More generally a compulsory root rules out failure even for an unlimited cover at these parameters, by Trace (1).

Here is a further test on the unequal pattern. On the smaller side take the union $F$ of the seven parts. Every five indices occur together, so $F$ induces a triangle-free graph with every edge ambient-marked. Two disjoint independent triples in $F$ would give two adjacent fresh sites with those respective rows. Each triple uses three different indices (a double part is an edge), hence meets every top. The sites have only bare edges and preserve the rank bound on the induced host. This contradicts the deficit one. Thus **all parts there are singletons**, and their graph is $K_{2,5}$ minus a matching or a pentagon with one vertex replaced by three independent twins. This applies the packing proof of [65 §6](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md) (every triangle-free eight-set packs two triples, with the stated classification on seven). It requires no signing. For instance even one triangle doubled on the smaller side eliminates the unequal pattern. We do not exclude every abstract seven-cover.

## 2. A cut that preserves the guard witnesses

Assume the full bare five-tip situation of [Bare §§1–2,5](../../JointRepair/Bare.md) and [Guard §3](../../JointRepair/Guard.md), including the paid returns. In [MixedRows](../../JointRepair/MixedRows.md) this needs the actual disjoint pairs in one link, the specified minimum rows and the bare configuration. A list of prices alone supplies none of these incidences.

The paid exterior $D$ misses fifteen labels. In Guard notation
$$
 D=W_0\sqcup X\sqcup U\sqcup A\sqcup Q\sqcup\{p\},
 \quad U=B\sqcup H_0\sqcup J,\quad H=H_0\cup J\cup\{p\}.
$$
Here $W=W_0\sqcup X$, $X=W\cap N(U)$, $W_0$ is anticomplete to $U$, and $H$ is independent. Put $r=\rho(W_0)$, $g=\rho(U)$, $q=C-4$ and use Guard's common-witness maximum $g_*$ across the two shores of $U$. Write $d=q-r-g_*\ge g-g_*\ge0$. For every independent guard $I\subseteq W$ there is a top
$$
 T_I=E_0\cup\{p\}\subseteq D,\quad |T_I|=q+1,
 \quad T_I\cap(A\cup Q\cup I)=\varnothing,\quad |T_I\cap U|\le g_* . \tag{1}
$$
Indeed Bare gives the intrinsic selection with simultaneous witnesses, and $y,l,v$ always return. Also $w$ returns along with them when $H$ is missed.

Partition $D=L\sqcup R'\sqcup P$ with $H\subseteq R'$. Require **no crossing bare edge or triangle** between $L,R'$ in their union, using ambient marks. Equivalently every two safe selections there combine. In particular any marked edges across the cut without a surviving crossing triangle are harmless. Define
$$
 i=\rho(L),\qquad
 j=\max_{S\subseteq R'\ {\rm ambient\ safe}}\big(|S|+[S\cap H=\varnothing]\big).
$$
Then $i+j\le C-3$ by the paid returns. Assume $m=\min(i,j)\ge1$ and $\max(i,j)\ge3$.

**Cut theorem.** In general a failure needs $|P|\ge m+1$. If some point of $P$ lies in no triangle spanning both remaining blocks, it needs
$$
 |P|\ge m+2. \tag{2}
$$
An empty $P$ is impossible. If there are distinct $z,z'\in P$ such that adjoining $z$ on the left preserves $i$ and adjoining $z'$ on the right preserves $j$ (same weighted definition), failure needs $|P|\ge m+3$.

**Proof.** On the right add a site seeing precisely $H$. Its spokes are bare and its order contribution is one. Its intrinsic safe cap is at most $j$, by projection, including when some old edges become bare. The left induced host has cap at most $i$.

If $i+j=C-3$, consider the condition
$$
 \text{some }z\in P\text{ lies in no triangle with one vertex in each of }L,R'. \tag{3}
$$
Such a $z$ is blocked on at least one side. Otherwise take increasing selections through $z$ on both sides. Removing $z$ gives selections attaining the two old bounds, with the right bonus unchanged as $z\notin H$. The cut test excludes all crossing constraints away from $z$ and (3) excludes a crossing triangle through it. The union including $z$ is safe and has weighted size $C-2$, impossible by the paid returns. Count $z$ on a blocked side, installing the site as before. With two certified blocked points count both separately, with no condition (3) and no need for them to combine. With slack $i+j<C-3$, one may simply increase one budget by one and put any one point there. This does not lower the merge bonus.

Precisely, let $k=2$ for the two certified points, $k=1$ for one certified point, (3), or slack with $P$ nonempty, and $k=0$ otherwise (use the largest applicable value). The order calculation is
$$
 |G|\le 15+|P|-1-k+M(C-3)-m-1
       \le M(C)+|P|-m-k .
$$
Thus the exact general statement is
$$
 \boxed{|P|\ge m+k+1.} \tag{4}
$$

## 3. An application to all distributions of the contact set

Split $X=X_L\sqcup X_R\sqcup P$. Take
$$
 L=W_0\cup X_L,\qquad R'=U\cup X_R\cup A\cup Q\cup\{p\}.
$$
This leaves the two paid pairs for restoration and accounts for every other label in the fifteen-point loss. Check the crossing test of §2. One way to generate these cuts is to assign $X$ to either side, list crossing constraints, then hit them by points of $X$. If a listed constraint has no such point this particular procedure fails. There is no restriction on the number hit per point.

Always $i\ge r$ and $j\ge g_*+1$: a witnessing selection for $g_*$ takes $p$ as well. Indeed $p$ misses its own independent shore and every selected neighbour in $B$ has a witness with it. There is no triangle through $p$ on those labels. Hence for $r\ge1$ (the witness uses both shores) **every such cut** costs at least $1+\min(r,g_*+1)$ deleted contacts, increased by one under (3).

Here is a stronger application when $X_L\cup P$ is independent. Use that entire set as guard. Equation (1) survives the cut and forces
$$
 i=r,\qquad j=q+1-r=g_*+1+d,\qquad
 |T_I\cap X_R|\ge d . \tag{5}
$$
Indeed the left projection is confined to $W_0$, and the sum of the budgets is at most $q+1$. Both projections attain their budgets. This holds for **every** independent guard containing $X_L\cup P$, with its own witness. In particular at $d=0$ either the witness spends points in $X_R$ or it gives simultaneous maxima on $W_0,U$ ($g=g_*$). If $X_R$ is empty only the latter is possible. At $d=1$ the right side has gained a whole unit even if $g=g_*+1$. At $d=1$, if $X_L\cup P\cup\{x\}$ is independent for each single $x\in X_R$, then at least two different right contacts are available to the witnesses, by guarding one of them. More generally no independent extension can leave fewer than $d$ right contacts unguarded. Nothing here says all guards have a common top.

For example, **even with unrestricted incidences inside $X_R$**, at $d=1$, $r\ge g_*+2$, an independent $X_L\cup P$ and at most $g_*+2$ deleted contacts suffice for comparison. With (3) even $g_*+3$ suffice. This conclusion allows either cause of the lost unit and uses neither signability nor a lower bound on the size of an unsignable component. It also applies when the initial crossing list is much longer than seven.

Before the improvement in §5, (4) leaves a boundary at $|P|=m+1$. Every deleted point would have to complete a triangle across the cut. In fact each must increase both budgets, or it could be counted once. For **every pair** of increasing selections through that point a triangle through it must occur, by the proof of (3). This gives a containment cover on the two enlarged sides with the common point identified. These overlapping sides are not a Trace partition.

### The corresponding disjoint crossing cover

Under (5) the ordinary right rank is exactly $j$, witnessed by $T_I$ meeting $H$. Put $y,l,v$ with $L$ and $w$ with $R'$. The actual ranks are $i+3,j+1$: the three paid roots always return, and $w$ returns alone by its paid pair. The upper bounds follow by deleting the roots. Every top contains its assigned roots. Every right top meets $H$ by the weighted bound (otherwise its old part scores $j+1$). Thus the triangles $vwh$ for $h\in H$ cover **all** top pairs, and even one product suffices in Trace's common-point version, with points $v,w$. This last compression is a product, not a claim that one triangle occurs universally.

Sort these ranks as $a,b$. Their sum is $C+1$, and $s=11+|P|$. Whenever $a\ge13+|P|$ we have $s\le a-2$ and one product is within $\max(t+4,2t+1+[a<b])$, $t=a-s$. Alternatively for a literal seven-triangle list the common edge rules out the disjointness required in §1. The direct order calculation (4) works well beyond this leftover range and does not invoke Trace there.

## 4. Starting with uncertain ranks

Here is a separate way to use the guard top on more general splits, including ones distributing the other eleven labels. Let two initial blocks and $s$ leftover points be given. Protect the portions of **one** safe selection in the blocks, each of size at least $m\ge4$. One may use $T_I\cup\{y,l,v\}$ from (1), of size $C$. Let $f$ be the number of crossing constraints in the two blocks. It suffices to list constraints covering every unsafe union of internally safe sets, a stronger promise than covering just current tops.

**Sweep criterion.** If $s\le m+1$ and $s+f\le m+4$, comparison holds, regardless of the initial rank sum.

Indeed if the sum is at most $C$, both ranks are smaller and the ordinary merge pays for $s$. Otherwise while the sum exceeds $C+1$ remove an unprotected vertex of a remaining constraint to the leftover set. Such a constraint exists by taking tops, and the protected selection cannot contain it. The rank sum drops by at most one per removal, and the list remains valid by ambient safety. Thus the process reaches exactly $C+1$. Sort the final ranks $a\le b$, write $s',f'$ for the new counts. Then $a\ge m$, $s'+f'\le m+4$. For $s'\le a-2$ apply Trace directly since $f'\le a-s'+4$.

For larger leftovers one needs a separate argument. Put $c_1,c_2$ equal to the two orders minus $M(a-1),M(b-1)$ respectively. The free merge of [107 §1](https://github.com/Drefetr/open-math-agents/blob/b5aa8ef152de1347b0387403227c4d233e8f4421/RamseyRelative/Parallel/107-balanced/Reuse.md) gives $M(C)\ge M(a-1)+M(b-1)+a+5$. Failure implies $c_1+c_2\ge a+6-s'$. But the two hitting numbers on traces of whole parts sum to at most $f'+1$: take a shortest left trace, which hits the right family, and use its complement plus one of its indices to hit the left family. Each hitting number bounds its cost from above by deleting representatives and applying smaller-cap comparison. This contradicts $s'+f'\le a+4$. This argument uses no positivity of the costs.

At $s=m-2,f=7$, if the sum already equals $C+1$, §1 applies when $a=m$ and Trace settles $a>m$. If the sum is larger, **any unprotected point on two listed constraints** can be removed first, saving one unit beyond the usual count and giving the sweep criterion. In particular for the guard top one can try different independent guards to free a repeated contact. The first unresolved case for this procedure is a tight count with no such saving and no increase in the smaller rank floor. We have no proof that local repair failure forces a cheap cut, or excludes the remaining seven patterns.

## 5. The tight cut is impossible

**Theorem.** In every cut of §2, $|P|=m+1$ is impossible, including when every deleted point completes a crossing triangle. In fact put $b=\max(i,j)$ and define
$$
 \beta=\begin{cases}
 1 & m=1,2,\\
 [b>m]+[b\ge m+3] & m\ge3 .
 \end{cases}
$$
Let $k_0$ count points that can be put back on blocked sides, at most one per side and with distinct points, as in §2. Use zero if none can be put back. Then
$$
 \boxed{|P|\ge m+2+\beta+k_0.} \tag{6}
$$
Equality requires $i+j=C-3$. In particular in (5) with $d=1$ and $r>g_*+2$ one needs at least $g_*+5$ deleted contacts, even without (3).

**Free Ramsey calculation.** The extra unit comes from allocating the three unused ranks *before* the merge. We claim
$$
 M(C)\ge M(m)+M(b)+m+15+\beta. \tag{7}
$$
For $m\ge3$, [110 §1](https://github.com/Drefetr/open-math-agents/blob/c49d28aa29e230de06c724853e5eb024c332f4fe/RamseyRelative/Parallel/110-prepared/README.md) gives prepared graphs of ranks $m+2,b+1$ and orders at least $M(m)+8,M(b)+4$. Indeed promotion at $m$ gives $M(m+1)\ge M(m)+4$, and promotion at $m+1$ starts afresh from the maximum there. Now use the prepared double merge. Its bonus is $\min(m+2,b+1)+2$, giving
$$
 M(m+b+3)\ge M(m)+M(b)+m+15+[b>m].
$$
If $b\ge m+3$, instead merge $m+3,b$ by the ordinary rule. The three-rank gain at $m+3$ is at least 13: use the uniform three-rank construction for $m\ge3$ recorded in [94, Bridge](https://github.com/Drefetr/open-math-agents/blob/87c8681278f2e15bf684953322c1deff75651eba/RamseyRelative/Parallel/94-synthesis/Bridge.md) and [111, Bridge §2](../111-synthesis/Bridge.md). This gives $13+(m+4)=m+17$. For the small inputs $m=1,2$ use $M(1)=1,M(2)=5$ and $\Delta_4(C)\ge18,\Delta_5(C)\ge23$ respectively from [103](https://github.com/Drefetr/open-math-agents/blob/3c293b9f7710ee01f42ce5e93659e3fe4d2c6242/RamseyRelative/Parallel/103-incidence/Pairs.md), since $b\le C-m-3$. In every case slack in $i+j\le C-3$ makes (7) strict, by strict growth of $M$ (add an isolate).

**Host calculation.** The two induced hosts, with the $H$ site on the right and the $k_0$ blocked points restored, have total order $|G|-14-|P|+k_0$. Smaller-cap comparison bounds this by $M(i)+M(j)$. Substitution of (7) proves (6). Equality forces both working hosts individually to attain their order bounds. There is no assertion that they are prepared. Neither guard variation nor a blocked point is necessary to settle the old boundary.

## 6. Varying guards at the next boundary

Consider $|P|=m+2+\beta$ in §5. Both original working hosts are full, of orders $M(i),M(j)$ including the site on the right, and $i+j=C-3$. No point of $P$ is blocked. The following two tests strengthen the crossing-triangle condition at this boundary.

### Choosing forbidden neighbours independently on the two sides

Fix $z\in P$. On each side $S=L,R'$ form the graph $K_S=G[N(z)\cap S]$. Choose any union of bipartite components of $K_S$ and one shore of each chosen component to forbid. An isolated vertex may always be forbidden. There exists a top of that side (weighted on the right) avoiding the forbidden vertices and admitting $z$ in ambient safety.

Indeed add a new site to the full working host, seeing all vertices of $K_S$ except the *opposite* shores of the chosen components. It misses the old $H$ site if present. Its row is triangle-free by clique exclusion. No old edge promoted by it was ambient-bare, since $z$ was a witness, and the $H$ spokes remain bare. By smaller-cap comparison the enlarged host must have an intrinsically safe selection exceeding the old budget. Without the new site every selection still projects within the budget, so the selection uses it and attains the old budget on removal. On the right interpret selection of the $H$ site by the bonus; the weighted size cannot exceed $j$. Forbidden vertices have bare spokes and are absent. All ambient bare contacts of $z$ are isolated in the link and have bare spokes as well. Every link edge either meets a forbidden vertex or has both ends copied, so no selected pair can complete a triangle with $z$. This proves the assertion.

Consequently the crossing edges between $K_L,K_{R'}$ cannot all be covered by such shore choices: the two resulting tops would combine through $z$ and exceed $C-3$ with the bonus. In particular **some nonbipartite component of the full link on $L\cup R'$ must contain a crossing edge**. Otherwise choose one global colour in each crossing component and restrict it to the two sides. This test works for every $z$, independently of (5).

### Forcing a specified contact with the Bare guard

Now assume the split and independence in (5), and $d\ge1$. Fix $z\in P$ and choose $Y\subseteq X_R$ of size at most $d-1$. Suppose
$$
 I_0=X_L\cup(P\setminus\{z\})\cup(X_R\setminus Y)
$$
is independent. For **every** $F\subseteq W_0$ with $I_0\cup F$ independent, apply (1) with that guard. Outside $U\cup\{p\}$ the witness needs at least $r+d$ labels, and it has at most $r$ in $W_0$ and at most $1+|Y|$ elsewhere. Thus $|Y|=d-1$, all of $Y\cup\{z\}$ occur, and the $W_0$ projection is an $i=r$ top admitting $z$ and missing $F$. The case $|Y|<d-1$ is already impossible. This replaces the guard containing $z$ by one which forces $z$ into the witness.

For any right shore choice as above, let $B_z$ be the vertices of $W_0\cap N(z)$ with a neighbour in the unforbidden part of $K_{R'}$. Then
$$
 \boxed{I_0\cup B_z\text{ cannot be independent}.} \tag{8}
$$
Otherwise take $F=B_z$ and combine that left projection through $z$ with the right top from the site argument. All possible crossing triangles through $z$ have been excluded. This contradicts the weighted cap. The guard witness itself has only $j-1$ points on the right including $p$, so the independent choice of a right top matters.

For example at $d=1$ suppose $X-\{z\}$ is independent. Choose $Y=\varnothing$. Even with all right neighbours left unforbidden, if the crossing triangles through $z$ on $W_0,R'$ use only a single left endpoint, it must see a member of $X-\{z\}$. More generally an independent set of such endpoints anticomplete to $X-\{z\}$ suffices for comparison. This argument uses the freedom to guard vertices of $W_0$ adjacent to $z$, which was unavailable while guarding all of $P$.

The argument for (8) is conditional. The next section shows why its particular choice of guard cannot settle the increased boundary.

## 7. What survives the guard test at equality

Throughout §§7–8 assume $|P|=m+2+\beta$. The working hosts are full as in §6. There are two different restrictions here. First, one can discard part of the link before testing it for odd cycles. Second, in the contact split of §3 the particular guard $I_0$ of §6 is **always impossible**. This is a restriction on the proposed proof by guard variation. It does not by itself eliminate equality.

### Only internally supported link edges matter

Fix $z\in P$. On each side $S=L,R'$ keep the vertices of $K_S$ from §6 but retain only edges having a common neighbour **in $S$**. Call this graph $J_S(z)$. Keep *all* edges between the two links. A crossing edge is precisely a pair that would form a triangle through $z$. The $H$ site cannot support a link edge because $H$ is independent.

**Claim.** One shore per chosen bipartite component of each $J_S(z)$ cannot cover all crossing edges. This includes the option to forbid all isolated vertices. In particular after the pruning there must still be a nonbipartite component containing a crossing edge. Both sides must have an internally supported link edge for every $z$. Thus neither induced side may be triangle-free.

**Proof.** On either side let $F$ be the forbidden shores, $O$ the opposite shores. In the working host erase every internally unsupported link edge incident to $F$. Each erased edge was intrinsically bare and ambient-marked via $z$. Erasing destroys no triangle. Now attach a site seeing exactly $V(K_S)\setminus O$, missing the $H$ site. This is a triangle-free row by clique exclusion in the original host. All spokes to $F$ are bare since all remaining link neighbours there lie in $O$. Every ambient bare contact of $z$ is isolated in the original link and gets a bare spoke as well.

The host plus the new site has an intrinsic selection above budget. Even after the erasures, its old projection is ambient-safe: no old triangle was lost, no ambient bare edge was erased, and any edge promoted by the new site was ambient-marked via $z$. The old $H$ spokes stay bare. Thus the selection uses the site and gives a top avoiding $F$, weighted on the right. It admits $z$. Indeed every original link edge meeting $F$ is avoided. Among the others, an edge missing $O$ has both ends copied, while one touching $O$ is unsupported (all supported neighbours of $O$ lie in $F$), was retained and stays intrinsically bare. These cases cover all edges, including unsupported edges between different components.

Combine the two tops through $z$ as in §6 to prove the claim. A bipartite crossing component would permit covering its crossing edges by one global colour restricted to both sides. If either $J_S(z)$ had no edges we could forbid that entire side of the link. In particular a pentagon across the cut with no other edges in its full link component ceases to be an obstruction as soon as even one internal edge lacks support on its own side.

### Size of the right contact set

Use the contact split of §3. In fact the following count needs only $i+j=C-3$ and the right order $M(j)$, without independence of $X_L\cup P$. Write $T=J\cup Q$, $|T|=4$. Then
$$
 \rho(X_R)\le j-3,\qquad |H_0|\le j-2,\qquad
 |A|\le j-5,\qquad |B|\le j-4. \tag{9}
$$
Combine an $i$-top on $L\subseteq W$ with any safe selection on $X_R$ by the cut. All six roots return on $W$, giving the first inequality. With $H_0$ instead, the only possible active crossing on this selection is $vw$, so five return. Here we used the old three-row exterior of Bare §1, where the three pairs return separately and the only active crossings are $uy,xl,vw$. Finally $A\cup T$ lies in the neighbourhood of $u$, and $B\cup T$ in that of $x$. Both are ambient-safe on the right: neighbourhoods are triangle-free and each internal edge has the centre as a witness. Moreover $p$ misses all of $A\cup T$ since $up$ is bare. Thus $A\cup T\cup\{p\}$ is safe, giving the extra unit and $j\ge5$.

Count $A,B,H_0,T,p$ and the site in the full right host. This gives
$$
 |X_R|=M(j)-6-|A|-|B|-|H_0|\ \ge\ M(j)-3j+5.
$$
For $j\ge4$ we use $M(j)\ge5j-8$. At $4,5,6,7,8$ use $13,17,22,27,35$ from the small lower inputs of [111](../111-synthesis/Additional.txt), including $M(7)\ge27$ recorded in [94, Bridge](https://github.com/Drefetr/open-math-agents/blob/87c8681278f2e15bf684953322c1deff75651eba/RamseyRelative/Parallel/94-synthesis/Bridge.md). At $9$ through $13$ use the achievable row of [Domains](../111-synthesis/Domains.md). Thereafter split into floor and ceiling halves. The ordinary bonus is at least eight, paying for the second subtraction of eight. Therefore
$$
 \boxed{|X_R|-2\rho(X_R)\ge M(j)-5j+11\ge3.} \tag{10}
$$
Even deleting two points cannot leave a union of two ambient-safe sets. More generally if deletion of $h$ points suffices, we need $h\ge M(j)-5j+11$. This also proves a deficit away from equality: when $i+j=C-3$ and such a deletion exists, the right working order falls short of $M(j)$ by at least $(M(j)-5j+11-h)_+$, which adds to the lower bound $m+2+\beta$ on $|P|$ by (7).

In particular $j\ge7$: at $j=5,6$ the lower bound $M(j)-3j+5$ gives at least $7,9$ contacts respectively, while smaller-cap comparison on $X_R$ gives at most $M(j-3)=5,8$ respectively. Here $M(3)\le8$ follows since a triangle-free graph on nine vertices of independence at most three has maximum degree three and minimum degree three (the non-neighbours of any vertex have independence at most two), violating parity.

In §6 the independent $I_0$ would make $X_R\setminus Y$ independent, while the forced selection contains all of $Y$. This contradicts (10). In particular the single-contact example there never reaches the new equality, regardless of the link. At $d=1$ every $X-\{z\}$ with $z\in P$ already contains a graph that cannot be made bipartite by deleting two points.

## 8. A guard using only the relevant right tops

There is a way to combine the pruned link and guard tests without the impossible two-set cover. Assume (5). Define $\mathcal T$ on $R'$ to consist of all $j$-sets intrinsically safe **in $D$** that contain $p$, avoid $A,Q$, meet both $B$ and $H_0\cup J$, and satisfy Bare §5's simultaneous common-neighbour condition in $D$. Every member uses at least $d$ points of $X_R$, since it uses at most $g_*$ of $U$. The family is nonempty by (5). This definition takes a superset of all possible full right projections of the guard witnesses.

Fix $z\in P$ and a forbidden choice on $J_{R'}(z)$ as in §7. Let $B_z$ contain exactly the $W_0$ neighbours of $z$ adjacent to some unforbidden right neighbour of $z$. For every $K\subseteq X_R$ we have the following implication:
$$
 X_L\cup(P\setminus\{z\})\cup K\cup B_z\ \text{independent}
 \quad\Longrightarrow\quad
 \exists S\in\mathcal T,\quad S\cap K=\varnothing . \tag{11}
$$
Indeed guard the displayed union. If the right projection has size $j$ it supplies $S$. Otherwise the left projection must have size $i$ and $z$ must occur, since $i+j=q+1$ and no other point of $P$ is available. The left projection lies in $W_0$, admits $z$ and avoids $B_z$. Now take the independently obtained right top admitting $z$ from §7. There can be no crossing triangle through $z$, contradicting the paid cap. This proves (11) for every permitted choice, without assuming that two guards produce the same witness.

There is a sharper version. For **each** weighted right top $V$ admitting $z$ define
$$
 D_z(V)=L\cap N(z)\cap N(V\cap N(z)),
$$
where $N$ of a set means the union of its open neighbourhoods. Section 7 supplies such tops with the stated shore exclusions. If $K\subseteq X_R$ hits every member of $\mathcal T$, then
$$
 (P\setminus\{z\})\cup K\cup D_z(V)\quad\text{contains an edge}. \tag{12}
$$
Otherwise guard just this union. The same count now leaves an $i$-top anywhere on $L$, which suffices because $D_z(V)$ covers every left endpoint needed for this particular $V$. The left top combines through $z$ with $V$, a contradiction. In fact $D_z(V)\subseteq W_0$ here since $X_L\cup P$ is independent. Thus (12) saves the cost of guarding $X_L$ and only asks to avoid actual selected right neighbours.

For example, suppose $\mathcal T$ has a compulsory contact $x\in X_R$. For each $z\in P$ such that $x$ misses $P\setminus\{z\}$, every such $V$ must leave $D_z(V)$ containing an edge or meeting the neighbourhood of $(P\setminus\{z\})\cup\{x\}$. In particular if $x$ sees exactly one point of $P$ this tests precisely that point. This applies even when other right tops omit $x$. More generally (12) tests independent transversals of the entire restricted family, allowing arbitrarily many unused contacts.

The remaining case has a large right contact set, internally supported links on both sides as required in §7, and no transversal forbidden by (12). We do not know that such a transversal exists. The argument does not exclude equality in general.

## 9. Constructing the transversal from the two links

Use the equality and contact split of §8. Here is a sufficient test for the independent transversal in (12). It uses two different graphs on the right. The **full supported link** produces a top for the recombination. A smaller graph describes conflicts with $z$ that an eligible top can actually contain. This distinction permits an exclusion even when both supported links are connected and nonbipartite.

Fix $z\in P$. Write $N_L,N_R$ for its neighbours in $L,R'$ and $P^-=P\setminus\{z\}$. Let $E\subseteq N_R$ contain every vertex of $N_R$ used by any $S\in\mathcal T$. One can always take
$$
 E=N_R\setminus(A\cup Q).
$$
Let $F$ be a graph on $E$ consisting of link edges and containing every edge of $G[S\cap N_R]$ for every $S\in\mathcal T$. The simple choice is $F=G[E]$. Even an edge unsupported in $R'$ must be included if it can be used: $z$ itself is a witness in $D$. We can shrink $E,F$ without listing the tops. For a singleton or edge to be used, it must be possible to add $p$, some $b\in B$ and some $h\in H_0\cup J$ to it (allowing coincidences) with the union intrinsically safe in $D$, and $b$ sharing a neighbour in $D$ with each of $p,h$ separately. This is necessary by restriction of a member of $\mathcal T$. Failure of this test permits omission.

Choose forbidden shores $F_L,F_R$ in $J_L(z),J_{R'}(z)$ respectively as in §7. Define two sets of endpoints using **all** crossing edges:
$$
 D^*=N_L\cap N(N_R\setminus F_R),\qquad
 Y=E\cap N(N_L\setminus F_L).
$$
On the right require a set $K$ with the following properties:
$$
 \begin{aligned}
 &K\subseteq E\cap X_R,\qquad
 Y\cup\{y\in E:zy\text{ ambient-bare}\}\subseteq K,\\
 &K\text{ covers every edge of }F,\qquad
 P^-\cup D^*\cup K\text{ is independent in }G .
 \end{aligned} \tag{13}
$$

**Theorem.** A solution of (13) constructs an independent transversal of $\mathcal T$ satisfying the guard conditions for (12), and hence proves the order comparison.

By §7 take a left top $T$ admitting $z$ and missing $F_L$. If $S\in\mathcal T$ misses $K$, it admits $z$: every possible selected bare contact was required in $K$, and a pair completing a triangle was covered by $K$. The sets $T,S$ combine by the cut. Any triangle in their union with $z$ must cross, and its right endpoint would lie in $Y$, impossible. This would give $i+j+1>C-3$ in $D$. Thus $K$ hits **every** $S$.

Independently take a weighted right top $V$ admitting $z$ and missing $F_R$ by §7. Now $D_z(V)\subseteq D^*$. The last requirement of (13) contradicts (12). Equivalently, guarding that independent union forces $z$ and a left top missing $D^*$, which combines through $z$ with $V$. The first left top and this last one can differ. In particular the right top used for recombination need not be eligible.

### How to check the test

For the simple choice $F=G[E]$ and fixed shores, $K$ must take exactly one end of each edge. Thus each nontrivial component must be bipartite and one colour class must contain all required vertices there while avoiding every unavailable vertex. A vertex is unavailable if it is outside $X_R$ or sees $P^-\cup D^*$. Check independence of $P^-\cup D^*$ separately. On isolated vertices take just the required ones. This gives both directions of the test.

Even with the smaller $F$, the simultaneous search over both shore choices and $K$ uses only clauses of at most two literals. For each bipartite component use a Boolean orientation to forbid one of its shores, so membership in $F_L,F_R$ is a literal. One may always choose a shore rather than skip the component, since enlarging either forbidden set only shrinks the demands. Forbid isolated vertices and use constant false on nonbipartite components. Introduce membership variables $k_y$ for $K$ and $d_x$ for a superset of $D^*$. For every crossing edge $xy$ with $x$ on the left impose
$$
 (y\in F_R)\lor d_x,\qquad
 (x\in F_L)\lor k_y\quad\text{if }y\in E
$$
where the first clause applies regardless of $E$. Set $k_y$ false for vertices outside $X_R$ and require the bare contacts. Add $k_y\lor k_{y'}$ for edges of $F$. For every host edge among candidates prohibit taking both ends, including edges omitted from $F$, and prohibit any candidate seeing $P^-$. These clauses are equivalent to feasibility: a solution may shrink the selected left set to $D^*$, and conversely (13) gives an assignment using that set. No finite enumeration is needed.

### A surviving odd-cycle pattern that is excluded

Suppose the only crossing edge in the link of some $z$ is $xy$, with $x\in L$, $y\in A\cup Q$, and $x$ missing $P^-$. By §7 both endpoints must lie in nonbipartite supported components on their own sides; otherwise one can forbid an endpoint. Nevertheless for $E=N_R\setminus(A\cup Q)$ we have $Y=\varnothing$ and $D^*=\{x\}$. No point of $E$ sees $x$. Thus equality requires at least one of the following:

* $G[E]$ has an odd cycle.
* Some component cannot put all ambient bare contacts of $z$ on one shore and all points outside $X_R$ or seeing $P^-$ on the other. This includes a required isolated vertex which is unavailable.

Indeed otherwise the indicated shores give (13). For example let the entire right link be a supported pentagon $y,a,b,c,e,y$ with $y\in A$, $b\in B$ and $a,c,e\in X_R$, with $a,c$ missing $P^-$. The left link may itself be a supported pentagon through $x$. No vertex on either pentagon can be forbidden by §7. Yet deleting the ineligible $y$ leaves the path $a,b,c,e$ and $K=\{a,c\}$ works. All five right spokes are marked by the cycle. The unique crossing edge forces $x$ to miss $K$. This is a conditional exclusion of a link pattern, with no claim of a realizing failure.

### Allowing the guard to depend on the returning top

There is a useful relaxation of the $D^*$ requirement. Keep $F_L,F_R$ as above. In place of $D^*$ take
$$
 D(I)=N_L\cap N(I)
$$
for each maximal independent set $I$ of the **original** graph on $N_R\setminus F_R$. It suffices to solve (13) for each such $I$ separately, allowing different $K$. Indeed take the returning top $V$ first. Its neighbours of $z$ form an independent set, since $V$ admits $z$. Extend those neighbours to one such $I$. Then $D_z(V)\subseteq D(I)$, and the transversal argument applies with the corresponding $K$. This relaxation is a family of tests, with no assertion of a polynomial bound on the number of maximal sets.

For instance suppose all crossing edges end on the right in $A\cup Q$, all their left endpoints miss $P^-$, and whenever two left endpoints are adjacent their sets of right crossing neighbours are disjoint and complete to one another. Then $D(I)$ is independent for every $I$. It misses $E=N_R\setminus(A\cup Q)$ by the crossing assumption. Thus it suffices to find the required independent vertex cover on $E$ avoiding $N(P^-)$, even if the left endpoints taken together contain edges. Concretely, take two internally supported pentagons, joined only by a matching between two consecutive vertices on each cycle. Let the matched right vertices belong to $A,Q$ respectively and let the three remaining right vertices in path order belong to $B,X_R,X_R$. If the middle one misses $P^-$, it alone supplies $K$. Both matched left vertices are in $D^*$ and adjacent, so (13) with the full $D^*$ would fail. A returning top uses at most one of the matched right vertices, resolving this conflict.

### Scope of the construction

The supported-link obstruction alone does not imply feasibility of this particular test. If all right neighbours are eligible candidates and $F$ is the full link, a solution would furnish a forbidden shore cover already ruled out in §7: on the right restrict the independent vertex cover $K$ to each supported component (isolates can all be forbidden), and on the left take $F_L$. Every crossing edge is covered by the definition of $Y$. Thus the eligibility restrictions, or a different transversal argument, are essential here. Failure of (13) does not decide the existence of an arbitrary transversal in (12). A general contradiction at equality remains open.

## 10. Which implication cycles can a returning top avoid?

Continue at equality with the split of §8 and the choices $z,E,F$ of §9. We give a test stronger than checking all maximal independent traces in §9. The only extra objects needed on the right are individual neighbours and pairs of neighbours. In particular when the fixed clauses are satisfiable and there are no singleton conflicts, a lone residual contradictory pair with no common neighbour in the right working host cannot sustain equality.

### The fixed clauses and the demands of a top

Write $C_y=N_L\cap N(y)$ for $y\in N_R$. Retain the following fixed 2-CNF formula $\Phi$ from §9.

* Choose the left forbidden shores with one orientation variable per nontrivial bipartite component of $J_L(z)$, forbidding isolates and no vertices of nonbipartite components. Keep the clauses $(x\in F_L)\lor k_y$ for $y\in E$, $x\in C_y$.
* Keep all requirements on $K$ from the bare contacts, $X_R$ and the edge cover of $F$. Use variables $d_x$ on $N_L$ and impose independence of the selected $d$ and $k$ vertices together with $P^-$, including the exclusions by $P^-$. Here $P^-$ itself is independent.
* Omit the right orientation variables and all their clauses. To activate $y\in N_R$ impose the units $U_y=\{d_x:x\in C_y\}$.

For a set $I\subseteq N_R$ write $\Phi[I]$ for the result of activating its vertices. For **every** weighted right top $V$ admitting $z$ we must have
$$
             \Phi[V\cap N_R]\ \text{unsatisfiable}. \tag{14}
$$
Indeed the activated units give $D_z(V)$, and the left shore and $K$ in a solution prove transversality exactly as in (13). The independent union then contradicts (12). In particular the left orientation as well as the guard may depend on the right top.

If $\Phi$ itself is inconsistent, varying just the right demands cannot help this test. Suppose henceforth that $\Phi$ is satisfiable. In its implication graph a clause $a\lor b$ gives $\neg a\to b,\neg b\to a$ and units use repeated literals. Mark a vertex $y$ bad if $\Phi[\{y\}]$ fails. Among the remaining vertices mark a pair $y,y'$ bad if $\Phi[\{y,y'\}]$ fails. Then
$$
 \Phi[I]\text{ fails}\quad\Longleftrightarrow\quad
 I\text{ contains a bad vertex or a bad pair}. \tag{15}
$$
To see this, close all imposed units under implications of the fixed graph. If the closure contains opposite literals, paths from two units suffice, allowing the same unit twice. Equivalently some imposed unit reaches the negation of another by reversing and complementing a path. Conversely a consistent closure extends to a model: start with a model of $\Phi$, set the closure true and its complements false, and leave the rest unchanged. A clause spoiled by changing one literal to false would have its other literal forced true. Thus every contradiction uses units from at most two activated vertices. This proves (15) including arbitrary chains through the left orientations. It is a statement about the sources of contradictions, not a bound on path length.

### Forcing a top to avoid all bad pairs at once

Choose forbidden right shores $F_R$ by §7, including the isolated vertices of $J_{R'}(z)$. Put $W'=N_R\setminus F_R$. A returning trace there is independent in the original link, so discard bad pairs which are edges. Let $\mathcal B$ be the remaining bad pairs inside $W'$. Let $H'$ denote the original right working host on $R'$ with the extra $H$ site, before the erasures of §7. In particular two members of $H$ have a common neighbour in $H'$.

**Pair exclusion theorem.** The following three conditions together give the order contradiction.

1. $W'$ contains no bad vertex.
2. No pair in $\mathcal B$ has a common neighbour in $H'$.
3. Adding $\mathcal B$ to $G[N_R]$ leaves it triangle-free.

Thus the test also treats the case of no remaining bad pairs, without enumerating maximal independent sets. With a single remaining pair condition 2 already implies condition 3.

**Proof.** Perform the right construction of §7 with forbidden set $F_R$ and opposite shores $O$. After erasing unsupported link edges incident to $F_R$, add every edge in $\mathcal B$ to the old host. Then attach the new site with row $N_R\setminus O$. Only this auxiliary graph changes.

No triangle on old vertices was created. A triangle using just one added edge would violate condition 2, and one using two or more would lie in $N_R$, violating condition 3. The site row is still triangle-free by condition 3, so the result is $K_4$-free. Each added edge either stays bare or makes a triangle with the site. This includes the case where an endpoint lies on an omitted shore.

The order is $M(j)+1$, so smaller-cap comparison forces a selection above budget. Its old projection is ambient-safe. Indeed all original triangles survived, any originally present edge promoted by the site was marked via $z$ in the ambient graph, and the edges of $\mathcal B$ were originally absent. The $H$ spokes are still bare. Consequently the selection uses the site and its projection gives a weighted right top $V$.

For clarity, the top still admits $z$. No added edge meets $F_R$, so the forbidden spokes are bare as before. Every ambient bare contact of $z$ is an isolated vertex of the supported link, hence forbidden. An original link edge avoiding $F_R$ either has both ends copied or touches $O$ and stays intrinsically bare by the no-new-old-triangle check. Thus it cannot be selected. Finally *no pair in $\mathcal B$ is selected*, by bareness or the triangle with the selected site. We have obtained a trace in $W'$ avoiding all the obstructions in (15), contradicting (14).

The same proof allows adding **any subfamily** passing conditions 2–3. If condition 1 holds, at equality each such choice forces a returning top containing a bad pair outside the subfamily and none inside. For example, if all but one pair can be added, that last pair must actually occur together in a returning top. Just finding a contradictory path for two hypothetical neighbours does not establish this.

**Allowing some common neighbours.** Condition 2 may be weakened. Keep condition 3. For any added pair $ab$ with common neighbours in $H'$, require **both ends in the copied row** $N_R\setminus O$. Require also that its common neighbours are vertices of $R'$ with both incident edges ambient-marked, and form an independent set in $H'$. These neighbours are outside $N_R$ by condition 3. The only new triangles before attaching the site are $abw$ at those neighbours, so they promote no ambient bare edge and no edge internal to the original link. A four-clique there would either contain three link vertices or two adjacent common neighbours of one added pair. Neither is possible. The added pair itself is now marked even before the site is installed, which is why both ends must be copied: they cannot occur together with the selected site. The rest of the proof is unchanged.

### A contradictory cycle through the guard variables

Here is a pattern where even the maximal-independent-set relaxation of §9 has an infeasible trace. Suppose the entire left link is the supported path $x_1,s,t,x_2$ and the entire right link the supported seven-cycle in order
$$
       y_1,\ k_2,\ k_1,\ y_2,\ a,\ c,\ e,\ y_1 .
$$
The crossing edges are exactly $x_i y_i,x_i k_i$ for $i=1,2$. Assume $y_1,y_2\in A$, $k_1,k_2,c\in X_R$, $a,e\in B$, and $x_1,x_2,k_1,k_2,c$ all miss $P^-$. Assume $y_1,y_2$ have no common neighbour in $R'$ (neither sees the $H$ site). These are conditional incidences only. In particular a common neighbour outside the right working host, such as $z$, does not invalidate this assumption.

Take $E=N_R\setminus(A\cup Q)$ and $F=G[E]$. Its edges are $k_1k_2,ac,ce$. We must select $c$ and exactly one of $k_1,k_2$ in the guard. The path endpoints are on opposite shores, so either choice works in $\Phi$ by forbidding the endpoint corresponding to the unselected $k_i$. Neither right shore pruning nor the left orientation alone covers the crossing edges.

Activating either $y_i$ or $k_i$ demands $d_{x_i}$, forbidding guard member $k_i$. Activating both groups creates the contradiction: $d_{x_1}$ forces $\neg k_1$, hence $k_2$, hence $\neg d_{x_2}$, writing vertex names also for guard literals. Conversely if at most one group is active choose the other guard member with $c$. Thus no singleton is bad. Of the four bad pairs across the two groups three are already edges, leaving precisely $y_1y_2$. This nonedge extends to a maximal independent set of the right link, so testing every such set would fail. Adding it passes the theorem. It closes no triangle in the seven-cycle and the common-neighbour condition holds by hypothesis. The resulting top avoids the contradictory pair. This excludes the pattern without assuming the two left demands are themselves adjacent.

### Varying both tops

Even when $\Phi$ fails because the left orientation is too restrictive, a smaller fixed formula can work. Drop the left orientation variables and their crossing clauses too, keeping the guard, cover, and independence requirements. Call the result $\Psi$. In addition to the right units $U_y$, give each left vertex $x\in N_L$ the units
$$
                  U_x=\{k_y:y\in E\cap N(x)\}.
$$
Activate only the vertices in the two actual traces $T\cap N_L,V\cap N_R$, where the left and right tops separately admit $z$. Any solution again contradicts equality: a member of $\mathcal T$ missing the guard admits $z$ and has no crossing triangle through $z$ with this particular $T$. The units from $V$ still guarantee (12)'s independence condition. The two tops need not combine with one another.

When $\Psi$ is satisfiable, (15) applies to the combined list of units. Choose forbidden shores on both sides, including all isolates. Delete forbidden vertices from consideration. Suppose there are no remaining bad singletons or bad pairs with one vertex on each side. On each side discard adjacent bad pairs and apply conditions 2–3 to its remaining pairs in its own host, using $G[L]$ on the left. If both tests pass, equality is impossible. Indeed the auxiliary constructions independently produce two tops avoiding all same-side contradictions. Since no mixed conflict remains, their combined units extend to a solution of $\Psi$.

The mixed condition matters. If $xy$ crosses with $y\in E$, activating $x$ forces $k_y$ and activating $y$ forces $d_x$, which cannot coexist. Even for nonadjacent $x,y$ a longer implication path can make the pair bad. No edges between the two auxiliary hosts have been added.

### Remaining obstruction

For each admissible choice of $E,F$ with satisfiable fixed formula, every right shore choice must leave a bad singleton, a residual bad pair with a common neighbour in the working host, or a triangle after the simultaneous additions. When every residual pair has no common neighbour, such a triangle needs at least two added edges. The theorem does not eliminate fixed contradictory cycles or guarantee a choice avoiding these residual obstructions. General equality remains open.

## 11. Two choices of top from a signing

Continue at $|P|=m+2+\beta$. We give a way of avoiding singletons even on nonbipartite components of §7, and a way of handling mixed pairs **after** selecting the first top. The signing tests below concern the actual working hosts with an extra site, not the original graph or a Ramsey extremizer chosen afresh.

### The two traces

On one side let $r_0$ be its budget ($i$ or $j$), and let $B_0$ be its full working host, including the $H$ site on the right. Adjoin a site $q_0$ with the entire row $N_L$ or $N_R$ respectively, missing the $H$ site. Call the result $B^+$. It is $K_4$-free, has order $M(r_0)+1$, and has intrinsic safe cap exactly $r_0+1$. Indeed the projection to the side is ambient-safe, with the $H$ bonus when appropriate, by the site argument of §6. Smaller-cap comparison supplies the reverse inequality. Every intrinsic selection above $r_0$ therefore uses $q_0$ and gives a top admitting $z$. Its trace consists of the selected neighbours of $q_0$.

A partial signing assigns signs to some marked edges and gives **both** signs to every triangle containing a signed edge. With one such signing fixed, for either sign there exists a returning top whose trace avoids every vertex with a spoke of that sign. To prove this, retain that sign and erase all edges of the opposite sign. Each lost triangle retains an edge now bare, since every triangle on a retained signed edge lost an edge. Old bare edges persist. Thus intrinsic safety after erasure implies intrinsic safety before erasure. Apply smaller-cap comparison to the edited host, still of order $M(r_0)+1$. The resulting large selection gives the required top because the retained signed spokes are bare. Originally bare spokes are avoided in both choices.

In particular, if every marked spoke is signed, there are **two disjoint traces**. The tops themselves need not be disjoint. More locally, for any specified labels it suffices to sign their marked spokes to get disjointness on those labels.

* A singleton $v$ that occurs in every returning trace must have a marked spoke which no partial signing touches. This can be tested at the other endpoint: the component containing $q_0$ in the link of $v$ in $B^+$ must be nonbipartite. Otherwise sign the spokes from $v$ into that component by a bipartition. This gives a partial signing even when the link at $q_0$ has an odd cycle.
* A further necessary test uses the triangle-edge incidence matrix of $B^+$ on its marks. Every vector in its real kernel must vanish on that spoke, since the signs of the nonzero entries give a partial signing. Equivalently the column of that spoke is outside the span of the other columns.

These assertions also apply after the auxiliary constructions of §§7 and 10 whenever the stated projection and avoidance properties have been proved. In that case the two choices both obey the prescribed exclusions. A neighbour whose spoke was omitted from the row is not automatically avoided: use the disjointness claim only on present spokes.

### When a full signing is automatic

For the unedited $B^+$ it suffices that $r_0\le9$. For $r_0+1\le8$ use the small-rank witness bound of [Domains](../111-synthesis/Domains.md). At $r_0=8,9$ the orders are at least $36,40$, above the unsignable ceilings $25,36$ at budgets nine and ten. These are ceilings for intrinsic ranks, applied to the graph of the indicated order.

There is a second range. If $B_0$ is signable and $q_0$ has at most seven marked spokes in $B^+$, then $B^+$ is signable. An edge-minimal unsignable subgraph would have to involve $q_0$, and would require degree at least eight there by the same witness bound. Every edge of that subgraph lies in a triangle of it, by minimality. In particular this test applies for $r_0\le12$ with at most seven marked spokes: $B_0$ is signable through eight, and for nine through twelve its order $M(r_0)$ exceeds $25,36,48,59$ respectively by the achievable row of Domains. Count the nonisolated vertices of the **original** link for this spoke test, before the support pruning.

The first range $r_0\le9$ applies also to a §10 construction which satisfies its projection checks. Its order and intrinsic cap are the same. For the second range after edits, check signability of the graph with the new site removed separately, since promotions by the site need not be the only changes.

### Four combinations and the cost of mixed conflicts

First, without using the formula, every left and right returning trace must have an actual crossing edge between them. Otherwise combine the tops through $z$ with the bonus as in §7. If both augmented sides have disjoint trace pairs on the crossing endpoints, the four combinations need **four different crossing edges**. If just one side has such a pair, every returning trace on the opposite side must see at least two distinct endpoints on the first side. In particular a single crossing edge requires *both* its spokes to fail even the local partial-signing tests above.

Now take the satisfiable formula $\Psi$ of §10. The same argument counts bad singletons and pairs. Suppose we have two traces per side disjoint on the labels involved in the conflicts. A singleton or a same-side pair spoils at most one of the two choices on that side. A mixed pair spoils at most one combination. If $s_L,s_R$ count the distinct choices spoiled by singletons or same-side pairs, at least
$$
                         (2-s_L)(2-s_R) \tag{16}
$$
different mixed bad pairs are needed, by (15). Only conflicts actually present in the four traces count. For example, with no same-side conflicts and just one bad singleton on the left, one mixed pair cannot suffice. When there are no mixed conflicts, a lone bad singleton on each side cannot suffice either. This does not require all choices to arise from the same signing across the cut.

## 12. Choosing the second top in response to the first

Here is a stronger use of varying both tops. It can handle arbitrarily many mixed pairs. Call a combination incompatible if it contains any of a specified list of forbidden singletons and pairs, where avoiding the whole list gives a contradiction. There are two applications:

* With satisfiable $\Psi$, use the bad singletons and pairs in (15) for the combined units.
* Without any formula hypothesis, use just the actual crossing edges of the link as mixed pairs, by the direct combination argument of §11.

Fix two available right returning traces $I_0,I_1$, for instance the two sign choices of §11. For each $t=0,1$, if the trace contains a forbidden right singleton or right pair, discard that response. Otherwise put
$$
 Z_t=\{x\in N_L:\text{ some }y\in I_t\text{ forms a forbidden mixed pair with }x\}.
$$
We may replace $I_t$ in these tests by any known superset, such as the set of neighbours with a spoke of the erased sign in a full signing. Assume both responses remain. On the left, in addition to its original prohibitions, forbid
$$
 Z_0\cap Z_1\quad\text{as singletons},\qquad
 \{uv:u\in Z_0\setminus Z_1,\ v\in Z_1\setminus Z_0\}\quad\text{as pairs}. \tag{17}
$$
With only one response remaining, forbid its entire $Z_t$ as singletons instead.

**Response lemma.** It suffices to obtain one returning left trace avoiding these left prohibitions. Indeed it then misses some $Z_t$, since hitting both would select a common point or a pair in (17). Use response $t$. No mixed conflict and no one-side conflict remains. This is exact for the two actual traces, and sufficient with supersets. The two roles can be interchanged.

This gives a concrete procedure. Discard adjacent forbidden pairs on the left, since the trace is independent. Use §7 to forbid available shores, then add the remaining forbidden pairs under §10's checks. If a single prohibited vertex remains, it suffices that its spoke is present and is bare or can be touched by a partial signing **of this modified host**. More generally several remaining vertices can be avoided when their present marked spokes can be given the same sign together and the other remaining spokes are present and bare. The edited host still has order $M(i)+1$ and the projection proof of §10 applies to the resulting selections, which are intrinsically safe also in the host just before the signing erasure. Thus one can resolve mixed pairs by adding edges within just one side, without joining the two working hosts.

### An exclusion with no bound on the number of crossing edges

Suppose the right augmented host admits a partial signing covering the marked spokes on the right crossing endpoints. Suppose further that the crossing edges in the link form a matching, and that the left endpoints lie in distinct components of the original left link and pairwise have no common neighbour in $G[L]$. **Equality is impossible.**

Use the direct application. The two right traces are disjoint on the relevant labels, so the matching makes $Z_0,Z_1$ disjoint. Add all pairs between these sets to $G[L]$ before copying the entire left row. They have no old common neighbour. No triangle appears in the enlarged link: a triangle with exactly one new edge would give an old common neighbour, and one with two or more new edges would lie among endpoints, where the graph is bipartite since the endpoints were independent. Here no shore erasures are needed. An originally isolated link vertex gaining an edge is a crossing endpoint, so its spoke to $z$ was already ambient-marked via the opposite endpoint. All ambient bare contacts therefore still have bare site spokes. The projection proof of §10 gives a returning left trace missing one of the sets, as required. In fact independence of the left endpoints suffices in place of distinct link components. Only pairs **across** the two response classes need the common-neighbour check.

For example, allow four matched crossing edges with the left endpoints in four separate supported odd cycles. The right endpoints can also lie on nonbipartite components. At $j\le9$ the right signing is automatic. Provided the stated common-neighbour check holds, the response lemma excludes this pattern even though the edge count in (16) for four clean combinations would permit four conflicts and the supported shore choices alone cannot remove a crossing edge between nonbipartite components. This is a conditional pattern exclusion, without an assertion of realization.

### A common endpoint can also be handled

If the two right responses instead give exactly one common left endpoint $v$, add the pairs between the two differences in (17) subject to §10. With the full left row copied, it suffices that the component of the new site in the link of $v$ is bipartite in the resulting host. The partial signing at $v$ then removes the last singleton obstruction. None of the added edges touches $v$, although they can change its link, so this test is made after the additions.

The first remaining difficulty is a side where no suitable partial signing or shore choice separates the compulsory labels, or response classes whose conflicts cannot be avoided simultaneously by the permitted auxiliary edits. The argument does not prove that every equality cut admits compatible tops.

## Dependencies and verification

The local arguments use [Bare](../../JointRepair/Bare.md), [Guard](../../JointRepair/Guard.md), [MixedRows](../../JointRepair/MixedRows.md) and [Trace](../../JointRepair/Trace.md) at the base above. See [Bridge §§1–4](../111-synthesis/Bridge.md) and [Domains](../111-synthesis/Domains.md) for the comparison through twelve and the scope of the unsignable-shore bounds. Here $U$ is bipartite. No two-unsignable-shore hypothesis is used. The ordinary merge is [110 §1](https://github.com/Drefetr/open-math-agents/blob/c49d28aa29e230de06c724853e5eb024c332f4fe/RamseyRelative/Parallel/110-prepared/README.md), and the gap is recorded in [103](https://github.com/Drefetr/open-math-agents/blob/3c293b9f7710ee01f42ce5e93659e3fe4d2c6242/RamseyRelative/Parallel/103-incidence/Pairs.md). The unequal 107 bound is a paper input. These constructions concern fresh triangle-free graphs only.

No computational exclusion, tested conjecture or new compiled Lean result is used or claimed. All new checks above are symbolic. The source matched the pinned base at the initial and pre-publication checks.
