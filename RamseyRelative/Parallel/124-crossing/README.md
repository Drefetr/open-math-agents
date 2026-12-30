# 124 · Cutting the paid exterior

These are paper proofs. The main result is the cut bound (4) below. It applies even when the two blocks have arbitrarily many edges between them. It uses the actual obstruction to safety across the cut. A second result, §4, lets one start a Trace argument without knowing the rank sum, and explains the cost of the seventh constraint.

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

A useful sharp form of the boundary test follows. Under (5), at $|P|=m+1$ every deleted point must complete a triangle across the cut. In fact each must increase both budgets, or it could be counted once. For **every pair** of increasing selections through that point a triangle through it must occur, by the proof of (3). This gives a containment cover on the two enlarged sides with the common point identified. These overlapping sides are not a Trace partition.

### The corresponding disjoint crossing cover

Under (5) the ordinary right rank is exactly $j$, witnessed by $T_I$ meeting $H$. Put $y,l,v$ with $L$ and $w$ with $R'$. The actual ranks are $i+3,j+1$: the three paid roots always return, and $w$ returns alone by its paid pair. The upper bounds follow by deleting the roots. Every top contains its assigned roots. Every right top meets $H$ by the weighted bound (otherwise its old part scores $j+1$). Thus the triangles $vwh$ for $h\in H$ cover **all** top pairs, and even one product suffices in Trace's common-point version, with points $v,w$. This last compression is a product, not a claim that one triangle occurs universally.

Sort these ranks as $a,b$. Their sum is $C+1$, and $s=11+|P|$. Whenever $a\ge13+|P|$ we have $s\le a-2$ and one product is within $\max(t+4,2t+1+[a<b])$, $t=a-s$. Alternatively for a literal seven-triangle list the common edge rules out the disjointness required in §1. The direct order calculation (4) works well beyond this leftover range and does not invoke Trace there.

## 4. Starting with uncertain ranks

Here is a separate way to use the guard top on more general splits, including ones distributing the other eleven labels. Let two initial blocks and $s$ leftover points be given. Protect the portions of **one** safe selection in the blocks, each of size at least $m\ge4$. One may use $T_I\cup\{y,l,v\}$ from (1), of size $C$. Let $f$ be the number of crossing constraints in the two blocks. It suffices to list constraints covering every unsafe union of internally safe sets, a stronger promise than covering just current tops.

**Sweep criterion.** If $s\le m+1$ and $s+f\le m+4$, comparison holds, regardless of the initial rank sum.

Indeed if the sum is at most $C$, both ranks are smaller and the ordinary merge pays for $s$. Otherwise while the sum exceeds $C+1$ remove an unprotected vertex of a remaining constraint to the leftover set. Such a constraint exists by taking tops, and the protected selection cannot contain it. The rank sum drops by at most one per removal, and the list remains valid by ambient safety. Thus the process reaches exactly $C+1$. Sort the final ranks $a\le b$, write $s',f'$ for the new counts. Then $a\ge m$, $s'+f'\le m+4$. For $s'\le a-2$ apply Trace directly since $f'\le a-s'+4$.

For larger leftovers one needs a separate argument. Put $c_1,c_2$ equal to the two orders minus $M(a-1),M(b-1)$ respectively. The free merge of [107 §1](https://github.com/Drefetr/open-math-agents/blob/b5aa8ef152de1347b0387403227c4d233e8f4421/RamseyRelative/Parallel/107-balanced/Reuse.md) gives $M(C)\ge M(a-1)+M(b-1)+a+5$. Failure implies $c_1+c_2\ge a+6-s'$. But the two hitting numbers on traces of whole parts sum to at most $f'+1$: take a shortest left trace, which hits the right family, and use its complement plus one of its indices to hit the left family. Each hitting number bounds its cost from above by deleting representatives and applying smaller-cap comparison. This contradicts $s'+f'\le a+4$. This argument uses no positivity of the costs.

At $s=m-2,f=7$, if the sum already equals $C+1$, §1 applies when $a=m$ and Trace settles $a>m$. If the sum is larger, **any unprotected point on two listed constraints** can be removed first, saving one unit beyond the usual count and giving the sweep criterion. In particular for the guard top one can try different independent guards to free a repeated contact. The first unresolved case for this procedure is a tight count with no such saving and no increase in the smaller rank floor. We have no proof that local repair failure forces a cheap cut, or excludes the remaining seven patterns.

## Dependencies and verification

The local arguments use [Bare](../../JointRepair/Bare.md), [Guard](../../JointRepair/Guard.md), [MixedRows](../../JointRepair/MixedRows.md) and [Trace](../../JointRepair/Trace.md) at the base above. See [Bridge §§1–4](../111-synthesis/Bridge.md) and [Domains](../111-synthesis/Domains.md) for the comparison through twelve and the scope of the unsignable-shore bounds. Here $U$ is bipartite. No two-unsignable-shore hypothesis is used. The ordinary merge is [110 §1](https://github.com/Drefetr/open-math-agents/blob/c49d28aa29e230de06c724853e5eb024c332f4fe/RamseyRelative/Parallel/110-prepared/README.md), and the gap is recorded in [103](https://github.com/Drefetr/open-math-agents/blob/3c293b9f7710ee01f42ce5e93659e3fe4d2c6242/RamseyRelative/Parallel/103-incidence/Pairs.md). The unequal 107 bound is a paper input. These constructions concern fresh triangle-free graphs only.

No computational exclusion, tested conjecture or new compiled Lean result is used or claimed. All new checks above are symbolic. The source matched the pinned base at the initial and pre-publication checks.
