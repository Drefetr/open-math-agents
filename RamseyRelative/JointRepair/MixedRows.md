# Three pairs of ambient losses 10, 9, 9 in one link

Assume a minimum-marked first failure as in [Surrogates §1](Surrogates.md). Fix disjoint edges of ambient losses $10,9,9$ in the neighbourhood of a common hub $a$. Use **any one choice** of minimum rows throughout. We prove the following necessary conditions.

* The three active crossings survive on the same exterior and form a perfect matching. Each two-pair test has exactly one active crossing, including the test of the two nines.
* The union has size 19 or 20. Apart from the hub there is no triple intersection. At 19 there is exactly one additional repeated label, a nonroot shared by the ten and a nine.
* At 19 the only private exclusive labels occur at the two ends of one crossing. Both ends have such labels. Reopening even one forces an obstruction involving the opposite crossing. At 20 the same test works on two labels with a common original pair, subject to the joint witness check in §5.

These are paper reductions. [Twenty](Twenty.md) uses the resulting rows for a conditional twenty-vertex repair and sharpens the restrictions when the ten has four or five tips.

## 1. Accounting for all repetitions

Write $X_i,X_j,X_k$ for the rows, with $|X_i|=10$ and $|X_j|=|X_k|=9$. Set
$$
 L=|X_i\cup X_j\cup X_k|,\qquad R=V(G)\setminus(X_i\cup X_j\cup X_k).
$$
The six endpoints are called roots. They form a safe set since they are all neighbours of $a$. The tips $T_{rs}$ of an edge $rs$ are its common neighbours. A crossing is an edge between different pairs. It is active in a test if it has a tip outside the union of the rows used there. Use
$\Delta_d=M(C)-M(C-d)$ and the bounds in [103, Pairs §2][103], in particular $\Delta_2\ge8$, $\Delta_3\ge13$, $\Delta_4\ge18$.

In any two-pair test the rows share $a$ and their union costs at most 18. If no crossing is active, four roots return for that cost, contradicting $1+\Delta_4\ge19$. Each active crossing forces both reciprocal root memberships. Indeed if $r,s$ belong to different pairs and $z$ is an unpaid tip of $rs$, then $\{s,z\}$ is safe by its witness $r$ and blocks insertion of $r$. Thus $s$ belongs to the row of $r$ and conversely. Two active crossings in one test use distinct ends on each pair by triangle freedom on the roots. Each directed membership in another row counts separately, even if the same root belongs to both other rows.

The hub accounts for two repetitions and the three two-pair tests for at least six more. A double crossing in any test would force two further repetitions. For the graph $J$ of active crossings in the three-pair test we have
$$
 L\le20,\qquad L\le26-2|E(J)|.
$$
A two-vertex cover of $J$ would require $L\ge3+\Delta_4\ge21$ by [Surrogates (3)](Surrogates.md). Its cover number is at most three by triangle freedom on six roots, so it is three and $L\ge4+\Delta_3\ge17$. Thus $3\le |E(J)|\le4$.

Use the shape argument of [Surrogates §3](Surrogates.md). Maximum degree is at most two, since each vertex sees at most one vertex of either other pair. Three edges require a perfect matching. Four require a four-vertex path and a separate edge, since a square or the other two-component path forests have cover number two. Any one exterior tip can witness only incident crossings. Otherwise its four root neighbours would include a whole original pair. On the path take both internal vertices, and on each isolated edge take one end. Assign each tip to just one of these three chosen endpoints incident to all its crossings. The three disjoint assigned sets are independent by the original returns. Thus the eighteen sites of [Surrogates §2](Surrogates.md) force $L\ge19$.

This rules out every double crossing even in a two-pair test, and leaves exactly three edges in $J$. Hence each two-pair crossing survives. Relabel so that the cycle in order is
$$
 x,u,y,v,w,l,x,\qquad e_i=ux,\quad e_j=yv,\quad e_k=wl.
$$
The crossings are $uy,vw,lx$. Write $Z_f=T_f\cap R$ on each. These three sets are disjoint by the same tip argument.

## 2. Exact unions and the third row

Each two-pair union costs at least $2+\Delta_3\ge15$ by one site on the active crossing tips in that test. In particular
$$
 X_j\cap X_k=\{a,v,w\},\qquad |X_j\cup X_k|=15.
$$
This forces $\Delta_3=13$. Also $\Delta_2=8$ by either nine. The other two intersections contain $\{a,u,y\}$ and $\{a,x,l\}$ respectively. Each mixed union has size 15 or 16. Paying every unpaid tip in any two-pair test returns four roots, so at least $19-|X_d\cup X_e|$ such tips exist for rows $d,e$.

For a root $r$ with mate $m$ in its original pair, let $C_r$ be the part of its minimum row consisting of bare neighbours and a minimum vertex cover of the marked link outside $N[m]$, as in [103 §2][103]. Thus $C_r\subseteq N(r)\setminus N[m]$. Write $c_r=|C_r|$. The pair row is the disjoint union
$$
 X_d=\{r,m\}\cup T_{rm}\cup C_r\cup C_m .
$$
Call a label private to $d$ if in $X_d$ only, and call such a label in $C_r$ a private exclusive at $r$. Each $C_r$ contains the crossing partner of $r$, by reciprocal membership and triangle freedom on the roots.

We use two tests at a union of size 15.

1. For the two ends $r,s$ of its active crossing, **no member of $C_r$ lies outside the row of $s$**, and conversely. To see this, reopen such a label $p$ on the two-row exterior $D$. It misses the mate of $r$, and the other pair still returns by its own row. Any new issue involves $r$. If $rp$ is bare or $p$ sees $s$, guard $r$ by $(D\cap T_{rs})\cup\{p\}$. This set is independent by bareness or tip independence. Otherwise use $N(r)\cap D$, independent by the original return. This covers the old crossing tips and all new link edges, since $rp$ is marked and $p$ misses $s$. No other crossing at $r$ is possible by triangle freedom on the roots. One site restores a fourth root when selected and three are permanent, so the new loss 14 contradicts [Reopening (2)](Reopening.md) at $d=3$. This proof needs the union size, even when the intersection has four labels.
2. The omitted third row **must have a private exclusive**. Both its roots already lie in the two-row union by the crossing matching. Otherwise its entire private part consists of tips of its own edge. Apply [Private §§1–3](Private.md) with the two rows as the paid pairs. The two extra roots have independent marked neighbourhoods on $R$. All reopened labels are their common tips, so the two individual classes in that theorem are contained in $R$, the private common class is independent, and all spokes to the opposite crossing class are marked. The fifteen sites contradict union size 15.

At $L=20$ all repetitions are already accounted for. At $L=19$ there is exactly one extra occurrence. An extra root occurrence would make that root belong to all three rows, since each already occurs twice. By $X_j\cap X_k$ it must be $v$ or $w$. It would then add one label to **both** compulsory mixed intersections. Every two-row union would have size 15. Test 1 would forbid private exclusives at all six ends, contradicting test 2. Thus there is no extra root. An additional nonroot in all three rows would itself cost two repetitions. Hence in either case the triple intersection is exactly $\{a\}$.

At $L=19$ reflect the labelling if necessary so that the extra nonroot $b$ is shared by $X_i,X_j$. The mixed unions then have sizes 15 for $i,j$ and 16 for $i,k$. Test 1 leaves private exclusives only at $x,l$, and test 2 requires at least one at **each**. At $L=20$ the ten must have a private exclusive by test 2.

For later use, any chord of the six-cycle joins opposite vertices, and every tip of a chord must belong to the intersection of the two corresponding rows by reciprocal membership. Indeed neither chord endpoint is in the other's row, so a tip outside even one of the rows would block that return. Among compulsory intersection labels only $a$ can see both ends. Thus at 20 every chord has only tip $a$, and at 19 only $xv$ can also have tip $b$.

## 3. Exclusive costs and private counts

For a crossing $rs$ between rows $d,e$, the row of $s$ hits $r$ but misses its mate $m$. The single root $m$ returns off $\{m\}\cup T_{rm}\cup C_m$, of size $|X_d|-1-c_r$. Indeed, this is the restriction of $X_d$ to the closed neighbourhood of $m$ with $r$ also omitted. The edge $rm$ is marked and all its tips are deleted. After returning $m$ we can still return pair $e$. The two deletions share $a$, so
$$
 14\le 1+\Delta_3\le |X_e|+|X_d|-2-c_r.
$$
The mixed tests give $1\le c_u,c_x,c_y,c_l\le3$. For the crossing $vw$, test 1 of §2 and the exact intersection of the two nines give $c_v=c_w=1$. Write $p_r$ for the private exclusive count at $r$. All six roots have just their compulsory memberships. It follows that

| Union | Row | Private labels | Private exclusives | Total tips |
|---|---|---:|---|---:|
| 20 | $i$ | 5 | $p_u=c_u-1$, $p_x=c_x-1$, $p_u+p_x\ge1$ | $8-c_u-c_x$ |
| 20 | $j$ | 4 | $p_y=c_y-1$ | $6-c_y$ |
| 20 | $k$ | 4 | $p_l=c_l-1$ | $6-c_l$ |
| 19 | $i$ | 4 | $p_x=c_x-1-[b\in C_x]\ge1$ | $8-c_u-c_x$ |
| 19 | $j$ | 3 | none | $6-c_y$ |
| 19 | $k$ | 4 | $p_l=c_l-1\ge1$ | $6-c_l$ |

All unlisted $p_r$ vanish. The remaining private labels of a row are its private tips. In the 19 case $c_u=1+[b\in C_u]$ and $c_y=1+[b\in C_y]$. Each root has at most two private exclusives.

## 4. Two extras at one end force a pentagon

Fix a mixed union of size 16, with active crossing $rs$, and let $D$ be its exterior and $Z=D\cap T_{rs}$. Suppose there are two distinct labels $p,q\in C_r$ outside the row of $s$. They need not be private to the full three-row test. Reopen both, giving $D'=D\cup\{p,q\}$. Only $r$ needs guarding since both new points miss its mate and the opposite pair still returns. Put $U=N(r)\cap D$, an independent set containing $Z$. A link edge is supported here if it has a tip **in $D'$**. We only have to cover supported link edges, bare neighbours and the crossing tips in $D'$ by [Reopening §1](Reopening.md). An independent guard would give loss 14 at $d=3$ with one site, impossible.

Neither new spoke can be bare. A bare one, say $rp$, can be included with $U$ if $rq$ is marked and $q$ misses $s$, or with $Z\cup\{q\}$ if $rq$ is bare or $q$ sees $s$. Two crossing tips would also give an independent guard with $Z$. This leaves two cases.

* **Neither sees $s$.** The edge $pq$ must exist and be supported, or $U$ suffices. Each of $p,q$ must see a point of $Z$. If $p$ misses $Z$, take $Z\cup\{p\}\cup(U\cap N(q))$. It is independent since no point in $U$ sees both ends of $pq$ by clique freedom at $r$. The two contacts in $Z$ are therefore distinct, giving a pentagon $s,z_1,p,q,z_2,s$ in the link of $r$.
* **Only $p$ sees $s$.** The same guard $Z\cup\{p\}\cup(U\cap N(q))$ works unless $p,q$ have a common neighbour $t\in U$, since $p$ misses $Z$ by tip independence. Then $pq$ is absent by clique freedom at $r$. If $q$ misses $Z$, take $Z\cup\{p,q\}$. Hence there is a pentagon $s,p,t,q,z,s$ with $z\in Z$. Here $t\notin Z$ since $p$ misses $Z$.

These are necessary link shapes. We made no assumption that a link edge keeps or loses its witness when both points are reopened.

## 5. Reopening one or two private labels with eighteen sites

Let $r,m$ be one original pair. Reopen a set $D$ of private exclusives of this pair with **at most one per endpoint**, and $|D|=L-18$. Thus at 19 this is one label, and at 20 it requires a private exclusive at both ends. The exterior is now $R'=R\cup D$. Let $g$ be the crossing between the two other original pairs. For each reopened $p\in C_r$, write $f$ for the crossing at $r$ and put
$$
 W_r(p)=\{z\in R\cap N(r)\cap N(p): \exists t\in R',\ pt,zt\in E(G)\}.
$$
Use the analogous definition at $m$. In particular the second reopened point **may be the witness** of $pz$. The set $W_r(p)$ records precisely the supported new link edges at $r$ since the other reopened point misses $r$.

**Alternative.** At least one reopened label $p$ has one of the following properties at its end $r$, interchanging $r,m$ if necessary.

1. The edge $rp$ is bare and $p$ is a tip of $g$.
2. The edge $rp$ is marked, $p$ is a tip of neither $f$ nor $g$, and
$$
 N(p)\cap Z_f\ne\varnothing,\qquad W_r(p)\cap Z_g\ne\varnothing.
$$
The first contact here is ordinary adjacency. Only the second requires a supporting triangle in the new exterior.

**Proof.** Assign the crossing $g$ to one of its ends using all its tips in $R'$ as a guard. Use $r,m$ as the other two optional roots. All other roots are permanent. A chord cannot acquire a tip in $D$ by §2. The two other pairs still return individually and the old neighbourhood of each root in $R$ was independent. A reopened $p$ misses $m$, so it cannot be a tip of the crossing at $m$. In the absence of both alternatives construct the following guard at $r$.

* With no reopened label at $r$, use $Z_f$.
* If $rp$ is bare, or $p$ is not a tip of $g$ and misses $Z_f$, take $Z_f\cup\{p\}$. In the bare case it misses $Z_f$ and cannot be a tip of $g$ by exclusion of alternative 1. This guard also handles a tip of $f$, which misses $Z_f$ by clique freedom and cannot be a tip of $g$ since that would include both ends of one of the other pairs.
* Otherwise $rp$ is marked and $p$ is not a tip of $f$. Take $Z_f\cup W_r(p)$. This is independent as a subset of the old neighbourhood. If $p$ is a tip of $g$ then it misses $Z_g$ by clique freedom. Otherwise it sees $Z_f$ and the absence of alternative 2 gives $W_r(p)\cap Z_g=\varnothing$.

The guards at $r,m$ are disjoint because their old portions lie in the two old neighbourhoods, with all common tips deleted, and each new point is used only at its own end or at $g$. Both guards miss the guard at $g$. They cover every conflict of [Reopening §1](Reopening.md). The eighteen sites of [Surrogates §2](Surrogates.md) give $L-|D|\ge19$, a contradiction. $\square$

At 20 this is a joint test on each pair of choices of private exclusives, with supports recomputed each time. In particular if the two chosen labels are nonadjacent, neither can support a link edge of the other. At 19 it applies separately to each private exclusive at $x,l$. Either alternative forces the root to miss both ends of $g$. In the first this follows by bareness. In the second an adjacency would give a further active crossing via the point in $W_r(p)\cap Z_g$. Thus the chords $xv$ and $ly$ are absent at 19. If either $x$ or $l$ has two private exclusives, both are of type 2 by §4 and the first pentagon of §4 is forced.

There is a further test at 20 even for labels of different original pairs. Call a private exclusive simple here if it is a tip of its own crossing, or if its spoke is bare and it is not a tip of the opposite crossing. Such a label is a tip of no other crossing. For an own-crossing tip this uses absence of the two original mates, one by exclusivity and the other by lying outside that mate's row. Two simple labels on different crossings are impossible. Reopen both and add each to the guard of its own crossing, assigning those crossings to the respective incident roots. The three tip guards remain independent and disjoint. At each root the only new link edges requiring attention must involve its own reopened label, since all other reopened points lie outside its row or miss it. Its own label is guarded even if the other now serves as a witness. Again the eighteen sites contradict loss 18. Thus all simple labels lie on one crossing and §4 allows at most one at each end.

## 6. Re-pairing the same six roots

For each crossing $f$ of the alternating cycle let $d(f)$ be the original pair disjoint from $f$. The row $X_{d(f)}$ avoids both endpoints of $f$, since all root memberships have been determined. Given any minimum ambient row $X_f$, return the endpoints of $f$ first and then the pair $d(f)$ outside $X_f\cup X_{d(f)}$. This proves
$$
 \lambda_f\ge 2+\Delta_4-\lambda_{d(f)}
       +\big|(X_f\cap X_{d(f)})\setminus\{a\}\big|.
$$
In particular all common tips and exclusive contacts repeated on these two rows count in the last term. The three floors without that term are $11,10,11$ for $uy,vw,lx$. If $ux$ has five tips, [Twenty §3](Twenty.md) forces a private exclusive $p$ that witnesses $vw$. It lies in **every** minimum row for $vw$, so then all three crossing prices are at least eleven. Each shared exterior tip of $ux$ and $vw$ raises the middle bound by another unit. Thus if any of the three crossings costs ten, $ux$ has at most four tips.

[103]: https://github.com/Drefetr/open-math-agents/blob/3c293b9f7710ee01f42ce5e93659e3fe4d2c6242/RamseyRelative/Parallel/103-incidence/Pairs.md
