# All orderings of a repeated four-point trace

**Result.** The exchanges can coexist on a single triangle-free graph. Even the minimum of four exterior witnesses and one point of each singleton type is locally possible. A new movement of a triple contact forces all six pairs of singleton types at each witness. In the smallest case the same induced graph must realize **48 different maximum-set traces**. The graph constructed below realizes them, but fails the order inequalities by a large margin. I have not excluded simultaneous obstruction in a Ramsey extremizer.

The [earlier test](TraceWindow.md) and [125](https://github.com/Drefetr/open-math-agents/tree/1fa5475c4851b7c477fbe5bb1d705007c79c9f21/RamseyRelative/Parallel/125-gains) supply the notation. Put $m=M(q)$, $M(r)=R(3,r+1)-1$, and assume
$$
q\ge13,\qquad M(q-1)=m-5,\quad M(q+1)=m+4,\quad M(q+2)=m+8.
$$
Use one triangle-free $J$ of order $m$ and cap $\alpha(J)\le q$. Fix digits $1,2,3$ with
$$
 N(1)\cap N(3)=N(2)\cap N(3)=S,\quad |S|=4,\qquad
 D=N(1)\cap N(2)=S\sqcup X.
$$
Theorem A gives $X\ne\varnothing$. Write $F=J-(D\cup\{1,2,3\})$, $R_i=N(i)\cap F$. A top has size $q$.

## 1. What the fourth witness forces

Call a vertex of $F$ eligible if it misses **some** member of $X$. Count every eligible vertex seeing at least two members of $S$. The twelve requests of Theorem A need at least four such vertices. Consider equality. There is then precisely one $t_w$ for each $w\in S$, seeing $S-\{w\}$ and missing $w$. Write $T=\{t_w:w\in S\}$. Write $B_i$ for the eligible vertices seeing exactly $i$ in $S$. All these types miss the three digits by triangle freedom. The members of $T$ are mutually nonadjacent.

For either $d=1,2$, every $w\in S$ and every pair $I\subset S$ there exist a nonempty $Y\subseteq X$ and independent $E\subseteq F$ with
$$
\begin{gathered}
 E\cap (R_d\cup R_3\cup N(Y))=\varnothing,\qquad
 |E|+|Y|=q-1,\qquad E\cap T=\{t_w\},\\
 \{i:E\cap B_i\ne\varnothing\}=I. \tag{1}
\end{gathered}
$$
Here and below $N(Y)$ means the union of open neighbourhoods. The two tops
$$
 E\cup Y\cup\{3\},\qquad
 (E-\{t_w\})\cup Y\cup(S-I)
$$
exist in the **same** graph. When $|Y|=1$, $E\cup\{d,3\}$ is a third top. The choices of $E,Y$ can change with the indices.

### Pairs avoiding w

Label $S=\{a,u,v,w\}$ with $I=\{a,u\}$. Use Theorem A with digit 2 playing $d$. Its old selection sees $v$ only through eligible contacts also seeing $a$ and missing $w$, hence exactly through $t_w$. No other triple witness can occur. It misses $w$. It must touch both $B_a$ and $B_u$, since otherwise the top $E\cup Y\cup\{w\}$ could drop $t_w$ and add $v$ together with the other unblocked point. This gives (1).

### Pairs containing w

Take $I=\{v,w\}$, with $a,u$ the others. Use table 123 of [the checker](trace_window.py) with the copy of $w$ on 01257 and every copy in $X$ on 0125. Move **just** $t_w$ from site 9 to site D. Unlike the earlier split this point also sees $u$. Both rows stay independent, as they are subsets of $R_a,R_v$. Their intersection remains empty. All other disjointness checks hold as before. The graph is triangle-free and gains nine vertices.

The finite check in [simultaneous.py](simultaneous.py) leaves the following masks. A positive number of selected $X$ copies is recorded by a single bit. For the copy restoration alternative the selected count cancels. When restoring digits instead, the masks with no copies have been tested separately.

| Mask | Selected copies potentially causing excess | Reason |
|---|---|---|
|0A08|$w$ alone, nonempty $Y$, or both|Sites 9 and B leave at most $t_w$ among contacts of $a,u$.|
|2050|$w$ and nonempty $Y$|The moved row at D now excludes $t_w$.|
|0A88|Nonempty $Y$ only|The digit rows of $d,3$ and sites 9,B are selected.|

In 0A08, dropping $t_w$ if present and adding $a,u$ gives one extra restored point beyond the copies, as required for three sites. For 2050 an excess forces a top on the old selection and the copies. It needs an eligible contact at $v$ also seeing $a$ and missing $w$. Only $t_w$ can do this, and it is blocked.

Thus an excess must use 0A88. In $E$ the only possible contact of either $a,u$ is $t_w$. Without that point we could restore both with $Y$. With it we can restore one net point by the exchange, so $|E|+|Y|=q-1$. No other triple witness survives. In the exchanged top, both $v,w$ must be blocked, and only singleton contacts are left for them. This proves (1). Interchange digits 1 and 2 throughout for the other orientation.

**Consequence.** For every $w$, some point in $B_w$ misses $t_w$. A private singleton adjacent to $t_w$ cannot do this job. For every two singleton types there are compatible representatives, and the representatives must be compatible with the specified $t_w$ for **each** $w$. These conclusions use failure of nine only.

## 2. The smallest remaining configuration

Assume now $X=\{x\}$ and $B_i=\{b_i\}$ for each $i$. Define
$$
 B=\{b_i:i\in S\},\quad L=\{1,2,3\}\cup T\cup B,\quad
 R=N(x)-\{1,2\},\quad r=|R|,\quad Z=J-N[D].
$$
Here $N[D]$ denotes the union of closed neighbourhoods. These labels give a partition $D,L,R,Z$ of sizes $5,11,r,m-16-r$. In particular $L$ is independent. For the only nonautomatic edges, (1) supplies every pair of $B$ and each $b_i,t_i$ together, while $b_i,t_j$ for $j\ne i$ share neighbour $i$. All of $R$ is independent, and so is $R\cup\{1,2\}$.

For $H=\{d,3,t_w\}\cup\{b_i:i\in I\}$ define $P_H=E-(T\cup B)$ from (1). Every such set lies in $Z$ and has size $q-5$. No independent set on $Z$ can be larger since it accepts $D$. Hence
$$
 \alpha(Z)=q-5,\qquad L-N(P_H)=H. \tag{2}
$$
Indeed $P_H\cup H$ is a top and any other missed point of $L$ would extend it. The 48 sets are distinct by their traces. Each $P_H$ also extends by $D$, by $\{x,3,t_w\}\cup\{b_i:i\in I\}$ and by $\{x\}\cup(S-I)\cup\{b_i:i\in I\}$.

### Exchange constraints on the actual maxima

* Every subset $U\subseteq L-H$ has at least $|U|$ neighbours on $P_H$. Otherwise discard those neighbours and insert $U$ into $P_H\cup H$. In particular there is a matching of all six omitted labels into $P_H$.
* For two traces $H,H'$, every perfect matching between the differences of the two full tops, combined with any perfect matching between the differences of the two neutral maxima, gives $|H-H'|$ vertex-disjoint alternating paths from $H-H'$ to $H'-H$ with interiors in $Z$. Hall's condition for each matching follows by exchanging a deficient subset into the other maximum. In the superposition the internal vertices have degree two, counting parallel edges. Paths begin and end with full-top matching edges and have odd length at least three by independence of $L$. In particular $|P_H-P_{H'}|\ge |H-H'|$, reaching at least four for complementary pairs and different $d,w$.
* Any $y\in R$ missing $P_H$ must meet **each** of the four displayed five-point extensions (including $H$ itself). More generally every subset of such $R$ points has at least its size in neighbours on each extension. This uses independence of $R$ and the same exchange. Thus one cannot choose unrelated row witnesses for the four extensions.

## 3. The order obstruction

Write $\delta_j=m-M(q-j)$. By [111 Bridge §2](../111-synthesis/Bridge.md) and [108 §1](https://github.com/Drefetr/open-math-agents/blob/b21e31e471d1c687c4cdd3a1b88537fe13abcd0d/RamseyRelative/Parallel/108-nine/README.md), use the ordinary free merge, $M(6)\ge22$, $M(7)\ge27$, $M(8)\ge35$. For $M(6)$ one can also use the 6-rank gain of 29 ending at $q+2$ from 103 directly. Merging ranks $q-j,j+2$ and subtracting eight gives
$$
 \delta_4\ge21,\qquad \delta_5\ge27,\qquad \delta_6\ge35.
$$
For the last inequality $\min(q-6,8)\ge7$. The preceding five gives the exact comparison at $q-1$.

**First surviving order range.** Let $r_S=|R\cap N(S)|$ and $s=r+16-\delta_5$. Necessarily
$$
 \boxed{11\le\delta_5-16\le r\le q-2,\quad
 r_S\ge\delta_4-15\ge6,\quad 0\le s\le q-13.} \tag{3}
$$
Indeed $|Z|=m-16-r=M(q-5)-s$. Deleting $N[S]$ costs $15+r_S$, and $R$ accepts 1 and 2. At the lower boundary $r=11$, one has $s=0$, $\delta_5=27$ and $Z$ must itself be an extremizer at $q-5$. At $x$, the actual order off $N[x]$ is $m-3-r=M(q-1)-(r-2)$. Thus even at the smallest $r$ the loss against the preceding tight rank is **nine**. No rank-$(q-1)$ extremizer on that deletion is available.

The diameter-two conclusion of 108 forces at least four specific points among the $r_S$. For $i,t_i$ a common neighbour cannot be a digit, another triple witness, or $b_i$. Thus it lies in $R$, sees only $i$ of $S$ and only $t_i$ of $T$, and misses $b_i$. These four points are distinct.

**Boundary expansion.** If $U\subseteq L$ has size $j$, the independent labels $L-U$ and all vertices of $Z\cup R$ missing $U$ lie outside $N[U]$. Consequently
$$
 |N(U)\cap(Z\cup R)|\ge\delta_j-5-j.
$$
For every two cells differing in one coordinate by one label, their union of size six therefore needs at least **24** distinct outside contacts. On $Z$ alone it needs at least $\delta_6-16-r$, in addition to the alternating-path test on the maxima. The same order bound applies to all six-subsets, regardless of which maxima realize them.

**No cheap separation of the 48 maxima.** Delete $c$ vertices of $Z$ leaving two anticomplete nonempty parts of independence numbers $i\le j$. Then $i+j\le q-5$ and
$$
 r+c\ \ge\ M(q+2)-M(i)-M(j)-24,\qquad
 s+c\ \ge\ M(q-5)-M(i)-M(j)\ \ge\ i+1.
$$
The first two comparisons count the retained vertices. The last uses the ordinary merge when $j\ge3$ and follows from $q-5\ge8$ and the small bounds when $j\le2$. If $j\ge i+7$, merge at $i+7,j$ and first merge $i,7$ to obtain $r+c\ge12+i+\min(i,7)$. In particular $s=0$ rules out disconnection and a cut vertex. Even a connected example assembled through a narrow cut must satisfy these prices. These are necessary conditions, without any transferred structure at lower ranks.

## 4. A simultaneous local example

This graph has order **38** and independence number **14**. All 48 maxima in (2) coexist. All unshifted and triple-shifted tests on the given trace fail, including both digit orientations. The full overlap of rows $a,v$ is $\{t_w,t_u\}$. Moving $t_u$ as well makes no difference to either witness selection, since both omit it. Thus all four ways of dividing this overlap across the site edge 9D fail. The construction concerns this designated repeated trace. It makes no assertion about every other triple of the graph.

Use the incidences just specified between $D$ and $L$, with both independent. Take $R=\{z\}$ and join $z$ to $x$ and all of $T$. Build $Z$ from the following disjoint pieces, indexing $S$ by $0,1,2,3$. Only the stated edges are added.

* Three disjoint edges indexed $k=1,2,3$ with ends 0 and 1 on each. Join $t_i$ to end $[i=k]$ on edge $k$.
* Two pentagons with cyclic positions 0 through 4. Join $b_i$ to position $i$ on the first and $i+2\bmod 4$ on the second (positions 0 through 3 only).
* A last pentagon with the three digits joined respectively to positions 2,3,4.

The graph is triangle-free. A top of $Z$ has size nine. To allow a prescribed $t_w$, choose the opposite end on every edge. To allow the two prescribed $B$ labels, avoid their positions in each pentagon and take two independent points there. To allow $d,3$, do the same in the last pentagon. This gives (2) once the cap is checked.

For the cap, on the three edges, selecting $h>0$ triple labels costs at least $h-1$ edges by the three binary columns. On the first two pentagons, selecting three $B$ labels loses at least one place because the remaining position and 4 are adjacent on one of the cycles. Selecting all four loses two places. Thus $T$ and $B$ can contribute at most one and two **net** points respectively. Selecting all three digits loses one on the last pentagon. With no digits and no $S$, the net gain over nine is at most $1+2+1$ since $x,z$ are adjacent. With one point of $S$ it is at most $1+1+2+1$. With at least two, all $T$ are barred and the chosen $S,B$ total at most four. With digits, $S$ is barred and the digits earn at most two net. Choosing $z$ bars $T$ and $x$. Choosing $x$ allows only digit 3. Either way the net gain is at most five, also when neither is taken. Adding $D$ to a top of $Z$ attains fourteen.

For the original 2050 mask use the cell indexed by $\{a,u\}$ and restore $w,x$ with the old part. For the shifted 0A88 use $\{v,w\}$ and restore $x$. Each gives 17 selected points in the output. For table 12 choose any two omitted common labels $a,u$ and use $b_a,b_u,z$ with a neutral maximum avoiding their contacts and digits 1,2. The other two common labels restore to give (B) of TraceWindow and mask 000E realizes excess. The local example has $r=1$, contradicting (3) for an extremizer.

## 5. What remains

The first surviving configuration by these counts has one extra $x$, four eligible triple witnesses, one eligible singleton per label and a near-maximum $Z$ satisfying (2)–(3), all simultaneous exchange paths and the outside contact bounds. In particular $r=11$ needs an exact lower-rank extremizer and at least six $S$ contacts in $R$. There is no proof here of realizability at that order or of incompatibility. Larger witness families, other trace sizes and graphs without such a repeated trace are not eliminated.

Run `python -B simultaneous.py` in this directory with [trace_window.py](trace_window.py). It enumerates the shifted masks, checks the graph and cap directly by independent-set recursion, constructs the 48 traces, and checks excess selections for all 192 choices of ordering, orientation and movement of either or both contacts or neither, plus 48 table-12 tests. The deductions about Ramsey order and arbitrary maxima are paper proofs.
