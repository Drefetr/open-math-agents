# Synchronizing the competing contacts

[WitnessDeletions](WitnessDeletions.md) produced disjoint triples over successive installations. The contact witnessing a loss late in the process need not have been legal at the start. Here a common installation realizes a positive fraction of the records, including their original forbidden cliques, at the cost of some rank and template slack. Moreover **each loss can be switched independently**. The safe rank on each prescribed witness changes by exactly the number of its switched records, regardless of switches assigned to other witnesses.

## 1. Finite statement

Use the same maximum-order graph $G$ at the least failing cap $C$, on $N\sqcup T\sqcup X$. Original safety forbids bare edges and triangles of $G$. Assume
$$
 S\text{ originally safe},\quad S\cap N=\varnothing,\quad |S\cap T|\le h
                  \quad\Longrightarrow\quad |S|\le C-D-1.                \tag{1}
$$
Choose positive integers $p,d$ and a nonnegative integer $t$ satisfying
$$
 2p\le h,\quad |T|\le M(p),\quad d+t\le D+1\le C,\quad
 b=|T|+|X|-M(C-d)>0.
$$
Write $c=C-d$, $g=D+2-d$, $K=\lceil p/(t+1)\rceil$. Take any triangle-free $F$ on $T$ with $\alpha(F)\le p$. Then there are at least
$$
                       \boxed{\quad \lceil b/(4K)\rceil\quad}           \tag{2}
$$
records with pairwise disjoint **whole supports**. Each consists of an original forbidden clique $B$, an edge $ay$ of $B$, and a point $z\in T-B$. We have $az\in F$ and $zy\in G\cup F$. The support is $B\cup\{z\}$.

Partition these records into nonempty batches $L_i$. There is one common base graph on $T\cup X$ containing a bare triangle-free template of independence number at most $2p$ on $T$. For each record independently add exactly one of
$$
                     zy\quad\text{or}\quad ay.
$$
Call $ay$ the switched position. Every resulting graph $H$ is four-clique-free with the same bare template and all the chosen edges bare. The template contains every $az$.

Each batch has a fixed set $U_i$ of size at least $c+1-t$ containing every one of its cliques $B$ and none of its outside points $z$. It meets $T$ at most $p$ times. Pairwise intersections are originally safe. For **every** switch pattern,
$$
 \boxed{\quad s_H(U_i)=|U_i|-|\{\text{switched records in }L_i\}|.\quad}   \tag{3}
$$
Here $s_H(U)$ is the largest size of a selection in $U$ safe with witnesses in the full graph $H$. In particular, choosing all $zy$ realizes all the losses together. Each missing edge $ay$ has the actual outside witness $z$, and it is the unique common neighbour of $a,y$ in this construction.

One may use exactly $c+1-t$ points per set if $3p\le c+1-t$, by trimming while retaining the assigned cliques. In that version every set is an excess for the **same** comparison cap $C-d-t$. Switching even one assigned edge eliminates that particular excess. Pairwise one-sided distances are at least $g-t$ by (1).

## 2. Pay for the whole original conflict

Use the whole-conflict initialization $H_0$ of [WitnessDeletions, Sections 1–2](WitnessDeletions.md#1-statement) with $F$. As long as fewer than $b$ points have been deleted, smaller-cap comparison supplies a safe $W_i$ of size $c+1$ in the current installation. It meets $T$ at most $p$ times. By (1) it contains original conflicts. Each such conflict $B$ has an edge $ay$ whose restoration is blocked by an outside point $z$ with the two incident edges already present, one of them a template edge $az$.

Take a maximal family at this step disjoint on $B\cup\{z\}$, and delete all these supports. Every original conflict on the surviving part of $W_i$ can now be installed simultaneously. Indeed, a triangle spoiling template bareness would have only one new edge since $W_i$ has no template edge. It would give a disjoint further record including its whole conflict. Keep surviving edges, make these restorations and saturate individual contacts as in the previous proof.

At termination the total number of records is at least $\lceil b/4\rceil$. All $W_i$ are safe in $H_0$, since its triangles persist on surviving points and its bare edges were template edges or originally bare. Their pairwise intersections are originally safe by restoration. No later support touches any earlier support. In particular the third point of a triangle is protected even if it was not on the missing edge. Deleting only triples would not ensure this.

## 3. A reverse greedy choice of batches

At step $i$ let $s_i$ be its number of records, so $1\le s_i\le p$. A later record can affect $W_i$ only if $y\in W_i$ and at least one of $a,z$ belongs to $W_i$. Call it an interference with that step. There are at most $p-s_i$ such later records, counting records rather than steps. Each uses a different point of $W_i\cap T$ outside the $s_i$ own points $a$. Earlier records have all their points absent from $W_i$.

Colour the steps in reverse chronological order with $K$ colours. Give each step a colour with at most $t$ later interferences of that colour. Otherwise it would have at least $K(t+1)\ge p$ later interferences. Keep a colour of greatest total record count, giving (2). Each retained step is one batch. Remove from its $W_i$ the point $y$ of each later interference of that colour to form $U_i$. At most $t$ points leave and none belongs to an assigned clique. Thus neither position of any other retained batch has both ends in $U_i$.

More precisely one can use $\lceil(1+\max_i f_i)/(t+1)\rceil$ colours for actual later counts $f_i$. Even at $t=0$ this retains every step when there are no interferences.

## 4. A common installation

Colour the points $y$ of all retained records red and every other point blue. From $H_0$ first remove both optional edges of each record if present. Call the remainder $H^-$. For each optional pair $uv$ and each common neighbour $w$ of its ends in $H^-$, remove the **bichromatic** one of $uw,vw$. Exactly one is bichromatic. Take the union of these removals, so shared edges cost only once. Now discard edges that have newly become bare (were in triangles in $H_0$). These last discards destroy no triangles. Denote the resulting base by $H_*$.

Every monochromatic template edge survives, since it was already bare. Thus $F_*=F\cap H_*$ has independence number at most $2p$, and all $az$ survive. Even if $zy$ used to be a template edge, it is now optional. All $U_i$ are safe in $H_*$ since its bare edges were bare in $H_0$.

Whatever positions are chosen, the added edges form a matching and no optional pair has a common neighbour in $H_*$. No triangle can use two added edges or just one. All switches are therefore bare, no four-clique arises, and the permanent template stays bare. With $zy$ chosen, $a,y$ have no common neighbour in the base and the only change at these points is the contact $zy$. Since $az$ survives, $z$ is their unique common neighbour. Inside $U_i$ the only new forbidden sets are the pairwise disjoint switched edges of its own batch. This proves (3).

### What is actually lost

It is unnecessary to clear a whole cut. Let $R$ be the union of the optional edges present initially and the selected bichromatic edges. With $L$ the list of all optional pairs,
$$
 |R|\le |L\cap E(H_0)|+
         \sum_{uv\in L}|N_{H^-}(u)\cap N_{H^-}(v)|.                 \tag{4}
$$
Every affected triangle contains a point of a record, since every edge of $R$ touches a switch endpoint. Discarding newly bare edges does not itself destroy any further triangle. More precisely for every $S$ safe in **any** switch position, the old $H_0$ conflicts inside $S$ each contain an edge of $R[S]$. Thus
$$
                    s_{H_0}(S)\ge |S|-\tau(R[S]),                   \tag{5}
$$
where $\tau$ denotes vertex cover. Indeed a cover removes every lost conflict, since a bare edge of $H_0$ outside $R$ stays bare and a triangle avoiding $R$ survives in full. This also means the entire old conflict system on points outside the switch endpoints is retained, even if some old edges there lose their last tip. If every retained $y$ is outside $T$, the full template survives.

## 5. The common excess which no switch can kill

There is a limitation coming from the same Ramsey order. Let $m$ denote the number of retained records, $Y$ their points $y$, and $b'=|T|+|X|-M(c-t)\ge b$. If $m<b'$, the family of $(c+1-t)$-sets safe **for all positions simultaneously** has transversal number at least
$$
                                  b'-m.                              \tag{6}
$$
Indeed delete $Y$ and any further set of fewer than $b'-m$ vertices from $H_0$. Smaller-cap comparison supplies an intrinsically safe set of that size, which stays safe in $H_0$ and hence in the base. It avoids every optional edge because all of them use $Y$. This argument applies even to an arbitrary collection of such bare additions sharing a common cover of order $m$, provided the unchanged base is four-clique-free and additions create no triangles. In that generality apply the deletion directly to the base.

In the construction as stated this escape is **automatic** whenever $b\ge 2p$. Before the last step fewer than $b$ points have left, each earlier record cost at least three points, and the last step has at most $p$ records. Hence
$$
                 m\le\lfloor(b-1)/3\rfloor+p.
$$
For $b\ge 2p$ this is strictly below $b$. If $b\ge 6p$ then $2m<b$, so the common excess can even avoid $Y$ and all the rival points $z$ together. By (1) each such excess still has original-conflict transversal number at least $g-t$, since it meets the permanent template in at most $2p\le h$ points. For the common excesses chosen in $H_0$ by this deletion proof, at least $g-t$ distinct labels of $T$ must appear. Removing the labels kills every original conflict there because $H_0$ retained all original conflicts inside $X$. Installing such a conflict can never complete a triangle using a template edge.

## 6. Scale and scope

For a failed column at the linear scale of [FractionalColumns](FractionalColumns.md), use $h=r/8$, $p=\lfloor h/2\rfloor$ and sufficiently small fixed column density so that $|T|\le M(p)$ by Ramsey growth. When $D=\Omega(C)$, take $d=t=\lfloor D/3\rfloor$. Since $|N|\le2(C+1)$ and $n>M(C)\ge M(C-d)+M(d)$, we have $b=\Omega(n)$, $K=O(1)$ and $3p\le c+1-t$ for large $C$. Thus **one installation has linearly many records in the order**, with fixed excesses of exactly the comparison size. There are at least $\Omega(n/C)$ batches since each uses at most $p$ records. Choosing independently whether to switch one record per batch realizes every survival pattern on these prescribed excesses.

The price is possible loss of template edges and of contacts counted by (4). The construction need not extend the earlier installations. Here (6) leaves a common family with transversal number of order $n$. Optimizing the bits on these records alone cannot finish the reduction. Any attempt using only bare additions to this base needs a union of potential contacts with vertex cover at least $b'$ to escape this argument.

[Finite checks](synchronized_contacts.py) test the colouring, support protection, removal of newly bare edges and exact switch identity.
