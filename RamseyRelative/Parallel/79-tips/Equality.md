# Equality on one edge

These are paper consequences of [the return](README.md). Keep the original $xy,Z,B,D_x,D_y$. Write

$$
 P_0=V\setminus(\{x,y\}\cup B),\quad J_s=D_s[P_0],\quad
 r_s=\tau(D_s)-1,\quad p=C-2.
$$

In a link calculation $t$ denotes the endpoint other than $s$. Assume equality in (1) of the report.

## 1. Quantifiers on covers

For **every** minimum hit $H$ and **every** choice of optimal covers $F_s$ of $J_s-H$, the return proof forces

$$
 |F_s|=r_s,\quad F_x\cap F_y=\varnothing,\quad
 |R|=M(p),\qquad R=P_0\setminus(H\cup F_x\cup F_y).
$$

In fact the minimum cover size of $(J_x\cup J_y)-H$ is $r_x+r_y$, since one could have used a single joint cover. Any full minimum cover $A_s$ loses exactly one point on restriction to $P_0-H$. It must cover the deleted edge $tz$ found using a genuine witness. No other point of $A_s$ can be lost.

If $h_g\ge2$, every $A_s$ contains $t$, since otherwise it would lose all the genuine tips of a minimum hit. In this case one can fix $A_s-t$ on both sides independently of $H$. If $Q=P_0\setminus((A_x-y)\cup(A_y-x))$, then $|Q|=M(p)+h$. Every intrinsic $(p+1)$-set there returns both endpoints with only possible $xy$ defects. For each minimum hit $H$ and each $z\in H$ there is such a set meeting $H$ exactly in $z$, by applying smaller-cap comparison to $Q-(H-z)$. Avoidance of all $H$ would contradict the record condition even if $z$ restored some marks. This forces contacts for all those hits on a single graph.

Now assume $h=1$ and put $K=\bigcap_W(W\cap Z)$ over all recorded sets. Thus $K\ne\varnothing$ and $L=\varnothing$ by (2) of the report. All tips have both spokes thick. The next results concern $|K|\ge2$, including $K=Z$ of any size at least two.

**Full covers.** For every $z\in K$, each $A_s$ contains exactly one of $t,z$. If $t\notin A_s$, all of $Z$ must be in $A_s$ since every $tz$ is in $D_s$. Equivalently every maximum independent set of $D_s$ either contains $t$ (and no tips), or contains **all of $K$** and misses $t$. For $K=Z$ this answers the all-tips question. For proper $K$ the argument imposes all of $K$ in the second alternative, with no such inference for $Z-K$.

Both sides cannot admit minimum full covers avoiding the other endpoint. Restrict two such covers after deleting $z\in K$. Their intersection would contain $K-z$. In fact if both exist, the union saves at least $|Z|-1$ beyond (1). After interchanging ends if necessary, every $A_x$ therefore contains $y$.

**Residual covers.** Denote by $\mathcal F_s(z)$ the family of minimum covers of $J_s-z$, viewed as subsets of $P_0$. Every member has size $r_s$. For any distinct $z,w\in K$,

$$
 \mathcal F_s(z)\cap\mathcal F_s(w)
 =\bigcap_{u\in K}\mathcal F_s(u)
 =\{F\subseteq P_0:F\text{ covers }J_s,\ |F|=r_s\}. \tag{5}
$$

Indeed an edge missed on $J_s$ would have to contain both $z,w$, which are nonadjacent. Conversely any such full residual cover avoids $K$ or its restriction would improve a minimum. Call it a common cover. Common covers exist exactly when some minimum $A_s$ contains $t$. In the reverse direction add $t$ to the common cover. No vertex of $B$ is a marked neighbour of $s$, so this covers $D_s$. At least one side has common covers.

For $z\in K$, the union of all members of $\mathcal F_x(z)$ is disjoint from the corresponding union at $y$. For distinct $z,w$ there is also the exchange

$$
 F\in\mathcal F_s(z),\quad w\in F
 \quad\Longrightarrow\quad (F-w)+z\in\mathcal F_s(w).
$$

The new cover handles all edges through $z$ and the others not through $w$ were already covered. Consequently, for each pair $\{z,w\}$ at most one side permits this exchange. More generally, for nonempty $A\subseteq K$,

$$
 \sum_{s=x,y}\big(r_s-\tau(J_s-A)\big)\le |A|-1. \tag{6}
$$

Each summand is nonnegative. Apply the return with the larger hit $A$ and substitute equality at a singleton. If a minimum full cover $A_y$ avoiding $x$ exists, its restriction after deleting $A$ saves $|A|-1$ on the $y$ side. Thus $\tau(J_x-K)=r_x$, and every member of every $\mathcal F_x(z)$ avoids all of $K$. None of this identifies arbitrary minimum joint covers with a disjoint pair of individual minima.

## 2. Intrinsic lifts and their forced edges

First take any minimum $H$, allowing $h>1$, and any optimal $F_x,F_y$ as above. Put $D=H\cup F_x\cup F_y$. For every $d\in B\cup D$, smaller-cap comparison on $G[R+d]$ gives an intrinsic $(p+1)$-set. **Every** such set uses $d$. Otherwise its edges still have supports outside the two endpoints, so the proof of the return would give a missed record. This argument allows $d$ to have restored marks. Dropping a selected $d$ leaves an intrinsic $p$-set $U$ of $G[R]$, since no selected edge could have depended on that selected $d$ as its sole witness. Call this a lift of $U$ at $d$. Thus $S(G[R])=p$.

For $d\in P_s=B_s\cup F_s$ the other endpoint $t$ can always join the lift in ambient safety. For a bare contact $d$ this uses $dt$ absent. For $d\in F_s$ the opposite cover $F_t$ still works and any selected edge already has a support off $t$. In the latter case adding both ends must produce a triangle

$$
                         sdu,\qquad u\in U,\quad du\text{ marked in }G[R+d]. \tag{7}
$$

Indeed there is no bare conflict, no triangle through $t$ alone, and none through $s$ alone avoiding $d$. Defects on $xy$ alone would give a record missing $H$. Thus (7) is compulsory as a disjunction, even when there are other defects.

For fixed $U,s$ the labels in $P_s$ lifting $U$ form a clique and any two have a common neighbour in $U$. Otherwise add two such labels and $t$ to $U$ to get $C+1$. The individual additions with $t$ are safe. The pair if present is marked through $s$, and a triangle with $t$ would make a $K_4$ together with $s$. Hence a triangle with $U$ is necessary. A clique in $N(s)$ has at most two points, and each bare contact is isolated there. In particular the number of distinct intrinsic tops on **this** $R$ is at least

$$
 \max_{s=x,y}\bigl(|B_s|+
       \max\{\alpha(G[F_s]),\,\lceil |F_s|/2\rceil\}\bigr).
$$

**Partial signing test.** For $d\in F_s$, in $G[R+d]$ list all marked $du$ with $u\in R\cap N_G(s)$. No partial signing splitting every touched triangle can mark all listed edges with the same nonzero sign. Orient that sign negative and erase all positive edges. Every negative edge becomes bare. Every destroyed triangle contains such a pair, and old bare edges stay bare. Every new safe set was therefore safe before and cannot use any listed pair. This contradicts (7) and smaller-cap order on the edited graph. In particular a sole listed edge cannot even be touched. This uses the method of [64, Pair §1][pair] for an entire disjunction, without any assertion that $G[R+d]$ is itself optimized.

## 3. Two common covers

Return to $h=1$, $|K|\ge2$. Whenever both sides have common covers $F_s$, fix **any** pair. Set

$$
 Q=P_0\setminus(F_x\cup F_y),\qquad R_z=Q-z\quad (z\in K).
$$

Then $|Q|=M(p)+1$. Every intrinsic $(p+1)$-set $T$ of $Q$ produces a record on adjoining $x,y$, so contains **all of $K$**. Such sets exist by order and no larger set is possible since either endpoint alone returns. For each $z\in K$, $T-z$ is an intrinsic top of $R_z$ by the selected-support argument. More generally a $(p+1)$-set in $Q$ avoiding any $z$ cannot become safe merely by retaining $z$ as an unselected support.

**A strict inequality test.** No two distinct $z,w\in K$ may be made to have disjoint neighbourhoods in $G[Q]$ by erasing the positives of a partial signing splitting every touched triangle. The empty signing is allowed. Otherwise the edit preserves all old prohibitions as in §2. Now insert $zw$. It is absent originally, becomes bare, and creates no triangle. All intrinsic $(p+1)$-sets are destroyed on order $M(p)+1$, impossible. In particular $z,w$ need a common neighbour **inside $Q$**.

A sufficient condition for this separation is to assign every common neighbour $a$ to one of $z,w$ so the assigned spokes are marked in $G[Q]$ and, at each endpoint, the components of its $Q$-link meeting assigned points are bipartite with those points on one shore per component. Sign the spokes to each such component by its bipartition, assigned side positive. Every touched triangle splits. The two signings coexist because $zw$ is absent. Thus if a pair of endpoint-containing minimum full covers gives this separation after dropping the endpoints from the covers, equality is impossible. If the cover counts already lose extra or intersect, strictness follows directly from §1.

**Overlap across deletions.** Fix any such $T$. For each $s$ and $d\in B_s\cup F_s$, at most one $z\in K$ allows $(T-z)+d$ as a lift on $R_z+d$. Indeed $T+t$ is an ambient maximum. Its union with $d$ must have a conflict, and any successful lift makes $(T-z)+d+t$ safe. Thus every conflict contains $d,z$. Two different successful tips would be adjacent. In fact $dz$ must be thick. It cannot be bare since $d,z$ are neighbours of $s$. A triangle through $t$ is impossible by $K_4$-freeness. The conflict needs a further vertex of $T$, giving a second support besides $s$. In particular bare contacts of $s$ never lift these tops.

If $q$ denotes the number of intrinsic $(p+1)$-sets on $Q$, write $A_s(z)=\{d\in F_s:dz\text{ is not a thick edge of }G\}$. On each $R_z$ the number of intrinsic tops is at least

$$
                     q+|B_s|+\alpha(G[A_s(z)]) .
$$

The $q$ projected tops are distinct and none works for these additional labels. The clique argument gives the extra terms. Across all deletions the same $T$ cannot serve a fixed label twice.

## 4. Several hits on exactly the same remainder

Suppose $F_s\in\mathcal F_s(z)$ contains some $w\in K-z$. The other side has a common cover. Indeed a full cover there avoiding $s$ would put $w$ into its restriction at $z$, an overlap. Choose **any common** $F_t$ there and keep it fixed. Write $A=F_s\cup\{z\}$, $K'=A\cap K$.

For every $u\in K'$ use the hit $\{u\}$ and covers $A-u,F_t$ by §1. Thus

$$
                     R=P_0\setminus(A\cup F_t)
$$

is unchanged. For every $d\in A$ choose $u\in K'$ different from $d$. Now (7) and the partial signing test apply to **every** such $d$, including $z$. All individual lifts at $B_s\cup A$ can take $t$, so the clique and common-neighbour argument of §2 applies simultaneously to this enlarged set on the same $R$, regardless of which hit justified a lift. This conclusion uses a common cover on the other side. Arbitrary residual covers need not survive a change of hit.

In particular if a full minimum cover $A_y$ avoids $x$, it contains **all of $Z$** and its restrictions give $A=A_y$. Choose any common $F_x$. There must be at least $|B_y|+\alpha(G[A_y])\ge |B_y|+|Z|$ distinct intrinsic tops on this one remainder. Each tip $d$ individually needs an edge as in (7), and no two tips can use the same top. This is stronger than counting $|Z|-1$ surviving tip labels separately at each deletion.

The two possibilities in §§3–4 cover equality when $|K|\ge2$. If both sides admit endpoint-containing full covers, §3 applies. Otherwise §4 applies to a side avoiding the endpoint. They need not be mutually exclusive. For a unique compulsory tip, §2 still holds, but neither exchange over two tips nor the enlarged lift count follows by this reasoning.

[pair]: https://github.com/Drefetr/open-math-agents/blob/3d6e18b84202267b304026bfaca1abf3fc0c70d7/RamseyRelative/Parallel/64-thick/Pair.md
