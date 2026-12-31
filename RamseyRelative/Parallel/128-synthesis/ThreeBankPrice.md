# Pricing covered links with three safe sets

A random subset of the returning owners removes the large additional bill in [ArbitraryOwners](ArbitraryOwners.md) from the **rank comparison**. There is no need to delete all surviving tips of two-owner triangles. The argument gives an explicit Ramsey jump and one allocation of disjoint link edges at every scale. At linear owner count the allocation uses a positive fraction of the order.

## 1. Finite theorem

In one four-clique-free graph of safe rank $C$, freeze all bare edges and triangles. A safe set contains neither. Put $d_F=C-|F|$ and let $c_E(Y)$ be the fewest omissions from $E$ to admit the disjoint safe set $Y$. Define the nonnegative maximum net payment
$$
 H=\max_{V,E,Y}\big(c_E(Y)-|Y|-d_V-d_E\big)_+,
 \qquad V,E\text{ disjoint safe},\quad Y\subseteq V .
$$
Any upper bound for this maximum also works below. In particular
$$
                   c_E(Y)\le |Y|+d_V+d_E+H .                        \tag{1}
$$

Let $S,W,R$ be disjoint safe sets. Let $P\subseteq S$ have **no** triangle with one vertex in $P$ and two in $W\cup R$. There are no restrictions on triangles with two vertices in $P$, or on bare contacts. Then
$$
                 \boxed{|P|\le101(d_S+d_W+d_R+H).}                 \tag{2}
$$
Equivalently the three sets force a payment at least $|P|/101-d_S-d_W-d_R$. The proof only uses (1) on specified sets built from these same banks. It does not require first failure, a lower bound on the order, or previous exchange theorems.

## 2. The mixed conflicts that survive a partial return

Write $D=d_S+d_W+d_R+H$. For $w\in W$ its blockers on $P$ are bare neighbours as singletons and pairs forming triangles with $w$. Clean $P$ until each nonempty family has a common point. If a family has no common point it contains two disjoint blockers, since an intersecting family of pairs without a common point is a triangle, impossible in a link. Reserve and delete the points of two such blockers. After $l$ steps the owners used in $W$ have size at most $l$ and cost at least $2l$ on $S$ by the disjoint reservations. Apply (1) with $V=W,E=S$ to get $l\le D$. Write $Q$ for the remainder, $|Q|\ge |P|-4D$. Choose one centre per nonempty family on $Q$.

For $J\subseteq Q$ let $W_J$ and $R_J$ be the points of $W,R$ with a blocker contained in $J$. As there are no individual link edges on $W\cup R$, these are exactly the compulsory omissions to admit $J$ on the respective banks. Thus
$$
 |J|-d_W\le |W_J|\le |J|+d_S+d_W+H
$$
and likewise for $R$. Put $F_J=(W-W_J)\cup J$, a safe set of deficit at most $2d_W+d_S+H$.

**The key inequality** is
$$
                c_{W-W_J}(R_J)\le 2d_S+2d_W+3d_R+3H\le 3D.         \tag{3}
$$
Indeed $c_J(R_J)\ge |J|-d_R$. Any remainder of $J$ compatible with $R_J$ can take back *all* of $R-R_J$, since the latter have no blockers on $J$ and no triangle uses one owner and two bank points. For the full insertion into $F_J$, omissions on the two disjoint parts must pay at least their separate prices. Hence
$$
 c_{W-W_J}(R_J)+|J|-d_R
 \le c_{F_J}(R_J)
 \le |R_J|+d_R+d_{F_J}+H .
$$
Use the preceding upper bounds to get (3). Mixed constraints between the two parts of $F_J$ need not be ignored in the actual minimization.

## 3. Exposing conflicts without private exterior witnesses

Set $X=R_Q$. Among the forbidden cliques in $W\cup X$ take a maximal list with pairwise disjoint **$W$-parts**. Denote a member by $A\cup B$, where $A\subseteq W,B\subseteq X$. Both parts are nonempty and $|A|+|B|\le3$. Let $a$ be the sum of $|A|$ over the list. The $W$-parts together hit all conflicts, so
$$
                  a\ge c_W(X)\ge |X|-d_W\ge |Q|-d_R-d_W .          \tag{4}
$$
No disjointness is imposed on the $B$'s.

Choose $J$ by independent fair coins on $Q$. For one list member, include one chosen blocker on $Q$ for each $x\in B$, and exclude the chosen centre of each $w\in A$ that has one. These instructions are consistent. A point requested both ways would be adjacent to $x$ and $w$, and $xw$ is an edge of the forbidden clique. This would make a triangle with one point of $Q$ and two in $W\cup R$.

The instructions guarantee $B\subseteq R_J$ and $A\subseteq W-W_J$. If $|A|=1$ they fix at most five coins. If $|A|=2$ they fix at most four. In both cases the survival probability is at least $|A|/32$. Every surviving conflict costs a separate omission on the $W$ side. By linearity, even if events for different cliques are incompatible,
$$
                    a/32\le \mathbb E c_{W-W_J}(R_J)\le 3D .
$$
Combining with (4) gives $|P|\le 4D+d_R+d_W+96D\le101D$. This proves (2).

## 4. Exact Ramsey jump after a common cover

Now let $n>M(C)$ at the least failing cap, where $M(i)=R(3,i+1)-1$ and $M(0)=0$. Let $S$ be any safe set and $U$ disjoint from $S$, with $k=n-|U|$. Suppose the links of $P\subseteq S$ have no edges on $U$. Any common vertex cover removed from the exterior counts in $k$. Choose $W$ as an intrinsic maximum in $U$ and $R$ as an intrinsic maximum in $U-W$. Both are originally safe. For each $1\le j\le C$,
$$
      k+|W|<n-M(C-j)
      \quad\Longrightarrow\quad
      |P|\le101\big(d_S+H+2(j-1)\big).                              \tag{5}
$$
Indeed both deficits are then at most $j-1$ by smaller-cap comparison. Equivalently, for
$$
        j=\left\lceil (|P|/101-d_S-H)/2\right\rceil>0
        \quad\text{one has}\quad
        k+C\ge n-M(C-j)>M(j).
$$
The strict inequality follows by disjoint union. No monotonicity of consecutive jumps is used. In particular
$$
            |P|=O\big(d_S+H+\sqrt{(k+C)\log(k+C+2)}\big)            \tag{6}
$$
by [classical Ramsey growth](RankLoss.md). The price here is for a reduced rank $j$. The full simultaneous return after a further deletion in ArbitraryOwners is a different conclusion.

## 5. One allocation for every scale

Start with any exterior $U_0$ disjoint from $S$, with $k_0=n-|U_0|$. In each round visit owners in a fixed order. Give each still active owner one edge of its link on currently unused exterior points if possible, permanently reserving both endpoints. Retire the owner otherwise. Let $h_s$ be its final count. This process terminates and all reservations are disjoint.

For each integer $h\ge1$, after round $h$ (or earlier termination) at most $2\sum_s\min(h,h_s)$ points have been used. All $s$ with $h_s<h$ have empty links on the rest. Thus with
$$
               K_h=k_0+C+2\sum_{s\in S}\min(h,h_s)
$$
the **same** allocation satisfies
$$
 K_h<n-M(C-j)\quad\Longrightarrow\quad
 |\{s:h_s<h\}|\le101\big(d_S+H+2(j-1)\big).                         \tag{7}
$$
This keeps the savings from unfinished lists at all thresholds simultaneously.

In particular suppose $S$ is maximum, $H=o(C)$ and $k_0=o(C^2/\log C)$. For every fixed $0<\eta<1$ there is $c_\eta>0$ such that all but at most $\eta C$ owners receive at least $\lfloor c_\eta C/\log C\rfloor$ edges for all sufficiently large $C$. Take $j=\lfloor\eta C/404\rfloor$. The right side of (7) is below $\eta C$ eventually, while $n-M(C-j)>M(j)=\Omega_\eta(C^2/\log C)$. Use $K_h\le k_0+C+2Ch$ and choose $c_\eta$ sufficiently small. The matching reservations therefore occupy $\Omega(n)$ vertices. Indeed $n=O(C^2/\log C)$ since deleting a closed neighbourhood of size at most $C+1$ leaves intrinsic rank at most $C-1$.

For $H\le C^{1-\epsilon}$ as in [ArbitraryOwners, Section 4](ArbitraryOwners.md#4-synchronizing-then-reserving), use its synchronized exterior $U_2$ as $U_0$. The same matching counts apply, losing another $o(C)$ owners if we require synchronized shores. Reserve the distinct partners there by the same load-five Hall argument. Thus a positive fraction of the entire graph now participates in the synchronized matchings. Neither the partners nor the allocation need to be reselected as $h$ changes. Choose partners once for all synchronized owners with nonempty lists.

## 6. Prescribing the later selections

The finite estimate also prevents the witnesses from concentrating in a few later selections. In the synchronized setting let $S_0$ be the owners retained by the synchronization, and choose for each $s\in S_0$ either shore $A_s$ of its link on $U_2$, ignoring isolates. The choice may vary by owner. Take any disjoint safe $W,R\subseteq U_2$.

For every $P\subseteq S_0$ remove $Z=(W\cup R)\cap\bigcup_{s\in P} A_s$ from the two banks. This hits every relevant link edge. Apply (2) to the reduced banks to get
$$
                |P|\le 101|Z|+101(d_S+d_W+d_R+H).                   \tag{8}
$$
Hall's theorem, with 101 copies of each bank point and $\lfloor101(d_S+d_W+d_R+H)\rfloor$ universal dummy points, assigns all but at most that many owners a point of their chosen shore in $W\cup R$, with load at most 101. In particular, if the chosen shore sees the majority of the early partners, **each assigned point sees the entire corresponding partner list on that side**. This is one assignment for a given system of choices. The other shores can be tested separately.

For any $r$ disjoint safe banks in $U_2$ of deficits at most $d$, all but at most
$$
                      202\binom r2(d_S+2d+H)
$$
owners in $S_0$ meet **both shores in all but at most two banks**. Indeed for each pair at most $101(d_S+2d+H)$ owners miss the first shore in both banks by (8), and similarly for the second. Outside the union of exceptions each shore is missed at most once. In particular the statement holds for all but $o(C)$ owners when $r^2(d_S+2d+H)=o(C)$. A growing list is available. With the parameters of ArbitraryOwners, take $r=\lfloor C^{2\lambda}\rfloor$ successive intrinsic maxima in $U_2$. Their deficits are $O(C^{1-9\lambda})$ since the total missing order is $O(C^{2-20\lambda}+rC)$.

## 7. Remaining issue

For a linear group of owners, (5) under small net payment forces a common cover of order comparable to the entire graph. Producing such a large cover does not contradict the comparison. The additional information in (7) is a distribution of actual disjoint witnesses, not an order gain. The other branch, a large net payment, also requires a separate recovery argument.

[Finite checks](three_bank_price.py) exercise the two collision sizes, repeated exterior points, the separate omission accounts and simultaneous round counts.
