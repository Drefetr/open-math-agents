# Round 6 · 67 · A single crossing at signing distance one

## 1. Result and scope

The unrestricted comparison remains open. Here are paper comparisons at cost four, including when deleting the crossing raises independence. They apply to **each** orientation and cover satisfying the hypotheses below. One successful choice suffices. The following are some direct consequences, with the option to interchange $x,y$.

* If deleting either crossing endpoint leaves either support $U_i$ independent, the comparison holds. In particular this pays **$P_x=\{v\}$**.
* Let $P_x=\{p\}$ with $p\ne v$. If every exchange uses $p$, failure forces **both endpoints outside $X$ and each adjacent to $X$**, and forces a second exchange through $x$ in a different extremizer. Section 4 gives the precise ranks.
* Still at a singleton, suppose $v\notin Y$. If $N_T(v)-\{a\}$ misses $X$, then failure forces $N_T(t)-\{a,v\}$ to meet $Y$ for **every** $t\in\{a,v\}\setminus X$. In particular if $v$ lies outside $X\cup Y$ and has no neighbour in $X\cup Y$ other than possibly $a$, comparison holds, regardless of its contacts with $P_y$. Section 5 gives stronger separate row tests and requires no hypothesis on which exchanges use $p$.
* Section 6 gives a different comparison by component flips. For $P_x=\{p\}$ with $p\ne v$, take $d=a$ or $v$ outside $U_y$ and put $H=S-\{d\}$, $W=N_T(d)$. Flip the components of $T[U_y]$ meeting $H\cap P_y$. If the original $Y$ vertices of those components all lie in $W\setminus H$, the comparison holds. The full test uses actual near sets and allows further row changes.
* Combining both constructions in §7, if $P_x$ is a singleton and both $|U_x|=|U_y|=4$, then failure forces $X$ to meet $N_T(v)-\{a\}$, with two specified private tops on the other support.

The exterior graphs in these assertions may be changed. In particular the seven-site proof does not require the independence bound $q$ after erasing the crossing. No minimality of the signing, marked edges, bare edges or link formula is assumed.

### Hypotheses and order

Let $G$ be finite and $K_4$-free. A safe set contains neither a triangle nor a bare edge (an edge in no triangle). Assume $S(G)\le C$, $C\ge8$, and a signing off $r$ splitting each surviving triangle. This is the range at a first failure as in [48, Bridge §§1–3](../48-synthesis/Bridge.md). Use the bare edges of the ambient host plus the red edges on $G-r$ as $K$. This graph is triangle-free and its independent sets are ambient-safe. Intrinsic safety on an induced restriction implies ambient safety. We need no converse. The artificial graphs below are triangle-free, so their intrinsic safe sets are their independent sets.

Assume $b$ is the unique bare neighbour of $r$. In the link on its marked neighbours let $x,y,z$ cover the blue edges. Use the reductions of [40 §§1–4,9](https://github.com/Drefetr/open-math-agents/blob/f6a3177cd7ef5834c9e716a8b5f224a1efea1e78/RamseyRelative/Parallel/40-one/README.md). Take $xy$ red, $xz,yz$ host nonedges. Complete all addable blue link edges at $z$ first. Their other ends are independent in the host link by $K_4$-freeness, so simultaneous addition creates no triangle. Use the updated side throughout.

Write $M(k)=R(3,k+1)-1$, $q=C-1$, $T=K-\{b,x,y,z\}$. Let $R_i$ be the row of neighbours of $i$ in $T$ in this side, $P_i$ its blue link neighbours there and $U_i=R_i\cup P_i$ for $i=x,y$. Write
$$
 X=R_x,\quad Y=R_y,\quad P=P_x,\quad Q=P_y,\quad
 B=R_b,\quad D=R_z,\quad S=B\cup D.
$$
Suppose the only edge of $T[S]$ is $av$, with $a\in B$, $v\in D$. Thus $a\notin D$, $v\notin B$. We argue under failure from now on, obtaining comparisons by contradiction. The requested critical case is $\alpha(T-av)=q+1$, where $-av$ deletes an edge. We will indicate where criticality is needed.

A top and a near are independent sets of sizes $q$ and $q-1$ unless a different rank is stated. A hit meets every independent top in the indicated graph. The following facts are used repeatedly.

1. Independent sets of $T$ can take $r$ safely, so $\alpha(T)\le q$. Each $U_i$ is a hit since a missed top could take $r,i$. The two supports are disjoint. A common retained contact makes a retained triangle and one involving a blue rim contact makes a $K_4$ with $r,x,y$. Each support has independent shores $R_i,P_i$. The cover exchanges of 40 force $P,Q$ each to meet $D$ in failure. For example replacing $x$ by $P$ would otherwise give an independent cover together with $y,z$ and one could append a vertex on that cover and $b$. Also $B$ misses all rim vertices.
2. Each of $S,B\cup R_i,D\cup R_i$ hits tops, and $S\cup R_i$ hits nears. Append the relevant two or three of $b,z,i$ in $K$ on a miss.
3. Failure of $|G|\le M(C)$ forces $|G|=M(C)+1$ because $K$ already has cap $C$. Since $M(C)\ge M(q)+4$ and $|T|=M(C)-4$ in failure, $|T|=M(q)$ and $\alpha(T)=q$. Thus either **one extra vertex at cap $q$** or **five extra at cap $C$** over $T$ suffices. In any extremizer an independent hit would give one further vertex at unchanged cap. The only Ramsey inputs needed here are order inequalities from [60, Bridge §§1–3](../60-synthesis/Bridge.md), including the paper three-step gain of thirteen for §7. No transfer of traces by induction is made.

A row is the old neighbourhood of a new site. Triangle-freeness follows whenever rows are independent, rows at adjacent sites are disjoint and the site graph is triangle-free. For a selection of independent sites the old independent part must miss the union of their rows.

## 2. Endpoint deletion and replacement

Take either endpoint $d$ of $av$, let $e$ be the other and set
$$
 E=T-d,\qquad H=S-\{d\},\qquad W=N_T(d).
$$
Both $H,W$ are independent hits of $E$ and $H\cap W=\{e\}$. The hit tests use $S$ and adjoining $d$ respectively. Also $H\cup(R_i-\{d\})$ hits every near of $E$ by §1.

**Two-site repair.** Any independent hit $Z$ of $E$ with $H\cup Z$ meeting all its nears suffices. Add two nonadjacent sites on $H,Z$. Singletons exclude tops and the pair excludes nears, giving $|T|+1$ at cap $q$. In particular take $Z=U_i-\{d\}$ when independent. This proves the endpoint singleton assertion. More generally every independent enlargement of $R_i-\{d\}$ in $E$ must miss a top in failure.

**Transfer to another extremizer.** Install just one site $c$ on $H$, or any independent enlargement of $H$, giving $T_d$ of order $|T|$ and cap $q$. Now **both** $U_i-\{d\}$ are disjoint bipartite hits of $T_d$. Indeed a top containing $c$ leaves a near missing $H$, hence meeting both retained rows. For any hit $F\supseteq R_i$, the same argument makes $F-\{d\}$ a hit of $T_d$. Every hit in either extremizer has at least four points by the preceding gap $M(q)-M(q-1)\ge4$. Hence
$$
       |F|=4,\quad F\supseteq R_i \quad\Longrightarrow\quad
       F\cap\{a,v\}=\varnothing.                                      \tag{1}
$$

There is also a useful exchange consequence independent of the signed rows. In failure **any two independent hits of $E$ intersect**, or adjacent sites on them give $|T|+1$ at cap $q$. Thus neither $H$ nor $W$ can lose $e$ while remaining a hit. A top meeting $W$ only at $e$ is exactly a top that gains $d$ on erasure. In particular criticality itself follows at extremal order for a unique crossing.

## 3. The shared near and simultaneous leaf enlargements

Use the three rows of [49 §4](https://github.com/Drefetr/open-math-agents/blob/25e6995b318a88fc6b657c60308c77a9902edbd0/RamseyRelative/Parallel/49-fifth/README.md) on
$$
 J=T-\{a,v\},\qquad A=N_T(a)-\{v\},\quad V=N_T(v)-\{a\},\quad L=S-\{a,v\}.
$$
They are pairwise disjoint independent hits of $J$. For $A,V$ append their respective endpoints on a miss. For $L$ use $S$. Disjointness uses triangle-freeness and the sole edge on $S$.

There is an exact bijection
$$
 I\subseteq J,\quad I\text{ independent},\quad |I|=q-1,\quad I\cap(A\cup V)=\varnothing
 \quad\longleftrightarrow\quad I\cup\{a,v\}\text{ independent of size }q+1\text{ in }T-av .
$$
The two old tops are $I+a,I+v$. Conversely **any** two old tops with common part $I$ and respective differences precisely $\{a\},\{v\}$ work by union. Also $I$ dominates $J$. Any vertex of $J-I$ missing $I$ must see both $a,v$ by the two top bounds, contradicting triangle-freeness. The newly independent **$q$-sets** instead have a common part of size $q-2$ and give two old **nears**. We use no domination assertion at this lower rank.

For any two independent enlargements $A^+\supseteq A$, $V^+\supseteq V$ avoiding $L$ in $J$, one can install the path on rows $A^+,L,V^+$ at cap $q$ exactly if every exchanged near $I$ meets $A^+\cup V^+$. Indeed each singleton hits tops and the only pair must exclude nears. The leaves may overlap. Permuting the original three rows gives the other two tests, with their own near families.

Here is a way to continue **even when that test fails**. Work first with $P=\{p\}$, $p\ne v$, $v\notin Y$. We have $p\in D$ and $p\notin A\cup V$ by the sole crossing. In $T-av$ join $a$ to $A^+$ and $v$ to $V^+$, retaining all old edges except $av$. Require $X,Y$ still independent, automatic when neither endpoint belongs to either row. This is triangle-free and $S$ stays independent. The surviving new sets of both ranks are precisely the corresponding common parts avoiding both enlarged rows, together with $a,v$.

Use a path with rows
$$
                    X,\quad Y,\quad \{p,v\},\quad B
$$
and a fifth site on $S$ isolated from the path. One can independently enlarge $X,Y$ provided they stay independent and all consecutive rows stay disjoint. **The exact remaining test** is that every surviving exchanged $(q+1)$-set meets both final retained rows.

Indeed old tops are paid at each independent path pair by §1. Every new $q$-set meets both $B$ and $\{p,v\}$, so all three path pairs are paid. A larger old part has size exactly $q+1$ and needs to meet all four rows, giving the stated test. With the fifth site the old part avoids $S$, hence uses no erasure, cannot be a top and if a near meets both retained rows. This also proves necessity for these rows by taking one missed site.

Thus in failure, for **each common pair of enlargements** there is an actual surviving exchange missing one final row. Its core $I$ meets $B-\{a\}$ and $D-\{v\}$ by applying the two relevant pair hits to $I+v,I+a$ respectively. If the exchange misses $X$, it contains $p$. If the exchange misses $Y$, $I$ meets $Q$ since $a\notin Q$ and $I+a$ is a top. These conclusions concern the same $I$. For example if all exchanges avoid $p$, $a\notin X$ and $A\cap Y=\varnothing$, adding $a$ to $Y$ in the original erased graph pays the comparison when $v\notin Y$.

## 4. When every exchange uses the singleton

Still let $P=\{p\}$, $p\ne v$. Here there is **no** restriction on $Y$. Put
$$
 E_0=T-p,\qquad F=E_0-av,\qquad H_0=S-\{p\},\qquad N=N_T(p).
$$
Both $X,N$ are independent hits of $E_0$. The condition that every exchange uses $p$ is exactly $\alpha(F)\le q$. Under this condition $H_0$ is an independent hit of $F$. Old tops meet $S$ and new ones contain both endpoints. Also $H_0\cup X$ hits all nears of $F$, as avoiding $H_0$ precludes any use of the erasure.

For **every independent enlargement** $X^+$ of $X$ in $F$, failure now forces
$$
       \{a,v\}\cup I'\ \text{ independent in }F,\qquad
       |I'|=q-2,\quad I'\subseteq J-p,\qquad
       (\{a,v\}\cup I')\cap X^+=\varnothing.                       \tag{2}
$$
Otherwise $X^+$ hits all tops of $F$ and two nonadjacent sites on $X^+,H_0$ pay at cap $q$. Consequently neither endpoint belongs to $X$, and both see $X$, since inserting even one endpoint into $X^+$ blocks every set in (2). These two contacts are distinct by triangle-freeness before erasure.

The graph $E_0+x$ with row $X$ has cap $q$. Equation (2) gives an exchange **through $x$** there after erasing $av$, with common near $I'+x$. On the original side the exchange through $p$ has common near $I''+p$ where $I''$ avoids $N$ and has size $q-2$. We do not identify $I'$ with $I''$. This explains the change of rank even though both graphs have the same extremal order.

One further simultaneous test is available. Put a site $h$ on $H_0$ over $F$. The resulting graph $U$ is extremal at $q$ in failure. Every top through $h$ meets $X$ by the near test. Thus $X\cup\{a\}$ and $X\cup\{v\}$ are both hits of $U$. For any nonempty $D_0\subseteq\{a,v\}$ the independent row
$$
             D_0\cup(X\setminus N_U(D_0))
$$
misses a top of $U$. That top avoids $D_0$ and has nonempty $X$-trace entirely inside $N_U(D_0)$. At $|X|=3$ both four-point hits are subject to §7, in the same $U$.

## 5. Seven sites with two separately chosen rows

Here is a different use of the three hits. It allows two copies of the **same** endpoint row with different deletions and enlargements. No old edge in $J$ changes. Take $P=\{p\}$, $p\ne v$, so $p\in L$. In this section restrict all old rows to $J$, writing $B_0=B\cap J$, $X_0=X\cap J$, $Y_0=Y\cap J$.

Use the following rows in order $0,\ldots,6$ and exactly the indicated edges.
$$
 (F_1,F_2,L,B_0,X_0,Y_0,\{p\}),\qquad
 02,\ 12,\ 13,\ 04,\ 15,\ 45,\ 06,\ 36,\ 56 .
$$
The two new rows must be independent and avoid $L$. Require $F_1$ to miss $X_0$ and $F_2$ to miss $Y_0$. This suffices for triangle-freeness by inspection. There is **no** disjointness requirement between $F_1,F_2$.

Require their union to hit tops of $J$. For the following two tests use $(F,R,R')$ equal to
$$
 (F_1,B_0,Y_0),\qquad (F_2,X_0,\{p\}).
$$
For each require
$$
 F\cup R,\ F\cup R'\text{ hit tops},\qquad
 F\cup R\cup R'\text{ hits nears}.                               \tag{3}
$$
For legal rows these hit conditions are necessary and sufficient for the cap $C$ on this template. The maximal independent site sets are
$$
                  01,\quad035,\quad146,\quad234,\quad235,\quad246 .
$$
Pair $01$ gives the union condition. For $035,146$ the remaining old pair of rows hits tops by §1, leaving (3). In the last three triples $L$ hits all tops, the other pair hits tops by §1, and $L$ together with a retained row hits nears by $b,z,i$. The order is $|J|+7=|T|+5$.

### A local consequence and the exact residual

Suppose $v\notin Y$. Choose **any** $t\in\{a,v\}\setminus X$, writing $L_a=A$, $L_v=V$. Try
$$
                   F_1=V\setminus X_0,\qquad F_2=L_t\setminus Y_0 .
$$
Their union hits tops whenever $t=v$ (it contains $V$), or when $V\cap X_0=\varnothing$. More generally check the union directly. Enlarge either independently subject to the row restrictions.

Before subtracting $X_0,Y_0$, both rows pass (3). For the first near test append $v$ to reach a top missing $B\cup Y$ since $v\notin Y$. For the second append $t$ to reach a top missing $X\cup\{p\}$ since $t\notin X\cup\{p\}$. The singleton-row hit tests before subtraction follow from §3. Accordingly in failure, whenever the union hits, at least one of these two **individual** obstructions exists.

| Row | Actual missed set of $J$ | Its nonempty trace |
|---|---|---|
| $F_1$ | Top missing the final $F_1$ and at least one of $B_0,Y_0$, or near missing all three | All its $V$ contacts lie in $X_0$ |
| $F_2$ | Top missing the final $F_2$ and at least one of $X_0,\{p\}$, or near missing all three | All its $L_t$ contacts lie in $Y_0$ |

In particular if $V\cap X_0=\varnothing$, only the second obstruction is possible, separately for **each** allowed $t$. When also $L_t\cap Y_0=\varnothing$ for one such $t$ this proves comparison. Taking $t=v$ allows $A$ to meet both retained rows arbitrarily. The two copies of $V$ on nonadjacent sites allow this even if no exchange through $a,v$ has previously been eliminated.

## 6. Six sites and component flips

Use $E,H,W$ of §2 and write $L_a=A$, $L_v=V$ as in §5. All four support rows in this section are restricted to $E$. For **any** proper bipartitions $(X',P'),(Y',Q')$ of $U_x-\{d\},U_y-\{d\}$ use the sites of [51 §2](https://github.com/Drefetr/open-math-agents/blob/76dbe717dce1cd3ad9560afcfe578f6ec9a13b2c/RamseyRelative/Parallel/51-zero/README.md).
$$
 (Z_x,Z_y,X',Y',P',Q'),\qquad 05,\ 14,\ 23,\ 25,\ 34,\ 45 .
$$
One can flip each component, including each isolate, using a common choice for all tests. In the original separate tests choose independent $Z_x,Z_y$ containing $P',Q'$ respectively, each avoiding the other prescribed shore. Each must hit tops, and $Z_x\cup X',Z_y\cup Y'$ must hit nears. This applies even when $d$ originally belonged to a support, by deleting the new $c$ in $T_d$.

For clarity, one concrete simultaneous test for every flip starts with
$$
 Z_x=P'\cup\bigl(H\setminus(Q'\cup N_E(P'))\bigr),\qquad
 Z_y=Q'\cup\bigl(W\setminus(P'\cup N_E(Q'))\bigr).
$$
Here $N_E$ denotes the union of open neighbourhoods. The rows are legal. In failure one of them misses a top, or misses a near also avoiding its own opposite shore. For $Z_x$ the missed set meets $H$ only in the deleted portion, and for $Z_y$ it meets $W$ only in the deleted portion. The trace is nonempty for tops. For a near, emptiness at $W$ gives an old top on appending $d$ with sole $U_y$ contact $d$, and is impossible if $d\notin U_y$. Emptiness at $H$ for the $x$ test is impossible since the near misses the entire restricted $U_x$ and $H\cup (X-\{d\})$ hits nears. One may seek either row freely with its own requirements, independently of the other.

### Removing the containment conditions

It is enough that $Z_x,Z_y$ be independent top hits, with $Z_x$ missing $Q'$ and $Z_y$ missing $P'$, and that the following four unions hit nears.
$$
 \begin{array}{ll}
 Z_x\cup Z_y\cup X', & Z_x\cup Z_y\cup Y',\\
 Z_x\cup X'\cup P', & Z_y\cup Y'\cup Q'.
 \end{array}                                                    \tag{4}
$$
In fact every independent pair contains a top hit or is $24$ or $35$. The maximal independent sets are exactly $012,013,024,135$. This proves (4) is exact given the two top hits. The six sites on $E$ give the desired order.

Now take $P=\{p\}$ with $p\ne v$ and $d\notin U_y$. Keep $X'=X-\{d\},P'=\{p\}$. Choose
$$
 Z_x=H,\qquad Z_y=W^+\supseteq W
$$
where $W^+$ is any independent enlargement in $E$ avoiding $p$. This is possible because neither endpoint sees $p$. Require $Q'\cap H=\varnothing$. Both tests using $X'$ in (4) follow from §2. The last test follows by appending $d$ to a missed near to get a top missing $U_y$. Thus the **only** remaining test is
$$
           Y'\text{ meets every near of }E\text{ avoiding }H\cup W^+ .       \tag{5}
$$
These nears lie in $J$, avoid $L,L_d$, and meet the original $Y$. When $d=a$, appending $a$ gives a top missing $D$, hence meeting $P_z$ by the safe extension with $z,r$. No avoidance of the other endpoint row $L_e$ has been assumed.

Here is a precise obstruction from (5). A component of $T[U_y]$ meeting $H$ on both original shores prevents putting all $H$ contacts on $Y'$. Otherwise flip just the components meeting $Q\cap H$. Enlarge
$$
                   W^+=W\cup(Y\setminus N_E(W)).
$$
This avoids $p$ and is independent. Failure forces a **single near** as in (5) missing $Y'$. Its nonempty original $Y$-trace is entirely in flipped components, outside $H\cup W$, and inside $N_E(W)$. Each such contact is joined inside its component by an odd path to a member of $Q\cap H$. In terms of §3 each contact is in $L_e\cup N_J(L_d)$ since $W=\{e\}\cup L_d$. This proves the simple flip criterion of §1. More generally (5) can use all unforced component flips and any one common enlargement. A collision of shores only obstructs the prescribed choice $Z_x=H$.

## 7. Triple and degree tests on the same graphs

### Shrinking the triple

Use [60, Bridge §3](../60-synthesis/Bridge.md) for both discarded triples $b,z,i$. With a unique crossing there is a convenient additional choice of their rows. For either $i$, take
$$
                 S-\{a\},\qquad S-\{v\},\qquad R_i.
$$
The first two rows are independent and their union hits tops. Any top avoiding one of those rows contains its missing endpoint, and dropping that endpoint leaves a near off $S$, which meets $R_i$. The full union hits nears. The same proof allows replacing $R_i$ by **any** independent hit of the nears off $S$. More generally shrink the three rows in any way preserving the three pair tests and the near test. In failure their union must meet every bipartite hit, hence dominate $T$. Otherwise install $K_{3,2}$ with these three rows against the two shores of a disjoint bipartite hit. The domination statement uses the bipartite hit $N_T[u]$ at any undominated vertex $u$.

A useful size constraint comes directly from $K$. Outside the closed neighbourhood of $b,z$ one can take both, so $|S|+2\ge8$. For $b,z,i$ the closed neighbourhood has size $4+|S\cup R_i|$ since the other red endpoint is included. Thus
$$
                  |S|\ge6,\qquad |S\cup R_i|\ge9                      \tag{6}
$$
by the two- and three-step bounds. For example if $|S|=6$ and $P=\{p\}$, then $|U_y|\ge5$. Indeed $|Y|\ge3$ and $Q$ must have at least two members. If both blue rows are singletons, both are in $D$, so $P\cup Q\cup P_z$ is an independent blue cover inside the link neighbourhood of $z$, paying by §1.

### Four-point hits at both ranks

In any extremizer $T^*$ of order $M(q)$ here, a four-point top hit $F$ leaves an extremizer at $q-1$. Indeed the preceding gap is at least four. The two consecutive gaps then equal four, so $M(C)-M(C-3)\ge13$ implies $M(q-1)-M(q-2)\ge5$. Removing a closed neighbourhood shows $\delta(T^*-F)\ge4$. Thus **every cubic vertex is in every four-point hit**, and a degree-four vertex outside has no neighbour in it. This applies separately in $T$, every $T_d$, the exchanged exterior $E_0+x$ of §4 and, under its extra hypothesis, $U$. In particular at a singleton when $|X|=3$ the new $x$ is cubic in $E_0+x$. In that case (1) forces $a,v$ outside $U_x$ in $T$, and outside $U_y$ as well if that too has size four.

There is a second use of (1). For any four-point hit $F\supseteq R_i$ let $J_F=J-F$. Its order is $M(q-1)-2$ and its cap is $q-1$ as an upper bound. The three disjoint rows $A-F,V-F,L-F$ now hit **all independent $(q-1)$-sets** there. The first two follow by appending $a$ or $v$ in $T-F$. For the third, use the original near hit $S\cup R_i$. Each pair on adjacent sites therefore gives a new extremizer at $q-1$, so each row has size at least three by the minimum degree just proved. In particular $|S\setminus F|\ge5$.

Repeat the path of §3 with centre $L-F$. Even after independent enlargements of its two leaves avoiding the centre, some independent $(q-2)$-set of $J_F$ misses both enlarged leaves, or the path exceeds $M(q-1)$. Adding $a,v$ to this set gives a **new $q$-set** after erasure missing $F$, with the two dropped-endpoint nears. It survives the corresponding leaf enlargements. This explains why paying only the top exchanges in §3 would be insufficient. In the singleton setting of §3 at $F=U_x$, the enlarged path row $\{p,v\}$ pays precisely this lower-rank difficulty.

### Coupling the two constructions when $|Y|=2$

Assume $P=\{p\}$, $p\ne v$, $|Y|=2$ and $a,v\notin U_y$. Then failure forces the following configuration in the **original** $T$.

1. Write $Y=\{u,s\}$. Exactly one point $u$ belongs to $P_z$. The other point $s$ lies outside the root link and sees some $w\in Q\cap D$ in $T$. Both $u,s$ lie off $S$.
2. The vertex $s$ misses $a,v$ and sees **both** $A,V$. For each $d=a,v$ there is a top of $T$ meeting $S$ just at $d$ and $U_y$ just at $s$. For $d=a$ one such top has nonempty $P_z$-trace entirely in $N_{T-a}(N_T(a))$.
3. If $a,v\notin X$, then $V\cap X\ne\varnothing$. Thus in particular **two four-point supports and $V\cap X=\varnothing$ pay the comparison** at a singleton.

To prove this, switch the cover to $\{p,y,z\}$ with conflict $pz$, as in [50 §6](https://github.com/Drefetr/open-math-agents/blob/fc4086ced094d9667de885a9efad854226261304/RamseyRelative/Parallel/50-exchange/README.md). The point $p$ has no host edge to $y$ by the root link, and $x$ misses $z$. Replacing $z$ in this cover by $P_z$ would give an independent cover unless $P_z$ meets $Y$, since no link neighbour of $z$ sees $p$ in the link. Every point of $Y$ on the root link misses all of $Q$ by triangle-freeness of that link. Since $U_y$ cannot be an independent hit, exactly one such rim point $u$ exists and the other $s$ has a neighbour in $Q$. In particular $u$ is isolated in $T[U_y]$ and lies off $S$.

If $s$ misses $Q\cap D$, all members of $Q\cap H$ are isolates for $d=a$, so the flip criterion pays. Thus $s$ sees some $w\in Q\cap D$. Neither $s$ nor $w$ is an endpoint, so $s$ cannot lie in $S$. For each $d$ now choose the proper shores
$$
                     Y'=Q\cup\{u\},\qquad Q'=\{s\}.
$$
They satisfy $H\cap Q'=\varnothing$. With $W^+=W\cup(Y\setminus N_E(W))$, failure of (5) supplies a near containing $s$, missing $H,W^+,Y'$. Hence $s$ misses $d$ but sees $W$. Doing this for both endpoints shows $s$ misses both and therefore sees a point in each of $A,V$. Appending the respective $d$ gives the stated tops. At $d=a$ run (5) again with $W^+=W\cup(P_z\setminus N_E(W))$, legal since $P_z$ is independent and does not contain $p$. The top missing $D$ meets $P_z$, proving the extra concentration. These are private tops at $s$ in the sense of 50 §6. In particular each contains a centre of a triangle on $ys$ with both other legs omitted. Otherwise it could take $y,r$ safely, since $ys$ is marked by $ysw$, $s$ is off the link and $ys$ is the sole retained edge introduced off $r$.

Finally if $V$ misses $X$ and $a,v$ are outside $X$, §5 forces **both** $A,V$ to meet $Y$. Only $u$ is available and these two rows are disjoint. This proves part 3. When both supports have size four, (1) supplies all the endpoint exclusions. Also $|Y|\ge2$ by $\deg_K(y)=1+|Y|\ge3$ from the gap, and $|Q|\ge2$ by the blue-cover argument following (6), so $|Y|=2$ as required.

## 8. Hand-off and checks

At a singleton, first test endpoint deletion and (1). Off the endpoint, separate the exchanges avoiding $p$ from the ones containing it. If there is none avoiding $p$, keep the simultaneous hit and exchange conditions of §4. Apply the doubled-row tests in §5 and the flip tests in §6 on the **same** original orientation, and use §7 on each actual extremizer. Recompute the data after changing orientation or cover. In particular the switched cover $\{p,y,z\}$ of [50 §6](https://github.com/Drefetr/open-math-agents/blob/fc4086ced094d9667de885a9efad854226261304/RamseyRelative/Parallel/50-exchange/README.md) does not automatically have the specified crossing.

**First open implication.** Even for $|X|=3$, $p\ne v$, $v\notin Y$ and both endpoints outside $U_y$, can one rule out the two failures in §§5–6 together with the lower-rank leaf obstruction for $F=U_x$? Here $t=v$ makes the union test automatic. With two four-point supports, start with the common vertex $s$ and the two private tops just proved. Use $F_1=V\setminus X_0$ and $F_2=V\setminus Y_0$. Test whether the private centres of $ys$ allow the missing contacts in (3) to be replaced without intersecting $L$. The witnesses of (3) and (5) have different avoidance requirements and have not been shown to coincide. No claim is made about all singletons, arbitrary cost four, arbitrary distance, a stronger universal consecutive gap or the separate case with $K_4$. The [49 witness](https://github.com/Drefetr/open-math-agents/blob/25e6995b318a88fc6b657c60308c77a9902edbd0/RamseyRelative/Parallel/49-fifth/Witness.md) concerns a restricted row domain below extremal order.

**Evidence.** The comparisons and obstructions above are paper proofs. [check_sites.js](check_sites.js) independently checks the small site tables by enumerating subsets and, separately, taking complements of minimal vertex covers. It checks triangle-freeness, includes the empty set in the independent-set counts and has no external inputs. It makes no claim about enumerating signed hosts or exterior traces. Run from the repository root with

~~~sh
node RamseyRelative/Parallel/67-crossing/check_sites.js
~~~

Expected output from the JavaScript check, with the count followed by the maximal independent sets in zero-based site order, is

~~~text
six 20 012 013 024 135
seven 25 01 035 146 234 235 246
path 16 024 034 134
triple 11 012 34
~~~

For the path the isolated site is last. For the triple the first three sites form one shore. There is no new Lean result here. The four-point increment is used as recorded in [60](../60-synthesis/README.md), and the thirteen-point increment is used at paper status. No certificates, imports or numerical endpoints change.

**Provenance.** The refreshed source was [research/rr-60-synthesis at ec36dac83749dea747cebcba658966d24645b8a3](https://github.com/Drefetr/open-math-agents/commit/ec36dac83749dea747cebcba658966d24645b8a3), identical to the requested reference. Earlier results are read at the linked commits. This work uses the isolated GitHub tree for research/rr-67-crossing, confined to this directory.
