# Completing two supports after deleting $xv$

**Reduction.** In a failure on all eight orders there must be an order with an exterior edge
$$
 qh,\qquad q\in Z,\quad h\in A'\setminus A .
$$
For **every** such edge a specific pair of lists in §2 must fail to have disjoint independent transversals. These lists have different domains. They use only tops and sets that can exchange the two ends of the edge. The existence step in §3 uses both signs and ambient safety. Even without that step, the construction at an edge is a single-sign theorem.

**Positive cases.** One such edge suffices if $h$ is on no top, every near through $q$ contains a second neighbour of $h$ besides $q$, and $q\in D'$. The proof allows $q$ on tops. It also gives a version without $q\in D'$, a transfer from $D$ that allows near exchanges, and a version with $Y$ empty. Both supports can have nontrivial connected components. The construction works with $|T|=1$, $T\subseteq E$ on **all eight** orders in 15 family II and 24 Matching, including a common choice of the five new rows across signs for a given second anchor. Section 4 gives separate sufficient conditions using the old rows, including a component test on the union of the nears.

**Open.** I have not proved that some order always works. The two-list obstruction is necessary for failure on all orders and exact within the specified edge construction. Failure of this construction alone would leave other supports available. The paper arguments below concern one boundary of one fixed good signing, with no saturation, criticality or live-route assumption. The finite checks in §6 are separate. There is no new Lean result.

## 1. Exact support and colouring test

Use [Split](../../Alternating/Split.md) and [Seven §1](../../Private/Seven.md). In a finite $K_4$-free host of safe cap $C\ge4$, safe sets avoid ambient bare edges and triangles. Keep the marking after restriction to the $N$ terminal labels. The signing splits every surviving triangle. On each side keep the bare edges and one sign. The alternating root has bare neighbour $p$ and four marked neighbours forming the alternating square. Remove all six to get $P$. Work in one induced side $J$ on $P$.

Write $b=C-1$, $m=b-2$. Independent sets of a side are safe. The root gives $\alpha(J)\le b$. Use **all** independent sets of sizes $b,b-1,m$, called tops, nears and lowers. The ordered rows $A,A'$ at $a,a'$ and $D,D'$ at $d,d'$ have retained matching $ad',a'd$. The original rows are independent top transversals and each shore union hits all nears, by safe insertion of the root and one link or two shore mates. The retained pairs have disjoint rows. A near missing $A\cup D$ meets the signed exterior row $E$ at $p$, by inserting $a,d,p$ in the side. Likewise for $A',D'$. On this order put $Z=P-(A\cup A')$. The focus assumes a bipartite top transversal but no independent top transversal in each of the four original outside sets (both shores on both signs).

Keep exactly the site edges $xy,yz,zv,yt,uv,vw,wt,tu$ and use rows $A,Y,A',U,V,W,T$ in site order $x,y,z,u,v,w,t$. The new graph retains $J$ induced. Triangle-freeness is equivalent to independent rows disjoint across every site edge. The maximum with given independent site part $I$ is
$$
 |I|+\alpha\left(J\left[P-\bigcup_{i\in I} R_i\right]\right).
$$
Here is the complete mask check. The hit ranks are tops for pairs, nears for triples and lowers for fours.

| Masks | Payment |
|---|---|
| empty and all seven singletons | $\alpha(J)\le b$ |
| $xz,xu,xv,xw,xt,zu,zw,zt$ | one anchor |
| $uw,vt$ | $K=U\cup W$, $B=V\cup T$ respectively |
| $yu,yw,yv$ | each top missing $Y$ meets each of $U,W,V$ |
| $xzu,xzw,xzt$ | both anchors |
| $xuw,zuw,yuw$ | $K$ hits nears missing at least one of $A,A',Y$ |
| $xvt$ | $B$ hits nears missing $A$ |
| $xzuw$ | $K$ hits lowers in $Z$ |

There are $1+7+13+7+1=29$ masks. For example, deleting $xv$ adds precisely $xv,xvt$ to the old list. No other premise on the edited rows is inherited.

**First choose supports.** Require independent $Y\subseteq Z$ and disjoint induced bipartite sets $B,K\subseteq P$. Both must hit all tops. Apply the displayed near and lower tests. The near tests already imply
$$
 |I\cap K|\ge 2 \quad\text{for every top } I \text{ missing }Y.
$$
Indeed deleting a unique contact would violate $yuw$. Similarly a top with one $B$ hit cannot have that point as its only $A$ hit. These checks use the full near list. $Y$ can overlap either support.

**Then colour independently.** In $B$ pin $A'\cap B$ to $T$ and $Y\cap B$ to $V$. Each active top (one missing $Y$) must see $V$. In $K$ each active top must see both colours $U,W$. Any repeated point in a pair of rows covering a support is isolated there. In $B$ a repeated point can be left in $V$ alone because it avoids $A'$ and no test needs $T$ alone. In $K$ every isolate can be duplicated. An isolate in $B$ can always go in $V$ unless pinned to $T$. These normalizations preserve every required hit. Conversely the colourings give independent rows. The four edges between the two supports are exactly their disjointness, and the remaining edges require precisely the pins and $Y\subseteq Z$. The mask table proves sufficiency and necessity. Success gives order $|P|+7=N+1$ at cap $C$.

Choose a reference colouring of each nontrivial connected component and a Boolean flip. A pin is a unit clause. For a required colour take the disjunction of the literals saying that a contact in an active top has that colour. Remove repeats, constants and tautologies. In particular seeing both reference halves of one component pays that colour regardless of flip. A surviving empty clause fails. A two-literal clause $l\lor k$ gives $\neg l\Rightarrow k$ and $\neg k\Rightarrow l$. Three or more distinct unresolved components can give a longer clause even though the trace is independent. For $K$ use both disjunctions, one with the signs reversed, unless a duplicate or both halves already pay them. A top can meet a single nontrivial component several times on just one half, so the two-contact bound alone does not settle the colouring.

One useful sufficient rule is to take $J[K]$ a matching with isolates. Delete active tops touching an isolate. Each remaining top gives a set of at least two **different** matching edges by the two-contact bound and independence. If the bipartite incidence graph of these traces and matching edges is a forest, both colours can be supplied. Root each tree at a matching edge, orient it arbitrarily, and at every trace colour a child contact opposite the parent contact. Other children are free at that step. This works with long clauses. For $B$, after pin propagation, if every unpaid clause has a distinct representative free component, set each representative to pay its own clause. These two sufficient rules can be used together.

## 2. Adjacent centres and the exact exchange lists

Fix an edge $qh$ with $q\in Z$, $h\in A'-A$. Use open neighbourhoods in $J$. Write
$$
 F_0=P-(N(q)\cup N(h)),\qquad W_*=\{q\}\cup(A'-N(q)).
$$
Both centres are outside $F_0$. The two open neighbourhoods are disjoint by triangle-freeness. Start with supports
$$
 K=(N(q)-\{h\})\cup W_*,
 \qquad B=(N(h)-\{q\})\cup\{h\}\cup L,
 \qquad L\subseteq F_0-A'.
$$
In particular $K$ contains $A'-\{h\}$ and $N[q]-\{h\}$. Here and below $N[i]=N(i)\cup\{i\}$. Use their indicated colour classes
$$
 U=N(q)-\{h\},\quad W=W_*,\quad V=N(h)-\{q\},\quad T=\{h\}\cup L.
$$
Require independent $Y\subseteq Z$ and independent $L\subseteq F_0-A'$ disjoint from $Y$. All triangle tests now hold. In particular $N(h)$ misses $A'$ because $h\in A'$, and $W_*$ contains no neighbour of $q$.

**Theorem.** These rows work exactly when $Y,L$ respectively hit the following lists. Intersect demands with the respective domains before testing.

| Row | Required traces |
|---|---|
| $Y$ | Every top containing $q$ or $h$, and every top missing $W_*$ |
| $Y$ | Every lower in $F_0$ missing $A'$ |
| $L$ | Every near in $F_0$ |
| $L$ | Every lower in $F_0$ missing $A$ |

Thus only the top line can involve labels outside $F_0$ before projection. A near or lower $I\subseteq F_0$ is the common part of two tops or two nears, respectively, obtained by adjoining $q$ or $h$. This description uses a single sign.

**Proof of the support tests.** A trace missing $B$ omits $h$ and can have no neighbour of $h$ except $q$. For a top, or a near missing $A$, omission of $q$ as well would let us add $h$ and exceed $b$ or obtain a top missing $A$. Thus it contains $q$, and deleting $q$ leaves exactly a trace of the corresponding $L$ list missing $L$. Conversely any such miss extends by $q$ to a failure of $vt$ or $xvt$.

A trace missing $K$ omits $q$, and its only possible neighbour of $q$ is $h$. If it omits $h$ too, it avoids $A'$ and can gain $q$. This rules out a top, any near and any lower in $Z$ by the cap, individual anchor and joint anchor bounds, respectively. If it contains $h$, replace $h$ by $q$. The result misses $A'$, so the original was no top. In the near case the result must hit $A$ and so did the original. The original already hits $A'$ via $h$. Such a near is precisely $h$ with a lower in $F_0$ missing $A'$. Since $h\notin Y$, the remaining test $yuw$ is the second line. A lower in $Z$ cannot contain $h$.

**Proof of the colour tests.** A top containing $q$ misses $U$, one containing $h$ misses $V$, and any top avoiding both meets $U,V$ by maximality. This leaves exactly the first line, including the test at $W$. This proves both directions.

**First joint obstruction at an edge.** Let $R$ be the union of the two domains. Equivalently, find an induced bipartite subset of $R$ meeting both lists, pin exclusive labels to their only allowed row, and impose one colour clause per demand. Duplicating isolates is forbidden here since $yt$ is an edge. Another exact finite test takes every inclusion-minimal independent hit of the $Y$ list and tests for an independent hit of the $L$ list off that choice. Shrinking $Y$ to minimality frees labels without changing the four lists. To certify failure, branch on a missed demand, trying **every** remaining contact and deleting its closed neighbourhood from that row's domain and itself from the other. Empty projected demands are leaves. This is a test for the displayed construction only.

**Consequences.**

1. If $h$ lies on no top then there is no near in $F_0$, by adjoining $h$. If also every near through $q$ contains another neighbour of $h$ besides $q$, there is no lower in $F_0$ either. In this case $L=\varnothing$ works. Take $Y=\{q\}$ if every top omitting $q$ hits $A'-N(q)$. More generally if $q\in D'$, use $Y=D'\cap Z$. Every top missing $Y$ hits $D'$ within $A'$ by $D'\cap A=\varnothing$ and off $N(q)$ by independence. The same proof works with any independent top transversal through $q$ off $A$ in place of $D'$.
2. **Allow exchanges.** Suppose $q\in D'$, no top through $h$ misses $D'\cap Z$, and every lower of $F_0$ hits $A'\cup D'$. Take $Y=D'\cap Z$. All $Y$ requirements pass. For $L$ try $(D\cap F_0)-Y$. Every near in $F_0$ hits $D$ by adjoining $h\notin D$. If there are no nears missing $A\cup D$, the same holds for every lower in $F_0$ missing $A$, again by adjoining $h$. Thus **disjoint $D,D'$ suffice under these three edge hypotheses and the single mixed-near exclusion**. The other mixed family is unrestricted. In fact with $D,D'$ disjoint, every remaining $L$ failure for this choice gives a lower $I\subseteq F_0$ missing $A,D$. Since $q\in D'$ and $D\cap D'=\varnothing$, also $q\notin D$. Both $I+q$ and $I+h$ are then mixed, so both hit $E$ and $I$ itself hits $E$ if $|E|\le1$. This proves the same result for singleton $E=\{e\}$ if $e\notin F_0$, or if $e\in F_0-(A'\cup Y)$ and has no neighbour in $D\cap F_0$ (add $e$ to $L$). It also works if $e$ is already in $D$. No singleton hypothesis is needed when the two lists pass directly.
3. **Use $Y=\varnothing$.** If neither centre lies on a top and $F_0$ contains no lower, replace $W_*$ by $\{q\}\cup W_0$ for any independent top transversal $W_0\subseteq F_0$, and use $L=\varnothing$. Now $U,V$ meet every top by maximality and $W$ does too. A missed near at either support can gain its centre to a forbidden top through that centre, unless it contains the other centre. In the latter case deleting the other centre gives a lower in $F_0$. The lower test still follows by adding $q$ off both anchors. This variant has no contact requirement at $D'$.

### Ambient checks on exchanges

If $qh$ is marked, a near $I$ in $F_0$ must contain a common **opposite** neighbour of $q,h$ in $P$. Otherwise $I+q+h$ is safe. Each one-centre insertion is independent in the old exterior, the joining edge is marked, and any common neighbour in $I$ has both edges opposite. Adding the original root would now exceed $C$. The same argument for a lower in $F_0$ missing $A$ allows insertion of the root and $a$ as well, unless $a$ itself sees both centres in the host or there is such a common opposite neighbour in the lower. Indeed each single-centre near misses $A$, so with just one centre the root and $a$ are safe additions. These exclusions do not presume a trace is independent on both signs.

## 3. Why a simultaneous failure must supply an edge for §2

Assume the focus hypotheses. Call $qh$ eligible on an order if $q\in Z$ and $h\in A'-A$ and they are adjacent in that exterior. We prove that **if no edge is eligible on any order, a full repair exists**. The order in this proof may change. The conclusion is a disjunction between success and the existence of a candidate, without any supposition about the exchange lists at a candidate.

### 3.1. The two intersections on a sign with no eligible edge

First fix a sign with no eligible edge on any of its four orders. Write
$$
 X=A\cap D,\qquad X'=A'\cap D',\qquad S=X\cup X'.
$$
Both intersections are nonempty. For example $D-A$ is independent outside the first shore since $D\cap A'=\varnothing$, and must miss a top, which then hits $X$. A vertex in $X$ belongs to neither primed row. Its neighbours cannot be in $A$ or $D$ by independence and cannot be outside either shore by the absence of eligible edges. Thus they are all in $X'$. The reverse holds as well. Hence $S$ is separated from its complement in $J$.

Write $d_0=\alpha(J[S])$. Tops exist and are products of maxima on the two parts. **Each of $X,X'$ hits every maximum on $S$.** To see this take the top missing $D-A$ above and replace its $S$ part by any local maximum. Since $D-A$ is off $S$, the new top must still meet $D$ within $X$. Use $D'-A'$ for the second assertion. In particular $|X|,|X'|\le d_0-1$.

Suppose $d_0\ge3$. Choose the order so that either $|X'|\le d_0-2$, or $X'$ contains a point $t_0$ whose removal leaves a transversal of local maxima. Indeed if neither size is small, both have size $d_0-1$. If every point of $X'$ is essential, for each such point there is a local maximum consisting of that point and all of $X$. There would be no edges between the two parts, giving $2d_0-2>d_0$ independent points.

Use $T=\varnothing$ in the small case and $T=\{t_0\}$ otherwise. Take any $q\in Z$ (outside hits exist and tops exist). Use
$$
 V=X,\quad Y=\{q\},\quad U=N(q),\quad W=\{q\}\cup(X'-T).
$$
Separation and the matching give all triangle conditions. $V,W$ meet all tops and $Y\cup U=N[q]$. A near missing $A$ loses at most one unit on $S$ and avoids $X$, so it is impossible in the small case and must contain all of $X'$ otherwise. Thus $B$ passes. $K$ contains $N[q]$, so a missed near avoiding one anchor or a missed lower in $Z$ could gain $q$ in violation of that anchor or the shore test. Any near missing $K$ could gain $q$ to a top missing $X'-T$ as well. This pays every mask.

### 3.2. The isolated case

It remains that $d_0=2$ and $X=\{i\}$, $X'=\{j\}$ are isolated vertices of $J$. Set $R=P-\{i,j\}$. Then $\alpha(J[R])=m$, every top uses both isolates, a near missing one uses the other and a maximum in $R$, and every lower in $Z$ is a maximum in $R$.

It suffices to have two disjoint bipartite sets in $R$ meeting all its maxima, with respective independent parts $B_1,B_2$ and $K_1,K_2$, where $B_1$ avoids $A'$. Use
$$
 V=\{i\}\cup B_1,\quad T=B_2,\quad U=\{j\}\cup K_1,\quad
 W=\{j\}\cup K_2,\quad Y=\varnothing .
$$
The isolates give every top test. A near missing $A$ avoids $i$, and a near missed by $K$ would avoid $j$. The observations above pay these tests and the lower test.

* If $q\in Z$ and some other point $f\in R$ is at distance at least three from $q$ (including infinity), use the disjoint closed neighbourhoods in $R$, with $B_1=\{q\}$, $K_1=\{f\}$. Each meets all maxima by maximality.
* If $q\in Z$ has a neighbour $f\in R$ and there is **no** independent $(m-1)$-set in $R-(N(q)\cup N(f))$, use the two parts $\{q\},N(q)-\{f\}$ and $\{f\},N(f)-\{q\}$. They are disjoint by triangle-freeness. A maximum missing the first support must contain $f$ by maximality, and deleting $f$ gives the forbidden set. The same proof applies to the other support.

In particular if all orders on this sign fail then
$$
 A-A'=D-D'=\{i\},\qquad A'-A=D'-D=\{j\}.
$$
Indeed the exclusive points of a shore have no edge to its outside by absence of eligible edges, and none to its common part by row independence. Any additional exclusive point in $R$ would therefore be disconnected from a point outside that shore. Apply the first construction with that shore as anchors.

### 3.3. Coupling the signs

Suppose no order on either sign has an eligible edge and all orders fail. Apply §§3.1–3.2 on **both** signs. Fix one as the current sign. Take $q$ to be an isolated intersection point of the opposite sign. It sees one link of each shore there, via marked edges since these three labels form a triangle. Hence it misses each of those two link rows on the current sign. It cannot be either current isolate $i,j$, as the two matchings are complementary and any two cross pairs from different matchings share a link. The exclusive-row equalities now put $q$ outside both current shores.

There is a current exterior neighbour $f$ of $q$. For example, on the opposite sign take the top missing $D-A$ in §3.1, naming its missing pair so $q$ is its singleton intersection. It hits $D$ only at $q$. Adding the original root and $d$ would exceed the safe cap. There is no bare violation at $d$, so there must be a triangle at $d$ with two trace labels. Its exterior edge has the current sign. At least one spoke has the opposite sign by splitting, and that contact must be $q$. This gives the desired $f$ on the same exterior labels. In particular $qf$ is marked and $f\in R$.

If the second construction of §3.2 does not apply, an independent $(m-1)$-set there, together with $i,j$, is a current near in $P-(N(q)\cup N(f))$. The ambient check of §2 requires an opposite exterior neighbour of $q$, impossible by its isolation on that sign. This contradiction proves the reduction. The only transferred data were labelled incidences and isolation. No independent set was moved between signs.

## 4. Further transfers using original rows

### Start with $D$ and trim

With $V=D$ use for $T$ any inclusion-minimal subrow of $E$ or of $A'$ hitting the nears missing $A\cup D$. Existence follows from the original mixed and shore tests. Delete any overlap with $D$. This settles $B$ and all its hits, with $K$ forbidden to use $D\cup T$ and $Y$ forbidden to use $T$. More generally after $Y$ is chosen, a proposed release $D_0\subseteq D$ to the other support, leaving $V=D-D_0$ with $T$ unchanged, is legal on the $B$ side precisely if

* every top missing $D-D_0$ hits **both** $Y$ and $T$, and
* every near missing $A\cup(D-D_0)$ hits $T$.

These are simultaneous conditions on the whole released set. In particular using $Y$ for a lost top still leaves the $vt$ test. Only labels outside $T$ are freed for $K$.

Here is one positive rule that allows the chosen $T$ to take points of either row used in the centre argument. Choose $q\in(D'\cap Z)-N[D\cup T]$ and take
$$
 U=N(q),\quad W=\{q\}\cup(A'-N(q)-T),\qquad Y=(D'\cap Z)-T.
$$
It suffices that every top meet $D'-T$, and every top through $q$ meet $A'-T$. Indeed $(W\cup Y)-\{q\}$ hits every top. Off $q$ use the surviving $D'$ hits, which are outside $A$ and nonadjacent to $q$. Through $q$ use the surviving $A'$ hits. The closed neighbourhood in $K$ pays tops, anchor-nears and lowers by extension. A near missing $K\cup Y$ gains $q$ to a top missing $(W\cup Y)-\{q\}$. Also $Y\cup U$ contains $N[q]$. This covers a singleton $T$ even on the centre rows if the indicated multiplicities before trimming were at least two.

For comparison [16 Pivot §§1–3](https://github.com/Drefetr/open-math-agents/blob/e1f3fba8e3c91aa84a618134f9ce1eb226429aa3/RamseyRelative/Parallel/16-edge/Pivot.md) guarantees at least four orders for the tests **avoiding** $v$. Its centre places all of $N[q]$ in $K$. Section 2 moves $h$ out of that closed neighbourhood, and blocks all of $N(h)-\{q\}$ from $K$. That move is why the exchanges must be checked.

### An actual release when the rows support different components

On this sign induce the graph on the union $P_1$ of all nears. It contains every top. Say a row supports a component there when it hits all independent maxima of that component. Each top transversal supports some component, since tops are products of the local maxima. Work with the full $J$ for all neighbourhoods.

Suppose $D$ supports a component $R$ and $A$ supports a **different** component $S$, with $D_R-A$ nonempty, where subscripts denote restrictions. Choose
$$
 q\in D_R-A,\qquad s\in D_R\cap A .
$$
The second choice exists since otherwise $D_R$ would be an independent outside top transversal by $A'\cap D=\varnothing$. Use
$$
 V=D_R-\{q\},\quad T=N(s)-N(q),\quad Y=\{q\},
 \quad U=N(q),\quad W=\{q\}\cup A_S .
$$
The points $q,s$ are independent. Neither sees $A_S$ in $J$, and $q\in Z$. This proves row independence and all required disjointness, including $T\cap W=\varnothing$.

Every top and every near missing $A$ has a local maximum on $R$, since the latter must lose its one unit on $S$. If missed by $V$, this maximum contains $q$ and omits $s$. Hence it meets $N(s)$ by maximality and avoids $N(q)$. This pays $T$, and $Y$ pays the lost tops. $A_S$ hits all tops and $K$ contains $N[q]$. As in §3.1, this pays all remaining tests, including lowers that need not be contained in $P_1$.

Thus if the two rows of **any** missing pair support different collections of components on one sign, one order works. Interchange the shores if necessary to make $R$ supported by $D$ but not $A$, which guarantees $D_R-A\ne\varnothing$. Even with coincident collections of size at least two, different restrictions to any supported component suffice by choosing the direction of the difference. This result is unconditional in $E$ under the stated blockage.

### Paying the lower test with an opposite common neighbourhood

Suppose $D\cap D'=\varnothing$ and there are no nears missing $A\cup D$. Set $Y=T=\varnothing$, $V=D$ and start $K$ with the two independent rows $A',D'$. Let $X_*$ consist of the common opposite-sign exterior contacts of the **retained** pair $a,d'$. They form an independent set even in the host by $K_4$-freeness.

Every lower missing $A,A',D'$ meets $X_*\cup E$. Otherwise add $a,a',d',p$ safely to it. No single insertion creates a bare violation or triangle, by signed row avoidance. The missing link edge $a'd'$ cannot form a triangle through the lower by splitting, the retained one $ad'$ would need a point in $X_*$, and $p$ sees no link. The resulting size $m+4$ exceeds $C$.

Consequently the following check suffices even if the other mixed-near family is nonempty. Take
$$
 M=(E\cup X_*)-(A'\cup D').
$$
Require $M\cap D=\varnothing$. Colour $M$ into two independent parts for addition to $A',D'$ respectively. A neighbour of $A'$ is pinned to the second part and a neighbour of $D'$ to the first. This is a bipartite component parity test since $E,X_*$ are independent. If it passes, both enlarged rows hit tops. Their union hits every near by $A',D',E$ and every lower in $Z$ by the preceding insertion. This gives the requested graph. In this sufficient test one may omit any members of $M$ so long as the retained points meet the actual near and lower demands missed by $A'\cup D'$. For example with $E$ empty the only remaining additions are from the one independent common neighbourhood.

## 5. The two paper families

In each family put the row of link $i$ at $z$. Take $h$ to be an actual private bare contact of $i$ also joined to $p$ by a bare edge. Choose a link $j$ on the opposite shore. For the first construction choose the one giving row $D'$ on this sign. The following choices give $q\in D'\cap Z$ adjacent to $h$, with $q$ on no top and every near through $q$ containing several neighbours of $h$. There is one case where $h$ is on a top.

* **[15 family II §§2–5](https://github.com/Drefetr/open-math-agents/blob/6ffb64189c5b13884111468b3f4497d4f8a77c31/RamseyRelative/Parallel/15-three/README.md).** Use one of the two $p$-contacts in $R_i^0$ for $h$. The source $h$ lies outside the near phase at $j$. Its assigned destination for that phase is ordinary $R_j^0$, including when $j=0$. Choose $q$ among the at least 20 added neighbours there. These are ordinary points, excluding the special slots and $p$-contacts. All shore tops omit both centres. The bulk top omits $q$ and contains $h$ exactly when $i=0$, since the two special contacts are in the bulk set denoted $K$ by 15. We treat this exception below. A near through $q$ belongs to the corresponding near phase, possibly the alternative at zero. The no-outsider bound and equality in the phase force every ordinary $R_j^0$ unit in either case. In particular this near contains the other added neighbours from the same expansion. The letter $q$ here is unrelated to the special vertex in 15's forcing construction.
* **[24 Matching](../24-synthesis/Matching.md) and [16 Separation §§3–5](https://github.com/Drefetr/open-math-agents/blob/e1f3fba8e3c91aa84a618134f9ce1eb226429aa3/RamseyRelative/Parallel/16-edge/Separation.md).** Use the distinguished point in $S_i$ for $h$. It lies outside the set called $R_j$ in test 3. Choose $q$ among its at least ten added neighbours in the unguarded, nondistinguished part of $S_j$. The reserve restrictions in Matching do not change that test. Tops have the shore form and omit both points. A near through $q$ must be in the link case at $j$, with no outsiders. The unspent losses at the ordinary $S_j$ units force all these units at equality, in particular all ten neighbours.

In all cases there is no lower in $F_0$, since adding $q$ to one would contradict the near property. Use $T=\{h\}$. All the orders with $h$ on no top pass §2(1). In the exceptional case $i=0$ of 15, $Y=D'\cap Z$ still hits the only top through $h$ via the bulk representatives from the pool $T_j$ of the opposite link. Thus the first line of §2 still passes and there are no exchange demands. This proves the all-eight result.

**A choice independent of the sign on these families.** Fix any opposite $j$ for both signs. The expansion edges and all centre-to-link contacts just used are bare. Every exterior edge at either centre is bare too, including the possible private assignments at an ordinary point in 15 and the edges from a special contact to the eight bulk points. Retain $U,V,T$ from §2 and set $W=\{q\}\cup W_0$. In 15 choose one ordinary $T$-pool point per shore and one ordinary $O$ point for $W_0$. In Matching choose one $F$-pool point per shore. Make the choices jointly independent and outside both closed neighbourhoods in the ambient exterior. The pools have linear size in the constructions' $n$. The chosen centres have bounded prescribed degree in the exterior (including the bulk edges at the special contacts) and the added maximum degree is $O(n^{3/20})$. Use ordinary points away from private assignments, representatives and exceptional labels. Between the listed pools there are no prescribed edges at these ordinary choices. Thus finitely many greedy choices suffice, including for the $O$ point where edges to tree labels are irrelevant. This $W_0$ hits every top, using the ordinary $O$ point on the bulk top. Use $Y=\varnothing$ unless $i=0$ in 15, where a single ordinary point of $O$ with no link contact pays the bulk top. It may be the one in $W_0$. The proof of §2(3) applies with the following check in the exception. $U$ meets every top because $q$ lies on none. If the only neighbour of $q$ on a top were $h$, exchanging $h$ for $q$ would give a top through $q$. A top with no neighbour of $q$ would contradict maximality. A top missed by $V$ either contains $h$ (then $Y,T$ pay) or could gain $h$, since $q$ is absent. For a near missing $A$ and $B$, omission of $q$ would give a top missing $A$ by adjoining $h$. The exchange case is already excluded. Hence all five rows can be chosen the same on both signs for fixed $i$. In both families the open neighbourhoods used for $U,V$ are nonempty after trimming, since $q$ and $h$ must each meet a top avoiding both centres by maximality. Both induced supports therefore have edges.

These verifications use the cited paper constructions, including their large-parameter existence estimates. The controls below do not instantiate those asymptotic hosts.

## 6. Finite controls and scope

[checks.py](checks.py) uses standard-library Python. It generates the masks from the site graph. The independent oracle `direct` checks row independence, every required disjointness and each original mask against the full trace lists. The support procedure chooses components and flips without consulting that oracle. Run from the repository root, with assertions enabled (tested on Python 3.12.16).

```bash
set -eu
here=RamseyRelative/Parallel/25-supports
tmp=$(mktemp -d)
python3 -B "$here/checks.py" > "$tmp/checks"
diff -u "$here/Checks.txt" "$tmp/checks"

pin=50414e359ec3c5f801335f228e443a14757b42da
git cat-file -e "$pin^{commit}" 2>/dev/null || git fetch origin "$pin"
mkdir -p "$tmp/21/inputs"
for f in host.py inputs/edge.json inputs/overlap.json inputs/pair.json inputs/cycle5.json
do
  git show "$pin:RamseyRelative/Parallel/21-search/$f" > "$tmp/21/$f"
done
python3 -B "$here/checks.py" "$tmp/21" > "$tmp/replay"
diff -u "$here/Fixtures.txt" "$tmp/replay"
```

**Abstract controls.** [Checks.txt](Checks.txt) enumerates labelled triangle-free exteriors with $b=\alpha(J)\ge3$ and all independent ordered anchors with the two original hit properties. At orders 3 and 4 it compares the entire set of feasible triples $(Y,B,K)$ with raw row enumeration allowing overlap. At orders 4 and 5 it compares the four lines of §2 with the direct oracle for every eligible edge and legal $Y,L$.

| Control | Orders | Tested | Successful |
|---|---|---:|---:|
| Support triples, counting instances separately | 3 and 4 | 245,214 | 10,731 |
| Edge choices with rows | 4 and 5 | 71,460 | 14,016 |

In 360 of the order-five cases the extra $L$ matters with the other rows fixed. For example take the only exterior edge $01$ on labels $0,\ldots,4$, $b=4$, $A=\{2,3\}$, $A'=\{0,2\}$, $(q,h)=(1,0)$. Use $Y=\{1,4\}, U=V=\varnothing, W=\{1,2\}, T=\{0,3\}$. Removing 3 from $T$ loses $vt$ on the top $\{1,2,3,4\}$. For a transfer needed only at a near, take edges $01,02$ on the same labels and $b=4$. Set $A=\{1\}, A'=\{0,3\}, (q,h)=(2,0)$ and $Y=\{2\}, U=\varnothing, V=\{1\}, W=\{2,3\}, T=\{0,4\}$. Removing 4 loses $xvt$ on $\{2,3,4\}$ while the unique top still hits $V$. Both examples are abstract. The exhaustive count uses the oracle for both alternatives.

**Genuine fixtures.** [Fixtures.txt](Fixtures.txt) replays fixed witnesses on the four static inputs of [21](https://github.com/Drefetr/open-math-agents/tree/50414e359ec3c5f801335f228e443a14757b42da/RamseyRelative/Parallel/21-search), checking the five input digests before importing its ambient validator and independent-set enumerator. Use §2 with $Y=\{q\}$ and $T=\{h\}$ on all of them. The column is the original link used at $x$, with its mate at $z$. Each entry is $(q,h)$.

| Sign | 2 | 3 | 4 | 5 |
|---|---|---|---|---|
| 0 | (18,44) | (15,41) | (12,19) | (8,14) |
| 1 | (11,35) | (6,38) | (11,7) | (6,10) |

The checker verifies eligibility, the residual test, the original masks, a colouring recomputed from the supports, and edges in both supports. In each case $h$ lies on no top and $F_0$ has no lower. Some choices of $q$ do lie on tops. All 24 orders of `edge`, `overlap` and `pair` pass. For both shores on both signs, tops with singleton outside projections force the ends of the edge $60,61$ in the first two hosts and $157,158$ in the third. The indicated edge meets all tops. These are direct certificates of both focus hypotheses. The other eight successes are a control only. In `cycle5` singleton projections force each of $60,61,62,63,64$, joined in that cyclic order, so the outside bipartite hypothesis fails. The checker verifies the projections and the edges from the inputs independently of any search decisions.

The same successful rows on `pair` persist in the [connected enlargements of 21](https://github.com/Drefetr/open-math-agents/blob/50414e359ec3c5f801335f228e443a14757b42da/RamseyRelative/Parallel/21-search/pairs.py). Each added pair contributes at most one to any independent set, exactly the increase in cap. No old edge changes, the attachment at 159 creates no triangle, and no added label belongs to an old anchor row. This last implication is by restriction to the finite seed.

## 7. Provenance and remaining implication

The refreshed source [research/rr-24-synthesis](https://github.com/Drefetr/open-math-agents/tree/11e151991283a453d6fa95bc38288f297f328b7a/RamseyRelative/Parallel/24-synthesis) was at `11e151991283a453d6fa95bc38288f297f328b7a`, identical to the supplied reference. The assigned branch `research/rr-25-supports` was absent and created at that SHA. Git transport failed certificate validation. The isolated sparse copy used the GitHub connector, with earlier reports read separately at the commits pinned in [Sources.json](../24-synthesis/Sources.json). In particular the support decomposition combines [16's mask test](https://github.com/Drefetr/open-math-agents/blob/e1f3fba8e3c91aa84a618134f9ce1eb226429aa3/RamseyRelative/Parallel/16-edge/README.md) with the component-colouring approach of [17 §§1–2](https://github.com/Drefetr/open-math-agents/blob/e018e9ce30eaae382636da1aa6ee270a8fc7ea22/RamseyRelative/Parallel/17-topology/README.md). All additions are confined to this directory.

The first unresolved implication is whether, among the eligible edges now forced in a putative failure, one admits the two disjoint independent hits of §2 or a different choice of supports succeeds. Concretely, if every eligible edge fails, each must have an uncovered $Y$ demand for every independent outside choice, or for every passing choice the remaining $L$ domain must lack an independent hit of its exchange list. This obstruction must coexist with the component and old-row restrictions in §4. The quantifier is over all eight orders of **one** signing. Neither a failure on one order nor failure of this particular construction rules out that signing. No statement about all signings of a host, all live routes, numerical endpoints or the general Ramsey comparison follows here.
