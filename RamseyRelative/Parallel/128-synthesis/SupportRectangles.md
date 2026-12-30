# Two support losses, anchored roots and alternative openings

**Result.** A single matching compares the four endpoint states. Its free points can include separate representatives of both endpoints and all but one witness tip. Reachability from those roots computes the largest improving exchange in each projection. A support loss gives a new sharp triangle on which all three pair openings can be compared. At maximum overlap across the three, any improvement must lose two different supports. A family realizes both single-deletion improvements even with that restriction. An adaptive return test prices the balanced parts of the matching.

We use [joint precolouring ?6](JointPrecolouring.md#6-keep-the-new-top-eligible-for-the-same-opening), with original forbidden sets except when testing survival in a specified deletion. The ambient precolouring contradiction is not a descent criterion.

## 1. A common matching with specified roots

Fix a mark $xy$ of a minimum-marked first failure at the global zero-label endpoint. Fix $S$ of size $C+1$ safe after erasing that edge. Let $T$ be a top in $G-\{x,y\}$ avoiding every common neighbour and maximizing overlap with $S$ under those conditions. Such a top exists by the [pair test](DepthRefinement.md#5-what-a-zero-label-maximum-would-force). Write
$$
 H=S\cap T,\quad U=T-H,\quad I=S\cap N(x)\cap N(y),\quad k=|I|\ge1,
 \qquad V'=S-(H\cup I\cup\{x,y\}).
$$
Thus $|U|=|V'|+k+1$. Put $X=U\cap N(x)$, $Y=U\cap N(y)$ and $V_z=V'\cap N(z)$ for $z=x,y$.

Project each ambient forbidden set inside $T\cup V'$ to any one pair in $U\times V'$ contained in it, giving $J$. The two shores are safe separately with $H$. When deleting $z$ the only new constraints on this ground set are the edges $L_z$ with unique tip $z$, all in $(U\cap N(z))\times V_z$. Indeed $T$ survives both deletions and edges of $H\cup V'$ have witnesses outside $S$. A surviving edge cannot have both adjacent vertices $x,y$ as tips by $K_4$ exclusion. Thus deleting both adds exactly $L_x\cup L_y$. The two rectangles are disjoint on **both** shores. These statements concern the fixed ground set even in the single deletions, where the other endpoint stays available as a support.

**Root theorem.** Extend any $J$ to a projection between $U$ and $V'\cup I\cup\{x,y\}$. For every remaining mixed conflict choose its pair through an endpoint if present, otherwise through a tip in $I$. This leaves the original projection unchanged. Ignore conflicts wholly in $S$ in this construction.

Each of $V'\cup I+x$, $V'\cup I+y$ and $V'\cup\{x,y\}$ can be matched into $U$. With $H$ these sets are safe, the last because all tips of $xy$ in $S$ have been removed. A deficient subset could replace its neighbours in $T$, since each mixed conflict has a representative pair and the new selection stays in the relevant ground set. That would exceed $C$.

Starting with the third matching, augment until $U$ is saturated, retaining all already matched columns. This is possible by the first matching. Exactly one tip $i$ is omitted. Restrict to $V'$ to get a matching $M$ with $k+1$ free points, one in $X$, one in $Y$ and one adjacent to each tip in $I-i$, all distinct. Moreover **any one** of $x,y,i$ can be omitted for the full matching, allowing rematching. The chosen omitted tip may depend on the projection. The representatives need not be independently returnable vertices.

## 2. Compare all four states without rematching

For $D\subseteq\{x,y\}$ let $J_D=J\cup\bigcup_{z\in D}L_z$. On $U$ draw arcs $u\to M(v)$ for $uv\in J_D$, $v\in V'$. Start from the same free points in every state. Let $B_D$ be the columns whose partners are unreachable.

A set $B$ of columns satisfies $|N_{J_D}(B)|=|B|$ exactly when no arc enters $M(B)$ from outside it. In this case its neighbourhood equals $M(B)$. Thus $B_D$ is the largest tight set, and every tight set gives the actual top
$$
                       (T-M(B))\cup B                              \tag{1}
$$
in $G-D$. All its projected pairs are avoided. Conversely, if a top of this form with arbitrary $|B|$ omissions from $U$ exists, choose an omitted end for each ambient conflict and a mixed pair through that end. Its additions are tight in that projection since the rectangle pairs are also avoided. The matching then necessarily pairs those additions to exactly the omitted points. Consequently maximizing $|B_D|$ over projections computes the exact improvement **within this exchange ground set with $H$ fixed**. The optimizing projections need not coincide.

Overlap maximality gives $B_{xy}=\varnothing$. The ambient graph already satisfies ordinary Hall. The possible shortfall is exactly one against *strict* Hall on each nonempty tight set. For such a set $B$ define
$$
 E_z(B)=N_{L_z}(B)-M(B).
$$
At least one of these two sets is nonempty. The exact surplus after deleting $D$ is $\sum_{z\in D}|E_z(B)|$, by disjointness. In particular every nonempty $B_x$ has an incoming $y$ arc and no incoming $x$ arc, and conversely. If $B_x\cap B_y$ is nonempty it is ambient tight. Each incoming $x$ arc there must start in $M(B_x-B_y)$, and each incoming $y$ arc in $M(B_y-B_x)$. At least one exists. This explains how an exchange can be reachable only after both switches. For columns outside $V_x\cup V_y$ all four neighbourhoods agree and every nonempty subset has strict expansion.

## 3. Rotate a loss through three openings

Each actual loss pair $uv\in L_z$ is a mark with **unique** tip $z$. In a minimum-marked first failure erasing $uv$ gives a new witness $S^*$ of size $C+1$ whose sole original conflict is the triangle $abc=uvz$. Otherwise there is strict descent or the unique-tip assertion fails. The new witness is taken in the original graph. It need not equal $S$.

More generally take any such sharp witness $S^*$ and put $P=S^*-\{a,b,c\}$. For each of the three choices of two triangle vertices to open, prescribe the third vertex as a singleton row. If any choice has no intrinsic top missing that row, it gives a one-label tie contradicting the zero-label endpoint. Otherwise maximize $|T^*\cap P|$ **jointly** over all three families. Each eligible top avoids the entire triangle. No assumption that $S^*$ survives erasing any particular one of its edges is needed.

For any ambient top $K$ avoiding the triangle let $\Lambda(K)$ consist of those triangle vertices that are unique tips of some edge in $K$. Then
$$
 K\text{ survives opening }D\subseteq\{a,b,c\}
 \quad\Longleftrightarrow\quad D\cap\Lambda(K)=\varnothing.
$$
Indeed a surviving edge has at most one tip in the triangle by $K_4$ exclusion. Thus the three-way optimum is exactly the maximum overlap among tops with $|\Lambda|\le1$. **Every strictly better ambient top needs at least two distinct loss labels.** In particular if it survives deleting $a$ alone it must lose both $b$ and $c$. The baseline itself may already lose one label. This test applies to every improving top, even outside the original exchange ground set.

There is a useful local version. Suppose $T^*$ wins for the opening $a,b$. Compare it with $P$ as in section 1, keeping their intersection fixed. The two deleted labels still have disjoint candidate columns since no point of $P$ sees two triangle vertices. Here the $U$-side anchor sets may overlap, since the row required only avoidance of $c$. Additionally the label $c$ may already occur inside $T^*$. If $T^*$ loses no label, every improving tight set must use columns from at least two of the three neighbourhoods, because $P$ survives all three pair deletions and every new loss must then be mixed. If it already loses $c$, counting $c$ as a newly required column would be invalid.

## 4. An affordable deletion from a balanced exchange

Take a nonempty ambient tight set $B$ of section 2, let $b=|B|$ and $W=M(B)\cup B$. Delete $W$ and allow a further exterior deletion $Z$. For each column $v\in B$ use one Boolean variable choosing $v$ or $M(v)$. Require closure under predecessors in the ambient arc graph for the switched columns, so every choice is the restriction of a top (1). All-zero and all-one are always permitted.

Given an intrinsically safe exterior selection $R$ in $G-(W\cup Z)$, impose also every original forbidden set inside $R\cup W$ meeting both parts. Forbid selecting its points of $W$ together. These are units or binary clauses since a forbidden set has size at most three. A clause using both alternatives of one variable is redundant. Internal conflicts are already excluded by closure. This is an exact 2-SAT test for compatibility with the indicated menu of $b$-point returns. In particular a failure requires actual exterior contacts blocking both constant choices.

If all such $R$ with $|R|\ge C-b+1$ pass, none can exist. Each could take back $b$ points in the original graph. Thus
$$
                  2b+|Z|\le\Delta_b(C)
$$
pays for descent by smaller-cap comparison. Here $b<C$ by the root count. In a first failure, **every** such $Z$ must leave an intrinsic selection of at least that size with contradictory implications. The test can use mixed returns even when neither constant choice works.

Equivalently in $G-W$ list all large safe selections failing the test and all their supports, each consisting of the selection and one actual exterior tip for each selected edge. A common deletion succeeds exactly when it hits every such support. Safety after deletion implies prior safety, and a surviving support is exactly what is needed for the reverse implication. The clauses use original conflicts and are unchanged. Thus the transversal number of these supports must exceed $\Delta_b(C)-2b$. This price is for the whole balanced region, independently of which rectangle obstructs which single exchange.

## 5. Both single deletions can improve at arbitrary width

Start with the [icosahedral module](forced_shores.py), $x=0,y=1,c=8$, $S=\{0,1,4,6,8,9,11\}$ and $T=\{2,4,6,7,9,11\}$. Its rank is six. The sole conflict in $S$ is $018$, and $S$ survives erasing $01$. The top $T$ avoids both tips of $01$ and survives opening the endpoints.

For $m\ge3$ append two disjoint complete bipartite graphs with shores $P_j,Q_j$ of size $m$, $j=1,2$. On the first three different points of each $P_j$ put the following outside neighbourhoods, with no other new edges to the old graph.

| Shore | First | Second | Third |
|---|---|---|---|
| $P_1$ | $0,7$ | $8,2$ | $5$ |
| $P_2$ | $1,2$ | $8,7$ | $5$ |

All internal bipartite edges are bare. The first two contacts in each row form triangles with their indicated old edges. No four-clique is created. Extend $S$ by both $P$ shores and $T$ by both $Q$ shores. The same witness and opening checks hold, with $k=1$. The rank is $6+2m$ since the old graph has no bare edges to be liberated and each module contributes at most $m$. Equality requires an old top and one whole shore from each module.

Among old tops avoiding $0,1,8$, only $T$ misses 5, and the others have smaller overlap with $S$ (the finite base check below lists them). Thus selecting even one $P$ shore forces the old top $T$. With that top, switching to $P_1$ loses exactly labels $0,8$ among the triangle vertices and switching to $P_2$ loses exactly $1,8$. The two losses in each case are on edges to the old selected points 7 and 2, with unique tips. Consequently the maximum overlap gains over the extended $T$, always excluding the triangle from selection, are

| Deleted vertices | None | $0$ | $1$ | Any two of $0,1,8$ |
|---|---:|---:|---:|---:|
| Gain | $2m$ | $m$ | $m$ | $0$ |

The $P_j$ are disjoint ambient tight sets in the same projection. Their complete bare bipartite constraints force their own $Q_j$ partners and no other mixed conflict touches them on the comparison ground set. This realizes the two improvements without identifying independent optima. It rules out a deduction of improvement after rotation just from separate single-deletion gains, even unbounded ones.

**Why the family cannot be a first failure.** Delete one module of size $2m$ and always return its $Q_j$ shore, which has no exterior contacts. This pays even by disjoint union with $m$ edges, $\Delta_m(C)\ge2m$. Its unmarked points also exclude the global zero-label hypothesis. The local witness identities and three-opening optimum alone do not impose the paid-region obstruction.

## 6. Remaining obligation and checks

A first failure may have no ambient tight exchange on the chosen non-tip columns. Otherwise each such exchange has an incoming loss, its balanced region resists section 4, and each unique-tip loss supplies the rotation test of section 3 on a new sharp witness. The latter may again have no improving exchange. No argument here forces a successful rotation or a paid region in every graph.

Run [support_rectangles.py](support_rectangles.py) with assertions enabled. It checks 50 common projections over the fixed module top and its 14 erasure witnesses, and the two-module construction at widths 3, 4 and 6. The matching, rotation, deletion and arbitrary-width arguments are paper proofs.
