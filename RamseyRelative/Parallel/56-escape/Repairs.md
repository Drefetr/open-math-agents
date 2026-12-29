# Constructing repairs from index data

Use [README §§1–4](README.md), including the size and repetition bounds, throughout. Write $p$ for the least cost of gaining three sites on either side of a fixed terminal signing. All the upper bounds work separately on both sides. No test of Eight §2 is assumed in the constructions.

## 1. Two index transversals

Take $X,Y$ hitting $\mathcal A$ with $X\cup Y$ hitting $\mathcal B$. Suppose $e(X),e(Y)\le r$, as holds at any minimizer of $\mu$. Then
$$
 p\le e(X)+e(Y),\qquad p\le\min(r,2\mu)\quad\text{after optimization}.
$$
The second inequality uses $e(X)+e(Y)\le2|E(X)\cup E(Y)|$. In fact $p\le r$ by a star even with the original pair fixed.

**Path.** Give the centre of a three-site path one representative per $S$ class. Give the leaves one representative per class of $X$ and $Y$ respectively. All choices are distinct, including on common indices. Erase exactly the class edges between representatives internal to each leaf row. The rows are now independent and adjacent rows disjoint. The old graph remains triangle-free, so the whole output is triangle-free.

**If both ends of any erasure occur** in an independent selection, set aside the designated leaf representatives. One can also set aside the centre's representatives. The remaining class indices are independent. For selected erased endpoints in classes $j,j'$, the first excludes all remaining points of every neighbour class of $j$. The second excludes all remaining points of $U_j$ itself. Thus the remaining indices can be augmented by $j$, so there are at most $r-1$. For any set $X$, $|X|\le r+e(X)$ by deleting one endpoint per edge. With only the leaf representatives set aside the size is at most
$$
 (r-1)m+H_*+4r+2<C.
$$
To set aside **all** representatives and still use the same bound, observe that the centre's points are never edited and may simply be counted in the remaining classes by this same argument. Alternatively require $m>H_*+5r+2$ and use the cruder count. There are at most two sites in the selection.

**Otherwise** the old selection was already independent. Below size $C-2$ it needs no check. On $\mathcal A$, each selected site forces a different omission from represented classes. On $\mathcal B$, the unit of slack pays for one site. The only selectable pair is the two leaves, whose union forces a class omission. The bounds of README §4 apply even when the omission leaves a nonextendible trace. This includes empty, singleton and all allowed larger site sets on the same graph.

**Star.** Take $X=S$, $Y=S\cup\{0\}$ for cost $r$. One can even drop the new edge from the centre to the $Y$ site. The two original $S$ sites remain adjacent and their rows unchanged. Either of them may occur with the $Y$ site, which forces an omission at 0 on $\mathcal B$. The same counts work.

## 2. Sharing representatives

Keep the centre fresh. Share the leaf representatives exactly on $B\subseteq X\cap Y$. The cost becomes
$$
 e(X)+e(Y)-e(B).
$$
This specific path succeeds **if and only if** $B$ contains no index $i$ such that
$$
 t\cap(X\cup Y)=\{i\}\quad\text{for some }t\in\mathcal A.
$$
Indeed the sole new risk is both leaves costing the same single omission on $\mathcal A$. If the condition fails, use all the classes on that support less the shared point and take private covers as for a top. Erasures preserve independence, so the near takes both leaves. Otherwise the previous proof works unchanged. Taking every permitted common index maximizes the saving for this rule, possibly giving cost $\mu$.

For the 13-index graph of [41](https://github.com/Drefetr/open-math-agents/blob/736e4dd701197677d71b6e7b4c063487752edb1f/RamseyRelative/Parallel/41-third/README.md) use residues modulo 13 and steps $\pm1,\pm5$.

* $X=\{1,2,5,8,12\}$, $Y=\{1,2,3,7,10\}$ attain $\mu=4$. Share 1 and 2. This saves one erasure and achieves four.
* $X=Y=\{0,1,2,6,9\}$ also attain $\mu=4$. Each of $1,2,6,9$ is a forbidden singleton. No edge can be saved for these projections by sharing, so this prescription costs eight. Reselection still gives four.

These are controls on the path rule. They do not prove optimality of the factor two over arbitrary repairs.

## 3. A row using the private layers

From now through §5 use the **original construction**, $F=S$. Write $\mathcal P=\{t\in\mathcal A:|t\cap S|=1\}$. Let $L(D)$ consist of the $i\in S$ for which every member of $\mathcal P$ through $i$ meets $D$, including the vacuous cases.

For any $X$ hitting $\mathcal A$, put $x=X\setminus S$. We claim
$$
 p\le e(X)+r-|L(x)|. \tag{1}
$$
It suffices to prove this when the right side is below $r$, by the star.

Fix a deleted root $u$. In each layer let $B_i$ consist of its marker $p_u$ and one point assigned to $u$ from every proper $Z_P$. These form an independent row by the marker exception at the first omission. **Every independent $k$-set wholly private to this layer hits $B_i$.** In a proper pattern one needs every point of $Z_P$. In the full pattern without the core, choosing $j>0$ leaves gains at most one over the internal pairs and loses at least three markers. Thus all markers are required at equality.

Set $T=S\setminus L(x)$ and $V=(S\cap X)\setminus T$. We have $T\subseteq X$ since a single-layer support through $i$ avoiding $x$ forces $i\in X$. Use two fresh ordinary $S$ rows as the centre and one leaf. For the special leaf take

* one marker $w_u\in W$ assigned to $u$,
* one point per class of $x\cup T$, using full-pattern cover prescriptions at every adjacent layer,
* all $B_i$ for $i\in V$.

Erase the class edges among these special representatives, their edges to $w_u$ at $T$, and for $j\in x$, $i\in V\cap N_J(j)$ the edge from the representative in $U_j$ to $p_u$ in layer $i$. The last edge is the only contact with $B_i$ there. As $S$ is independent the total is exactly $e(X)+|T|$. The special row is now independent and disjoint from the centre.

As before, using both endpoints of a class erasure makes a large selection impossible. In the absence of such use, an old selection of size at least $C-2$ still has a support and omits at most $H_*+2$ class points. It cannot use both ends of an erased marker edge. For $w_u$ all other points of the same $T$ class exclude it. For a layer marker the repeated prescription gives at least $B_*-1$ other points in the same class excluding it. Thus the large old selection was originally independent.

On $\mathcal A$ an ordinary site forces one class omission, and at most one ordinary site occurs. A violation with the special leaf would require **equality** in the old bound $C-b_t$, and no class omissions except the one ordinary contact if an ordinary site is taken. If $t$ meets $x\cup T$, its required special representative is therefore present. Otherwise $t$ meets $V$ since $X$ hits $\mathcal A$, and $t$ has at least two $S$ indices by definition of $T$. Equality in the sum of layer bounds then excludes every core vertex by double counting. Every represented layer attains $k$ privately, so a represented $B_i$ is hit. On $\mathcal B$ the only danger is a near taking both leaves. Equality requires $w$ points from $W\cup M$. Omitting $w_u$ is impossible by matching each nonroot to its own marker, leaving $w_u$ unmatched. This proves (1) including all near and lower traces.

In particular
$$
 p\le |\{i\in S:\exists t\in\mathcal P,\ i\in t\}|
$$
by $X=S$. If $\mathcal P$ is empty the price is **zero**. [Hamming §§2,5](Hamming.md) shows that even an unbounded $\mu$ is compatible with this outcome. No bound on $\mu$ in terms of $p$ alone is possible.

## 4. Relaxed transfer and simultaneous insertion charges

For $X$ hitting $\mathcal A$, $x=X\setminus S$, and **any** $D\supseteq x$, put
$$
 c(D,X)=e(X)+|D|-|x|+
 \sum_{j\in D\setminus(S\cup x)}|N_J(j)\cap(S\setminus D)|,
 \qquad
 \delta=\min_{X,D}\{c(D,X)+r-|L(D)|\}.
$$
In particular $\delta\le r$ by $X=S$, $D=\varnothing$. Then
$$
 p\ \ge\ \min(\mu,\delta). \tag{2}
$$
For the tests as stated in the question, retain (i) through budget $h<r$. It is enough to have $\mu>h$ and
$$
 c(D,X)+r-|L(D)|>h \tag{3}
$$
only on the eligible $X$ and $|D|\le h$ with $x\subseteq D$. Indeed any cheaper violation of (3) has $e(X)\le h$ and $|D|\le c(D,X)\le h$ by (i). One can dispense with (i) altogether by testing up to $|D|\le 2h$, since $|x|\le2e(X)$ by the neighbourhood observation in README §5. Keeping unrestricted $D$ gives the same conclusion.

**Proof.** Suppose $\mu,\delta>h$ for an integer $0\le h<r$. Use the protections and notation $D_1,Z$ of README §5. For projected $X$ the charges to $E(X)$ are class-to-class or class-to-layer erasures, each between the two corresponding indices. Set $D=x\cup D_1\cup Z$. At least $c(D,X)$ edits are needed away from $W$ and from pairs internal to $M$.

Indeed the indicated damage outside $x$ costs $|D|-|x|$ additional edits. For **each** $j\in D\setminus(S\cup x)$ choose one insertion from $u_j\in U_j$ to $v_j\in M$. For every $i\in N_J(j)\cap(S\setminus D)$ the prescribed cover of $u_j$ in $Y_i$ contains a neighbour of $v_j$ since every layer is a selector here. That contact to $v_j$ is intact as $i\notin D_1$. Avoiding a triangle requires an erasure from $u_j$ to that layer. These are distinct for different $(j,i)$ even for identical core endpoints. They are external to the damage charges and to $E(X)$ since $j\notin X$. Insertions at indices already in $x$ are deliberately not charged this way.

First use this count with $X=S$, $x=\varnothing$, with no projection erasures required. If a present rim edge were erased internally to $M$, then $c(D,S)\le h-1$. Thus $r-|L(D)|>0$ by (3). Take a member of $\mathcal P$ avoiding $D$ and use the link witness in its unique layer. As in README §5 at most $h-1$ insertions remain, so some centre is available and the protected independent set has size $C+1$. Present and opposite rim edges thus retain status.

Now project any candidate row as in README §5. This step only needs the private covers, protections and triangle-freeness. Each $i\in S\setminus R$ must lie in $L(D)$, or a single-layer support avoiding $D$ through $i$ misses $R$ and gives a missed top by the intact disjoint response. If the row meets $W$, the additional erasures to it cost at least $|R\cap S|\ge r-|L(D)|$, contradicting (3). Finally $\mu>h$ forces a common missed near for every two rows as before. This proves (2) including budget zero. The present-edge step is vacuous at zero.

## 5. Constructive converse for damage

A failure of (3) does give a repair, possibly at a larger price. Put $T_0=D\cap S$, $Z_0=D\setminus(S\cup x)$, and $d=c(D,X)+r-|L(D)|$. Then
$$
 p\le d+e(D)-|Z_0|\le d+\lfloor |D|^2/4\rfloor . \tag{4}
$$
Use (1) with $X'=X\cup Z_0$. The new edges to $S\setminus D$ are paid by the sum in $c$, and all remaining new edges lie within $D$. Moreover
$$
 r-|L(x\cup Z_0)|\le r-|L(D)|+|T_0|
$$
because members of $\mathcal P$ meet $S$ only once. This gives (4) by the triangle-free edge bound. To recall it, summing the endpoint degree bound $d_u+d_v\le |D|$ over edges of $J[D]$ bounds the sum of squared degrees by $|D|e(D)$, and Cauchy gives the result. If $|D|\le h$ and $d\le h$, the cost is at most $h+\lfloor h^2/4\rfloor$. For $D=x$ there is no loss by (1).

**A mixed repair independent of the size of $x$.** In fact one always has
$$
 p\le d+\lfloor d^2/4\rfloor . \tag{5}
$$
We give the construction to account for interacting insertions. Put $T=S\setminus L(x\cup Z_0)$, so $T\subseteq X$ and $|T|\le r-|L(D)|+|T_0|$. Use the special leaf of §3 with this smaller $T$ and $V=(S\cap X)\setminus T$, keeping all $x$ representatives. Those erasures cost $e(X)+|T|$.

Fix an opposite edge $vw$ of the link at root $u$ (here $w$ in $vw$ denotes an endpoint). By clause minimality choose an assignment failing just that edge. Include in the special leaf the link points assigned the side sign. They are independent on this side and hit every other opposite edge. Neither endpoint of $vw$ is included. These new contacts have no edges to the special leaf's other contacts since its marker and assigned points belong to the deleted root.

For each $j\in Z_0$ choose a fresh $z_j\in U_j$ with full-pattern prescriptions. These points are outside the rows. Insert $z_jv$ and erase $z_jp_v$ in each neighbouring $S$ layer. Erase also every old edge among the $z_j$. The original common neighbours of $v,z_j$ were exactly the indicated markers. Indeed the full prescriptions contain all markers and no assigned points, the class sees neither $W$ nor the core, and the core sees no class. The $z_j$ are now independent, so the insertions make no triangles jointly. The rows remain independent and the centre's row disjoint from both leaf rows. Total cost is
$$
 e(X)+|T|+|Z_0|+\sum_{j\in Z_0}|N_J(j)\cap S|+e(Z_0)
 \le d+ e(T_0\cup Z_0)\le d+\lfloor d^2/4\rfloor .
$$
Here $|T_0|+|Z_0|\le d$. Use the star instead if this construction costs at least $r$.

For the cap, the same erased-pair proof applies. There are at most $|X|+|Z_0|\le r+e(X)+|Z_0|\le 2r$ designated special class points in the case used. Repeated prescriptions exclude both ends of any marker erasure in a large selection. Thus a large old selection is independent in the original graph. The only new case in the equality argument of §3 is $t\in\mathcal P$ missing $x\cup T$. Its unique $S$ index is in $V$, and it contains some $j\in Z_0$. At equality $z_j$ is selected because the only possible ordinary omission is in $S$.

In that selector a proper pattern attaining $k$ together with old core points must include every point assigned to root $u$ by the matching bound, contradicting avoidance of $B_i$. In the full pattern the pair $(u,p_u)$ is empty, so at least one leaf is needed and no other core-marker pair can be empty. Each chosen leaf therefore corresponds to a triangle containing $u$, with its two other points selected in the core. They form an opposite rim edge missed by the added link contacts. The only possibility is $vw$. This contradicts $z_jv$. Thus (5) holds. The proof checks the final graph even when a partial sequence of changes would have triangles.

**Consequence for the original layers.** Combining (2), (5) and §1,
$$
 \min(\mu,\delta)\le p\le
 \min\{r,2\mu,\delta+\lfloor\delta^2/4\rfloor\}.
$$
Along any sequence of the original constructions satisfying the stated size and protection hypotheses, $p\to\infty$ exactly when **both** $\mu\to\infty$ and $\delta\to\infty$. For unboundedness pass to a common subsequence. The stronger damage charge in §4 is not used in the modified host proof.

## 6. Replacements and products

**Balanced independent blow-up.** Replace each index of a fixed $J$ by $s$ independent twins with complete joins over original edges. Degree and independence both become $sr$, diameter stays two and triangles are impossible. Distinguish just one copy of 0. Every maximum support fills all fibres it uses, hence a support containing any twin of 0 must contain that distinguished point. Thus $\mathcal A,\mathcal B$ correspond exactly to the original families. Projecting two hits to occupied fibres cannot increase their union edge cost. Conversely use one fixed representative of each occupied fibre for both hits, preserving that cost. Hence $\mu$ is unchanged. For $s\ge2$, $\mathcal P$ is empty and **price is zero** by §3. Arbitrarily many successive balanced replacements give the same conclusion as soon as one factor exceeds one.

**More general iterations.** Independent substitutions with positive varying multiplicities flatten to a single substitution on the original base. When the final graph satisfies the index hypotheses every support fills its occupied fibres, whose indices form a maximal independent set of the base. One representative per fibre of a fixed closed base neighbourhood hits all such supports. Use this for one leaf and the entire new $S$ for the other, so the cost is bounded by the degree of that base vertex. For a base satisfying the original hypotheses the least base degree is at most the new degree. If every final neighbour fibre of the distinguished base point has at least two vertices, the zero-price argument applies again.

Even partial lifts have a restriction. If a regular index graph of degree equal to independence maps homomorphically to a fixed triangle-free graph, the preimage of the neighbourhood of each image point is independent and contains the whole neighbourhood of each vertex above it. Equality of sizes forces all these joins complete. Restrict to the occupied image. This includes any iteration with a surviving homomorphism to a fixed base. A direct categorical product of two eligible factors already fails the degree condition since taking a maximum in one times the entire other factor beats the product of the degrees.

**Threshold product.** The product of edges in [Hamming](Hamming.md) does satisfy all graph requirements, has unbounded $\mu$, and has zero price with the original layers. It gives unbounded price with the two kinds of layer of [README](README.md). The distinction comes from which layers can supply disjoint responses when several are represented. Iterating an expensive component alone does not enforce that property.
