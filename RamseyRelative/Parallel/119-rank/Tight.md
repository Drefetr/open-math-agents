# Tight equality with both supported paths

Supplement to [119](README.md). All results below are paper proofs. Fix its hypotheses and notation, including the Bare return tests and ambient marks, and assume $d=e=0$. Thus
$$
q=C-4=r+g,\qquad g=g_*,\qquad \beta(X)=|X|.
$$
Assume both paths of [Guard §2](../../JointRepair/Guard.md), supported on the even steps in **the original $G[D]$**. They follow in the first failure under the gap and induction hypotheses there. The argument uses no numerical Ramsey values. Put $H'=H_0\cup J$.

**Result.** Either a same-order repair is available, or there are compulsory vertices on both shores of $U$ and the following further losses. Put
$$
X_u=X\cap N(u),\quad X_x=X\cap N(x),\quad
I_u=A\cup Q\cup X_u,\quad I_x=B\cup Q\cup X_x.
$$
For $V=W_0,U$ define $m_V(I)$ to be the largest size of $L\subseteq V$ with $L\cup I$ ambient-safe, for $I$ safe and disjoint from $V$. Write $m_V^p(I)=m_V(I\cup\{p\})$ when defined. Then
$$
\begin{aligned}
(r-m_{W_0}(I_u))+(g-m_U(I_u))&\ge |I_u|-1\ge 2+|X_u|,\\
(r-m_{W_0}^p(I_u))+(g-m_U^p(I_u))&\ge |I_u|\ge 3+|X_u|,\\
r-m_{W_0}(I_x)&\ge |I_x|-g,\\
r-m_{W_0}(Q)&\ge |Q|-\min\{g-|B|,\ 1+\tau\}.
\end{aligned}
$$
Here $\tau$ counts the members of $H_0$ adjacent to **some** point of $Q$ in a maximum of $U$ chosen to minimize that count, i.e. $\tau=\min_{P}|P\cap H_0\cap N(Q)|$ over ambient maxima. There is a stronger $p$ version below. In the first line one may use the ordinary ranks $\rho(V-N(I_u))$ in place of $m_V(I_u)$, so the two lost units hold even as a statement purely about ranks of induced subsets with ambient marks. The loss concerns restrictions of the two ranks. It does not assert $g_*<g$ or $d>0$ in the original partition.

## 1. What survives every full guard

If any of the constructions below has no violating trace we are done by the strict mark drop in [119 §1](README.md). Otherwise fix an arbitrary full guard of $X$, with any permitted extension into $W_0$, and use the unthinned completion first. There is a trace $\{p\}\cup L\cup K$ with $L$ a top of $W_0$ and $K$ a top of $U$. In particular $m_{W_0}^p(\varnothing)=r$ and $m_U^p(\varnothing)=g$. These are separate existence statements.

In fact
$$
g\ge1+\max\{|B|,|H'|\}.
$$
Add $B$ to $L$ and return $u,y,v,w,l$. This works since $H,Q,A,p$ are absent, $B$ misses $u$, and $L$ is anticomplete to $B$. This gives the first inequality. For the second use $L,p,H'$ with $x,y,l,v$. The set before the roots is safe by anticompleteness to $H'$ on $L$, independence of $H$ and the original trace on $L,p$. At $x$ the old contacts are independent, $J$ has no edges to $L$ or $H_0$, $p$ misses $x$, and the $xl$ crossing is absent. This gives the second inequality.

Take the bipartite graph of **ambient bare** pairs on $B,H'$. Its independent sets are precisely the ambient-safe subsets of $U$. The intersection of all its maximum independent sets contains sets $B_f,H_f$ on the respective shores with
$$
|B_f|\ge g-|H'|\ge1,\qquad |H_f|\ge g-|B|\ge1,\qquad J\subseteq H_f,
$$
where we take the full intersections on each shore. Indeed for two maxima take the intersection on the first shore and union on the second, and also the reverse choice. Both sets are independent and their sizes sum to $2g$, hence both are maxima. Iterate on either shore. Every $J,B$ edge has witness $x$ in the ambient host, so $J$ is isolated in the bare graph. Deleting any one of these compulsory vertices therefore drops the ambient rank of $U$ by one.

In particular every $b\in B_f$ needs a common neighbour with $p$ in $X-N(u)$. Indeed support in $D$ follows by completion, $B,H$ cannot supply it, $W_0$ misses $b$, and $p$ misses $N(u)$ by bareness. Also each $b\in B_f,h\in H_f$ needs a common neighbour in $A\cup Q\cup X$. These tests apply again after any allowed thinning, using only surviving edges. They require no fixed selected top. For instance if all the witnesses for one forced pair can be destroyed by the shore erasure in 119 §1, that edit and completion repair.

## 2. A further repair by adding bare edges

Fix any one thinning (possibly empty) and completion, giving $F^+$ as in 119. Fix a guard covering $X$ and write $I_0$ for its extra coverage in $W_0$. For each $c\in B_f\cup H_f\cup\{p\}$ choose an independent set $D_c\subseteq W_0-I_0$ such that every $t\in D_c$ misses $c$ and has no common neighbour with $c$ in $F^+$. Require the centres assigned to each $t$ to be independent in $F^+$. One can just use one shore and disjoint sets. Add all $ct$.

A triangle using one addition fails the common-neighbour test. Two additions would share an endpoint and violate one of the two independence tests. Three are impossible. Every added edge is bare. No final site row contains both endpoints because the only $W_0$ points in rows are guarded. Thus the full strict-drop argument still applies. Any violating selection projects back and contains **all** the centres by §1 and equality, so it misses every $D_c$. Consequently
$$
\rho\left(W_0-(I_0\cup\bigcup_c D_c)\right)=r
$$
is necessary. Even the maximum intrinsic size there compatible with $p$ in $F^+$ must equal $r$. A strict drop in either test is a repair. This lets different forced vertices exclude different independent classes without consuming any of the three colours on $X$.

For precision, the latter test is exact if one also checks the other factor. In $F^+$ the two parts $W_0,U$ are anticomplete. A size $r$ intrinsic selection on the remaining $W_0$ compatible with $p$ combines with **any** size $g$ intrinsic selection of $U$ compatible with $p$ there. No triangle can straddle the two parts. For the $U$ selection both shores occur by §1 and completion enforces the candidate tests. The new additions miss the selection, and sites $0,3,6,12$ fit. Conversely a violation gives both selections. This product is for one fixed graph and guard only.

## 3. Charging both paths

On either simple path let $k$ be the number of $T$ vertices and $j$ the number of those in $J$. The path starts at an old crossing tip and ends in $Q$, so $k\ge2$. Each visit to $J$ is followed by a supported even step to a distinct old vertex outside $H_0$ by independence of $H$. The vertex cannot be $p$, and by Bare §2 it belongs to $A$ on the $u$ arm or $B$ on the $x$ arm. None is the starting tip. Hence
$$
|A|\ge1+j_u,\quad |B|\ge1+j_x,\quad
|Q|\ge\max(k_u-j_u,k_x-j_x).
$$
In particular $|I_t|\ge1+k_t+|X_t|$ on each arm. The same $Q$ is counted once in each **separate** test. This includes paths sharing all their tips and witnesses.

For any ambient-safe $I$ outside $W_0\cup U$ in $D$, maxima defining the two $m$ values combine over $I$ by anticompleteness. Every ambient-safe subset of $D$ takes $y,l,v$. Therefore
$$
m_{W_0}(I)+m_U(I)+|I|\le q+1.
$$
The same calculation with $p$ included costs one more. Apply to $I_u$, which lies in $N(u)$ and hence is triangle-free with all internal edges marked by $u$. It misses $p$ entirely. This proves the first two losses. If either lower bound fails, the indicated union and three roots explicitly violate the input cap. Equivalently at fixed $q=r+g$, if the ordinary losses are insufficient there can be no such tight configuration, and if the $p$-compatible tops needed for the conditional interpretation fail, the guard construction repairs.

For $I_x$ use the full set directly. It lies in $N(x)$, misses $H$, and an ambient selection from $W_0$ along with it takes **four** paid roots $y,v,w,l$. This proves the third line. In fact one can also add $J$ and pay three roots. Compatibility on $W_0$ is unchanged since it misses $J$ and all of $I_x\cup J$ lies in $N(x)$. Thus
$$
r-m_{W_0}(I_x)\ge |I_x|-g+\max(0,|J|-1).
$$
This bound is at least $1+k_x+|X_x|-g+\max(0,|J|-1)$, and also at least $|B|+3+|X_x|-g$ because $|T|=4$.

For a more localized common test take **any** $Q'\subseteq Q$. With $B,Q'$ and a best $W_0$ selection compatible with $Q'$, four paid roots return. The whole $B$ can be included since it misses $W_0$ and its edges to $Q'$ are marked via $x$. Alternatively take any ambient maximum $P$ on $U$ and remove only $P\cap H_0\cap N(Q')$. The rest accepts $Q'$ since $J$ misses $Q'$ and $B\cup Q'$ is safe. Three paid roots return. This proves the final line for $Q'=Q$, and its version with $Q'$ throughout. If $P$ accepts $p$, retain $p$ and take the $p$-compatible $W_0$ maximum for $Q'$. This gives
$$
r-m_{W_0}^p(Q')\ \ge\
|Q'|-\min_{P:\ |P|=g,\ P\cup\{p\}\ {\rm safe}}
|P\cap H_0\cap N(Q')|,
$$
where $P\subseteq U$. In particular a single such maximum missing all $H_0$ contacts to the two terminal tips forces one unit per **distinct** terminal on the $W_0$ side. More generally for every $p$-compatible pair of tops $L,P$, the points of $Q$ can be matched to distinct neighbours in $L\cup(P\cap H_0)$. For any $Q'$ delete its neighbours there and insert $Q'$ alongside $p$. The remaining set is safe by the same argument and takes three roots, so at least $|Q'|$ deletions were necessary. This is Hall's condition. No witness is presumed selected.

**Simultaneous matching.** In fact match **all** of $I_u$ into $L\cup P$ at once with the following allowed neighbours, intersected with $L\cup P$:
$$
\begin{array}{c|l}
t\in Q & N(t)\cap((W_0-N(u))\cup H_0)\\
t\in A\cup X_u & N(t)-N(u).
\end{array}
$$
Here $L,P$ are any ambient tops separately compatible with $p$. For any subset of requests delete the union of their allowed neighbours and insert the requests with $p$. At an inserted old contact all remaining neighbours inside the selection are in $N(u)$, so spokes are marked and there is no triangle. This also disposes of triangles involving both kinds of requests. At an inserted $Q$ point the remaining old neighbours are in $B$ or in $W_0\cap N(u)$. Each class is independent, they are anticomplete to each other, and spokes are marked via $x$ or $u$. The point $p$ sees no request. Hence Hall's condition follows from the same three-root return. In particular neither $J$ nor any $u$ contact in $L$ can pay even one request. Without requiring compatibility with $p$, arbitrary tops admit the same matching with at most one unmatched request (add a universal dummy on the supply side and omit $p$ in the proof).

One may instead use $N(t)-N(u)$ for **every** request, including $Q$. Then all surviving contacts of a request are in the triangle-free link of $u$. This second version can charge $B$ for $Q$ but spares all of $H_0\cap N(u)$. The two matchings need not agree.

## 4. Order at the reduced ranks

Write $Z=A\cup Q\cup X$. For each $V=W_0,U$ let $V^-=V-(N(I_u)-N(u))$, and write $a=\rho(W_0^-)$ and $b=\rho(U^-)$.
All contacts retained in either part are in $N(u)$, so each ambient-safe selection there accepts $I_u$ by the second matching argument. Then
$$
a+b\le q+1-|I_u|\le C-4-k_u-|X_u|\le C-6.
$$
Consequently with $c=|(W_0\cup U)\cap (N(I_u)-N(u))|$,
$$
|Z|+c\ge M(C)-15-M(a)-M(b)
\ge \Delta_{C-a-b}(C)-15.
$$
Indeed $n=16+|Z|+c+|W_0^-|+|U^-|$, the remaining orders are bounded by smaller-cap comparison at their actual ranks, and disjoint union of triangle-free extremizers gives $M(a+b)\ge M(a)+M(b)$. One can optimize the retained sets further. Any subsets of $W_0,U$ on which every ambient-safe selection takes $I_u$ work with the corresponding actual ranks and omitted count. For example it suffices to remove bare contacts, vertices completing a triangle with two points of $I_u$, and a vertex cover of the remaining edges forming triangles with one point of $I_u$, all using ambient marks.

The $x$ test gives a distinct order charge. Put $W_x=W_0-N(Q\cup X_x)$, $s=\rho(W_x)$. Then
$$
s\le q-|I_x|-\max(0,|J|-1),\qquad
|Z|+|U|+|W_0-W_x|\ge\Delta_{C-s}(C)-15.
$$
Here $W_0$ already misses $B$. Both inequalities hold on the original partition. The charges need not be disjoint.

## 5. Boundary

The conclusions force further rank loss even when no mandatory point of a $W_0$ top is known. They leave open whether all the losses can be paid simultaneously while the intrinsic $p$-compatible tops on $W_0$ survive every legal extra deletion and the $U$ factor survives every thinning. In particular the rank loss after restricting to noncontacts does not by itself reduce the unconditioned $r+g$. No exhaustive exclusion, computation or new Lean theorem is used in this supplement.
