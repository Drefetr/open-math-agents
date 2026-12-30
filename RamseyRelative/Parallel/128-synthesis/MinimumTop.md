# Minimum-edge tops and the cost of replacing lost edges

**Outcome.** Minimum-edge selection gives a quantitative upper bound on compulsory ownership and on the expected deletion bill. The Ramsey input makes the bound robust to removing the most productive rows. The obstruction is that replacement edges can come entirely from contacts that yield no ownership saving. Even when there is a saving, direct optimization of the rows already captures it. I get no uniform existence theorem and pause this branch here.

Use the [first-failure setting](StructuralGuide.md) and [joint top blocks](TopBlocks.md). No edges are changed. Put $\delta=M(C)-M(C-1)$. On the single graph $G$ of order $M(C)+1$ choose a safe $C$-set $T$ minimizing $h=e(G[T])$. Such a set exists by the smaller-cap comparison. Write $O=V(G)-T$, $n_O=|O|$, $d_i=\deg_{G[T]}(i)$ and $s_w=|N(w)\cap T|$.

## 1. Which replacement edges save anything?

Start by assigning every outsider $w$ to all its top neighbours. Its compulsory owners $F_w$ are its bare neighbours in $T$ and both endpoints of every top edge with tip $w$. For each $i\in T$ write
$$
 U_i=\{w\in O:iw\in E(G),\ i\notin F_w\}.
$$
Call these incidences optional. Omitting ownership of a subset of $U_i$ is legal exactly when that subset is independent. Indeed an edge between two omitted neighbours gives an uncovered triangle at $i$. All other requirements at $i$ are paid by the retained owners. Different rows may choose their omitted sets independently, even when they omit the same outsider. Throughout, a row means the outside part of a return block.

Take **any** competing top $T'=R\cup X$, with $R=T-P$ and $X\subseteq O$, $|X|=|P|$. Put $L(P)=h-e(G[R])$. Minimality gives
$$
 L(P)\le e(G[X])+ \sum_{w\in X}|F_w\cap R|
                 +\sum_{i\in R}|U_i\cap X|.                         \tag{1}
$$
All terms on the right count actual replacement edges. Each $U_i\cap X$ for $i\in R$ is independent because $T'$ is triangle-free. Thus the last sum really can be saved. For a single swap of $i$ for $w$, this gives $s_w-1\ge d_i$ since $iw$ must be present by maximality of $T$. At least $[d_i-|F_w\cap R|]_+$ incidences can be omitted.

For each $i$ put
$$
 a_i=\max_{T'\ni i}|U_i\cap(T'-T)|,\qquad A=\sum_{i\in T}a_i ,
$$
where the maximum is over safe $C$-sets of this same graph. Choose one witnessing independent omission set per row. The tops themselves need not combine. The omissions combine by the row test above. If $m_w$ counts the resulting owners, then
$$
 \sum_w |F_w|\le\sum_w m_w=S-A,\qquad
 S=\sum_w s_w=\sum_{i\in T}\deg_G(i)-2h\le C^2-2h.                  \tag{2}
$$
Neighbourhoods are safe, giving the degree bound. The next step gives a lower bound on $A$ without knowing the competing tops.

## 2. Using Ramsey order to remove high-saving rows

Fix any seed $Y$ of at most $\delta$ vertices and work in $H=G-Y$. Every further deletion of at most $\delta-|Y|$ points leaves order above $M(C-1)$. It therefore leaves an **intrinsically** safe $C$-set, which is also an original top. In particular all edges it uses have actual surviving tips.

Take any upper bound $F(Y)$ on the number of replacement edges of the first two types in (1) in such a top. One computable bound counts all edges of $H$ still in triangles that lie within $O$ or are compulsory top-to-outsider contacts. It is valid to discard endpoints certified unable to occur in a safe $C$-set of $H$. Keep such endpoints as potential tips when testing support. This bound persists under further deletions since intrinsic safety in the smaller graph implies safety in $H$.

Put $I=T-Y$, $q=|I|$, $r=[h-e(G[I])-F(Y)]_+$. For every $Z\subseteq I$ with $|Z|\le\delta-|Y|$,
$$
 \sum_{i\in I-Z} a_i\ \ge [h-e(G[I-Z])-F(Y)]_+\ \ge r.               \tag{3}
$$
Indeed take one actual surviving top in $G-(Y\cup Z)$ and use (1). Its retained top part is contained in $I-Z$. This only uses the singleton Ramsey jump. The seed and extra deletions are tests of the original graph, with no cost carried into the separate block construction.

For $0\le t\le\min(q,\delta-|Y|)$ remove the $t$ largest $a_i$ in $I$. If $t=q$ a positive $r$ is impossible. Otherwise the remaining $q-t$ entries sum to at least $r$, so every removed entry is at least $\lceil r/(q-t)\rceil$. Thus
$$
 A\ge r+t\left\lceil\frac r{q-t}\right\rceil.                         \tag{4}
$$
A different bound averages (3) over uniform $t$-subsets. For $q\ge2$, $t<q$ it gives
$$
 A\ge\frac q{q-t}\left[h-F(Y)-
 \frac{(q-t)(q-t-1)}{q(q-1)}e(G[I])\right]_+.                         \tag{5}
$$
These are bounds on one common vector. One can maximize over seeds or minimize its sum under all constraints (3) with $0\le a_i\le\alpha(G[U_i])$. Adding overlapping seed bounds without accounting for the shared rows would overcharge.

### What the free replacement edges must supply

Write $s_i^*=|N(i)\cap O|$. Returning $i$ alone with a maximum independent omission set in $U_i$ costs $1+s_i^*-\alpha(G[U_i])$. It follows that
$$
 a_i\le\alpha(G[U_i])\le s_i^*-\delta .
$$
In particular a negative right side already pays. Substituting this in (3) gives a direct test on each surviving row set $J=I-Z$.
$$
 F(Y)\ge h-e(G[J])-\sum_{i\in J}(s_i^*-\delta).
$$
This isolates the case in which a large replacement requirement coincides with little spare capacity in the rows. A violation forces either failure of the intrinsic top to survive the deletion or an affordable singleton return. The statement is meaningful as a test when $F(Y)$ comes from independent counting of available supported edges, without enumerating competing tops.

## 3. An upper bound for the actual mean bill

Take any integral lower bound $A_0\le A$ from section 2. For $1\le d<C$ define on the integers $0\le m\le C$
$$
 g_d(m)=1-\binom{C-m}{d}/\binom Cd
$$
and interpolate linearly. This function is increasing weakly and concave, since its forward differences are $\binom{C-m-1}{d-1}/\binom Cd$. For the single family constructed in section 1 the mean bill obeys
$$
 d+\sum_w g_d(m_w)\ \le\ d+n_O g_d((S-A_0)/n_O).                    \tag{6}
$$
If the upper bound is strictly below $\Delta_d(C)+1$, integrality supplies a paid deletion. Equivalently a first failure requires the right side to be at least that threshold at every depth. One can retain the intervals $|F_w|\le m_w\le s_w$ and maximize the separable sum subject to $\sum m_w\le S-A_0$ for a sharper bound. Starting at the lower endpoints and buying the largest available forward difference is exact for this relaxation by decreasing marginal gains.

**Scope.** This is a numerical upper bound derived from exchange and order. It does not imply that compulsory counts are small. Minimizing $h$ alone even increases the allowance $C^2-2h$. Furthermore directly omitting an independent set of size $\alpha(G[U_i])$ in each row always saves at least $a_i$. Thus the exchange estimate cannot beat that direct choice in total multiplicity. It need not optimize the distribution of the savings. The [exact survivor graph](TopBlocks.md) can still do better on a particular retained subset.

## 4. Two controls

**Positive saving.** Take one bare pair $i,x$ and two disjoint independent groups $J_i,J_x$ of size $m$ with no mutual edges. For each $u\in\{i,x\}$ and $j\in J_u$ make a triangle $ujp_{uj}$ with its own tip. Attach two pendant leaves to each tip and add no other edges. The graph is $K_4$-free. A top cannot take a tip since replacing it by its leaves increases size. Thus every top takes all leaves, both groups and one of $i,x$. The cap is $6m+1$ and both tops have $m$ edges.

Choose $i$ in $T$. After deleting $i$ the other top survives intrinsically. Excluding tips as selected endpoints by the leaf argument gives $F(\{i\})=0$. All $m$ replacement edges $xj$ for $j\in J_x$ are optional because $x$ sees an independent set in $T$. Thus the exchange saves $m$ incidences simultaneously. This illustrates one witnessed exchange, without claiming the order hypothesis for other deletions.

**No saving despite many exchanges.** Take any number of disjoint copies of $K_{m,m,m}$ with $m\ge2$. Every top takes two whole classes per copy and has $m^2$ edges per copy. All choices tie, and any combination of class swaps works simultaneously. Even one arbitrary vertex deletion leaves an intrinsic top since the damaged class can be omitted and still supplies tips. Yet each outsider is forced at all $2m$ neighbours in its own top. All $U_i$ are empty. The replacement edges in (1) can always be compulsory. The optimal mean and the optimal bill at any given depth are invariant under switching tops here.

Both controls have order below $2C\le M(C)$, so neither simulates the full Ramsey hypothesis. In a first failure the residual obstruction is enough supported replacement capacity inside the outsiders or at compulsory contacts after the paid seeds, or optional savings too small to reach (6)'s threshold. No argument here rules this out. The exchange calculation does not supersede direct row optimization, so it gives no reason to continue optimizing top density alone.

[Finite checks](minimum_top.py) cover 4,946 exchanges, 11,951 seed constraints, 240 spread bounds and 3,875 mean bills on labelled five-vertex graphs without four-cliques. The deletion checks use actual surviving tops in place of any assumed Ramsey order. The unbounded assertions are paper proofs.
