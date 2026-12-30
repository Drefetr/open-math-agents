# Returning independent pools and moving bare contacts on erasure cuts

**Result.** A failed transfer can be tested on a whole independent set of columns. Private selections that prevent moving one column give actual substitutes when several columns move together. Ramsey order forces specified intersections even after deleting candidate substitutes. Each partial intersection also gives a matching. Full intersections require a separate hit. At first-failure order the same pool must expand outside the missed selection, with room even after one exchange partner per point has been forbidden. The remaining obstruction is compatibility of those substitutes with the retained contacts and with the full intersections.

## 1. Order screen

Use one minimum-marked first failure $G$, safe cap $C$, order $M(C)+1$, $M(c)=R(3,c+1)-1$, $\Delta_d=M(C)-M(C-d)$. Write $N[P]$ for the closed neighbourhood. For every nonempty independent $P$ of size $d$,
$$
                       |N_G[P]|\ge\Delta_d+1.                         \tag{1}
$$
Otherwise delete this neighbourhood. Every intrinsically safe remainder can take back all of $P$ in the original graph, contradicting the comparison at $C-d$. This also handles $d=C$ with $M(0)=0$. An independent pool larger than $C$ already violates the cap.

Apply (1) before treating any construction as a candidate obstruction at Ramsey order. In the [previous control](ErasureRows.md) a full block side $U$ has size $n$ and closed neighbourhood of order $2n+1$. Disjoint union gives $\Delta_n\ge M(n)\ge 2n+\lfloor n/2\rfloor$. Thus the block itself pays, irrespective of overall order or connectivity. Passing a selection of pool tests does not certify (1) for all pools.

A stronger version will be useful. For any originally safe $S$ and independent $P\subseteq S$,
$$
                  |N_G(P)\setminus S|\ge \Delta_d+1-d.                \tag{2}
$$
Delete $P$ and these outside neighbours. An original forbidden set meeting $P$ cannot lie in $S$. If a triangle meets $P$, every other point of it is adjacent to the point in $P$. Thus all original conflicts through $P$ are hit and the same return works. Failure of (2) pays even if the ordinary closed neighbourhood is too large.

## 2. Choosing the rows on an actual witness cut

Take any [erasure witness](ErasureRows.md) $W$ for $uv$, set $T=W-v$ and $E=V(G)-T$, and choose $a=u$ and any $b\in W$ completing a triangle with $uv$. Thus $ab$ is an edge of the triangle-free top $T$. Both orientations and every tip can be tried. We change only contacts crossing this cut.

First use $H=G-\{a,b\}$, leaving all its contacts intact. Keep $ab$ and the prescribed rows $L_i=N_T(i)-\{a,b\}$ for $i=a,b$. These rows are independent and disjoint. Give the two sites disjoint independent neighbourhoods $A,B$ in $H$ extending the prescribed rows, adding points only in $E$. All contacts at the sites become bare, including $ab$. Every other triangle was present originally, so marks strictly decrease. The exact cap test is that **each row meets every intrinsically safe $C$-set of $H$**. Indeed at most one site returns. The rank of $H$ is at most $C$ by induced restriction. All witnesses in $H$ are recomputed just once.

One can instead prescribe any legal whole-cut wiring away from $a,b$ and use that graph as $H$. Discard it if its rank exceeds $C$. The same cap test applies. For (2) a selection of that modified graph must separately be safe in $G$. Below we use the unchanged $H$, where this holds automatically.

## 3. A batch transfer with simultaneous substitutes

Choose legal rows maximizing the total number of hits, counting an $H$-top once for each row that hits it. Minimize total row size second. If there is a miss, name a missing row $A$ and a missed top $S$. Write $N_H(A)$ for all neighbours of members of $A$. Set
$$
             Q=(S\cap B\cap E)\setminus N_H(A),\qquad d=|Q|.
$$
Every exterior point of $S$ not blocked by $A$ must already belong to $B$, since otherwise one could add it to $A$. Thus $Q$ is the entire freely movable part of $S$ on this shore. It is independent in $G$. If empty, the miss is already blocked by the receiving row or the fixed shore. This case is not excluded.

Suppose $Q$ is nonempty. For **every** nonempty $K\subseteq Q$ move $K$ from $B$ to $A$. The only receipts that can be lost are
$$
 \mathcal D_K=\{Y:\ Y\text{ an }H\text{-top},\quad
                         \varnothing\ne Y\cap B\subseteq K\}.
$$
The available replacements for $B$ are
$$
 R_K=E\setminus\big(A\cup B\cup N_H(B-K)\big).
$$
An independent subset of $R_K$ hitting $\mathcal D_K$ would retain all previous hits and gain $S$ for $A$. Hence no such subset exists. In particular for every $z\in Q$ there is a private $Y_z$ with $Y_z\cap B=\{z\}$. These coexist as tests of the same two rows. The individual substitutes unavailable because of neighbours in $K-z$ can become available together.

For any $Y\in\mathcal D_K$ there is a matching
$$
                        K-Y\longrightarrow Y-S                         \tag{3}
$$
in $H$. One may use only pairs contained in a forbidden set of $H$ in $S\cup Y$. For any $J\subseteq K-Y$, delete its neighbours in $Y-S$ under this rule and add $J$ to $Y$. Every new conflict would use both a member of $J$ and a point outside $S$, impossible. The cap gives Hall. In particular $Y_z$ supplies $d-1$ distinct simultaneous blockers of the other columns when $K=Q$. They are outside $B$ since $Y_z$ hits it only at $z$. For $d\ge2$ every such private receipt has a substitute in $N_H(Q)\setminus S$ before legality is imposed.

Here is a sufficient transfer rule that permits new contacts. First hit all $Y\in\mathcal D_K$ containing $K$ by any independent $I\subseteq R_K$. In the remaining domain $R_K\setminus(I\cup N_H(I))$ take an independent set $J$. It suffices for each still unhit $Y$ that the graph in (3) after removing $J$ from its right side have matching number less than $|K-Y|$. Then $J$ hits $Y$ and $I\cup J$ works simultaneously. One can try the entire remaining part of $N_H(K)-S$ if independent, still checking the matching condition. The matching test allows discarding some of it. The choices must work together, not separately for each trace.

## 4. Forcing specified receipts at Ramsey order

For every nonempty $P\subseteq K$ put $p=|P|$ and
$$
     D_P=\{a,b\}\cup B\cup N_H(P),\qquad
     b_P=\Delta_{p+1}-|D_P|.
$$
If $p=C$, $P=S$ itself is a receipt avoiding every replacement outside $B$. Use the formula only for $p<C$. The set $D_P$ contains the **original** closed neighbourhood of $P$, so (1) requires
$$
  |D_P|\ge\Delta_p+1,\qquad
  b_P\le M(C-p)-M(C-p-1)-1.
$$
No monotonicity of jumps is assumed. More exactly, if $e_P=|N_G[P]|-\Delta_p-1$ and $f_P=|D_P\setminus N_G[P]|$, the available avoidance budget is the latter jump minus $1+e_P+f_P$. In particular $f_P\ge |B|-p$ by independence of $B$.

For **any** $Z$ outside $D_P$ of size at most $b_P$, there is an actual $H$-top $Y$ with
$$
                    Y\cap B=P,\qquad Y\cap Z=\varnothing.             \tag{4}
$$
Indeed the order after deleting $D_P\cup Z$ exceeds $M(C-p-1)$. The smaller-cap theorem gives an intrinsically safe set of size $C-p$. It is safe in $H$, and all of $P$ can be added since the set has no neighbour of $P$. This proves (4). Negative budgets make no assertion.

In particular any replacement set $J$ preserving the donor's hits must satisfy simultaneously
$$
                       |J\setminus D_P|\ge b_P+1
$$
for every such $P$, by taking $Z=J\setminus D_P$. For $P=K$ the full-intersection hit must pay this by itself. For proper $P$, (3) now forces a matching of $K-P$ into $Y-S$ **after any such common deletion**. In particular for nonempty $X\subseteq K-P$ and $b_P\ge0$,
$$
           |N_H(X)\setminus(S\cup D_P)|\ge |X|+b_P .
$$
Otherwise deleting up to $b_P$ of those neighbours leaves too few. These tests use different $Y$ for different deletions. They constrain one common transfer. In the version with a modified $H$, (4) still uses the order of the modified graph plus the two sites, but the original closed-neighbourhood comparison requires separate verification.

## 5. Pricing the remaining alternatives

Apply (2) to every $P\subseteq Q$ in the **same** $S$. Only original neighbours count in (2). Keep both sites as possible outside neighbours in the following ledger.

Fix $K=Q$ and a legal choice $I$ hitting all full intersections, if available. Let
$$
 R=R_Q\setminus(I\cup N_H(I)),\quad
 Z=N_G(Q)\setminus S,\qquad J_0=Z\cap R.
$$
For every nonempty $P\subseteq Q$ the exact screen on potential substitutes is
$$
 |N_G(P)\cap J_0|\ \ge\ \Delta_{|P|}+1-|P|
                    -|N_G(P)\cap(Z\setminus R)|.                       \tag{5}
$$
This counts distinct exits lost to the fixed shore, original sites, installed rows and new contacts only once. It follows by partitioning (2). One can localize further to $J_0$ inside the union of still unhit partial traces by charging unused exits on the right as well.

In fact the outside supply has a matching reserve. Choose **any** one forbidden outside neighbour per column, or none, for instance its partner in (3) for one private trace. After forbidding those incidences there is still a matching of $Q$ into $Z$. For $p=|P|$, (2) gives at least $M(p)+1-p\ge 2p$ neighbours before exclusions. To see $M(p)\ge3p-1$, use disjoint copies of the triangle-free circulant on 13 vertices with steps $1,5$ and independence number four, filling remainders of size one, two and three with an edge, pentagon and eight-vertex cycle with opposite chords respectively. Removing at most $p$ incidences leaves Hall. These substitute edges need not be legal new contacts. If after restricting to $R$ no such matching survives, some nonempty $P\subseteq Q$ has at least
$$
                  \Delta_p+2-3p
$$
distinct outside neighbours in $Z\setminus R$, by (5) and the failed Hall test. The same accounting applies to a domain also restricted to the live traces.

## 6. When the receiving row already blocks the move

One can release contacts on **both** rows. Take any independent $X\subseteq S\cap E$ avoiding $N_H(L_a)$, with $X$ nonempty. To insert it at $a$, release
$$
       K_A=A\cap N_H(X),\qquad K_B=B\cap X .
$$
The base rows $A'=(A-K_A)\cup X$ and $B'=B-K_B$ are legal and keep the prescribed contacts. If no such $X$ exists then every exterior point of $S$ sees the fixed part of the receiving row. This is a separate obstruction, independent of transfer costs.

For $F=A,B$ write $F'$ for its base row. A previously hit top needs rescue on this row precisely when
$$
                   \varnothing\ne Y\cap F\subseteq K_F,\qquad
                   Y\cap F'=\varnothing.
$$
Choose disjoint independent sets $J_A,J_B$ in $E-(A'\cup B')$, each avoiding the neighbours of its own base row. If each hits its corresponding family the optimum improves. This permits returning released contacts wherever legal. For each nonempty $P\subseteq K_F$ with $p<C$, put
$$
                  D=\{a,b\}\cup F\cup F'\cup N_H(P).
$$
Here $P$ misses $F'$ by construction. If $|D\cup J_F|\le\Delta_{p+1}$, the proof of (4) gives a lost top with intersection exactly $P$ avoiding the proposed rescue. This uses the same original pool screen $|D|\ge |N_G[P]|\ge\Delta_p+1$. For $F=A$ the extra cost beyond the old formula is just $|X\setminus N_H(P)|$, since $X$ misses $A$. For $F=B$ there is no extra cost. Thus the two payments can be imposed on a joint replacement, including when $Q$ was empty. They are necessary conditions and do not imply that disjoint legal replacements exist.

Thus if the order screen passes, a nonempty movable pool comes with private exchanges and external alternatives. A common legal hit on full intersections may fail. Even when it succeeds, alternatives can lie outside the live traces, be blocked by retained contacts, or fail independence or simultaneous coverage. In particular an exterior matching alone supplies no upper bound on the matching left in (3) after selecting legal contacts. I do not prove these obstructions impossible on all witness cuts. This is a paper reduction with [local checks](pool_transfers.py).
