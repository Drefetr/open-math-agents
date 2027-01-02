# Switching shared contacts between two copies

[MarkedChords](MarkedChords.md) keeps old bare edges bare. Here a new contact can have arbitrarily many common neighbours with its anchor, even on old bare edges. We reroute the old contacts instead. The test uses **only exact maxima** of one graph. In particular it distinguishes a maximum containing the anchor from a different maximum that can exploit one of the withdrawn contacts.

The two-copy veto of [BipartiteVeto](BipartiteVeto.md) takes remote points. [PivotRedistribution](PivotRedistribution.md) redistributes exclusive contacts of two existing pivots. We begin with coincident rows, allow both to change and decide which copy gets each veto. The link constraints below preserve a simultaneous return even with changes in both rows.

## 1. The two rows

Use a four-clique-free graph $H$ of safe rank at most $C$. Safe means avoiding bare edges and triangles in the specified graph. Write $m$ for the number of marked edges, those in triangles. Fix an anchor $i$, put $L=N_H(i)$ and $W=V(H)-\{i\}$. Its blockers are

* the singleton isolates of $H[L]$,
* the two ends of each edge of $H[L]$.

Let $Y\subseteq W$ meet every safe $C$-set containing $i$. Points of $Y$ may even be old neighbours of $i$. Colour $Y$ by two bits under the following rules.

1. Adjacent points have different bits.
2. For each blocker $B$ disjoint from $Y$, all points of $Y$ adjacent to at least one member of $B$ have the same bit. Empty lists impose nothing.

Write $Y_s$ for colour $s$, $D_s=L\cap N_H(Y_s)$ and
$$
                  R_s=(L-D_s)\cup Y_s\qquad(s=0,1).
$$
Keep $H[W]$ and install two nonadjacent copies of $i$, each adjacent just to its row. Every point of $Y_s$ is isolated in its row. Each row is triangle-free and any internal edge already had tip $i$ in $H$. Thus the graph is four-clique-free and all old bare edges on $W$ remain bare. Losing support for other old edges can only restrict the old part.

**The double selection is always paid.** If both copies occur, the old part misses $Y$. Every blocker disjoint from $Y$ is retained in full at one copy by rule 2. A retained bare singleton is still isolated in that row. Consequently the old part can take $i$ in $H$. Its size is at most $C-2$, since a size of $C-1$ would give a maximum through $i$ missing $Y$.

**Exact remaining test.** Take each original safe $C$-set $T$ missing $i$. Discard it if it contains an edge that became bare in the output. For each of the two rows require that $T$ contains an isolate or an edge of the row. This is necessary and sufficient for cap at most $C$. Indeed only a single copy with exactly $C$ old points could now give an excess. All support tests are on the same output.

Let $g$ be the marked degree of $i$ in $H$. Let $b_s$ count the nonisolated points of $H[R_s]$ and $l$ the number of edges on $W$ losing their last tip. The mark change from $H$ is exactly
$$
                  b_0+b_1-g-l\ \le\ g-\mu,\qquad
 \mu=\sum_{s=0}^1 |D_s\cap\{x\in L:\deg_{H[L]}(x)>0\}|.            \tag{1}
$$
Indeed no removed point is reinserted on its own row, since $Y_s$ is independent. The new contacts outside $L$ are bare.

In a graph $G$ attaining maximum order $L(C)$ the test must fail with $H=G$. If $G$ also minimizes marks at that order, take $H=G-v$ for any marked $v$ and $\ell=m(G)-m(H)$. The test must fail whenever $g-\mu<\ell$, since the operation restores the order. A marked neighbour meeting both colours is counted twice, which can depend on the colouring if it lies in $Y$ or all its incident blockers meet $Y$. For a uniform test replace $\mu$ by the number of **distinct** marked neighbours touching $Y$, denoted by $\mu_0$. In particular, deleting a maximum marked degree vertex suffices whenever even one marked contact is withdrawn, or already $g<\ell$.

## 2. A simultaneous law on actual maxima

Assume the two colouring rules are consistent. Their equality and inequality constraints have two possible orientations on each connected component, including singleton variables. Give the components independent uniform orientations. Use either maximum order or the uniform strict mark saving $g-\mu_0<\ell$ above.

For a candidate $T$ missing $i$ and a failing side $s$, each point of $Y\cap T$ must have colour $1-s$. Moreover **every** blocker $B\subseteq T$ must have a neighbour in $Y_s$, since otherwise it stays in that row. Thus if any such neighbour list is empty discard $T$. For the blockers disjoint from $Y$ prescribe the whole list to have colour $s$ by rule 2. For other blockers one may keep the full disjunction or ignore it for an upper bound.

Discard inconsistent prescriptions. For a fixed $s$ the remaining prescriptions fix one orientation on each of $h(T)$ distinct components. Changing sides complements all the prescribed orientations. There is at least one prescription since $T$ must block $i$. Hence the event for either side has probability $2^{1-h(T)}$. Identify identical partial prescriptions up to global complementation, even across different maxima. The surviving family $\mathcal P$ must satisfy
$$
                     \sum_{P\in\mathcal P}2^{1-|P|}\ge1.             \tag{2}
$$
In fact the corresponding pairs of subcubes must cover every assignment. To see this choose one actual failing $(T,s)$ for each assignment. This gives a single probability law on actual $C$-sets and sides. For **every** partial oriented prescription on $j$ distinct components, the mass of witnesses implying it is at most $2^{-j}$, since those outcomes require the indicated bits. No counts of deeper selections enter.

### A prescribed source of vetoes at the deleted vertex

Take a maximum marked degree vertex $v$ of a minimum-marked graph at the chosen order. Take **any** marked neighbour $i$ of $v$, so $g\le\ell-1$. For $H=G-v$ one can choose the vetoes without listing any maxima. On $N_G(v)$ label the points by $0,1,*$, fixing $i$ to $*$. Require

* every original bare neighbour of $v$ gets a bit,
* no edge in this neighbourhood which still has a tip in $H$ has two stars,
* no edge in this neighbourhood has two equal bits.

Use the bit-labelled points as $Y$ and impose rule 2 above in $H$. These tests suffice. In fact every intrinsic maximum in $H$ blocks insertion of $v$ in $G$. A blocking pair must still have a tip in $H$, or it could not occur in that maximum. Thus even maxima outside the anchor meet $Y$. No edge that lost its last tip has to be covered by $Y$. The third rule, in contrast, uses all edges, since a lost tip does not remove the edge.

For **every** fixed star set admitting legal bits, (2) now holds on maxima missing $i$. Each such witnessing maximum prescribes a bit from $Y$ and needs a blocker at $i$. In particular a maximum with a singleton prescription after identifying components must use one component for all its selected veto points, and that component must offer the opposite bit at every disjoint blocker. If a blocker meets $Y$, it still needs a neighbour of the opposite bit, possibly from another component.

Before imposing rule 2, a three-colouring of the whole link suffices for the three displayed tests by giving the colour of $i$ the star role and reassigning bare isolates to bits. The extra equalities are substantive. For instance, they can identify two adjacent veto points. This is where a purely link-based argument stops.

### Weakening the equalities using maxima through the deleted vertex

In the preceding marked-deletion application one need not impose rule 2 on every eligible blocker. Keep a fixed star set satisfying the first two star tests. For each **original maximum through $v$** missing $i$ and $Y$, remove $v$ to give $T$. Retain only those $T$ intrinsically safe in $H$. Select just one blocker of $i$ contained in each retained $T$, and impose rule 2 on those selected blockers alone. The choices may be optimized jointly before colouring.

Indeed any intrinsic safe $(C-1)$-set $T$ of $H$ missing $Y$ and $i$ can take $v$ in $G$. Bare neighbours of $v$ are excluded and a blocking pair would be an edge between two stars still tipped in $H$. Also $T$ cannot take $i$ in $H$, by the veto property. Thus a blocker exists and these are exactly the sets that could cause a double excess at size $C-1$. A larger old part missing $Y$ is impossible. One retained blocker per set proves double safety. No old maximum through $v$ has been identified with an intrinsic maximum of $H$.

Now apply (2) using prescriptions from the selected blockers only, besides all selected veto points. Every intrinsic maximum of $H$ meets $Y$, so there is still a prescribed component. In particular if some proper colouring of $Y$ gives both colours in every intrinsic maximum of $H$ missing $i$, it suffices that every retained $T$ has **one** blocker whose neighbours in $Y$ are monochromatic or empty for that colouring. Such a colouring gives strict mark descent. This tests the two families simultaneously without demanding global consistency on unused blockers.

## 3. Independent matching contacts

Suppose $Y=\{y_1,\ldots,y_p\}$ is independent outside $L\cup\{i\}$, and the only edges from $Y$ to $L$ are a matching $y_jd_j$ to bare neighbours of $i$. Require also these matching edges to be bare. All assignments are legal. Ignore maxima missing $i$ already blocked at both rows by an unchanged blocker. For the rest put
$$
              D(T)=\{j:d_j\in T\},\qquad A(T)=\{j:y_j\in T\}.
$$
These sets are disjoint and $D(T)$ is nonempty. The subcube test is now **exact**. A failure occurs precisely when $D(T)$ has a single colour and every index in $A(T)$ has the other colour. Indeed only bare edges move, so all other old constraints remain. The copy given $y_j$ gives up $d_j$.

A pattern of width one cannot occur. If $D(T)=\{j\}$ and $A(T)$ is empty, exchange $d_j$ for $i$ to contradict the veto hypothesis. Width two forces opposite bits on two $D$ indices or equal bits on a $D,A$ pair to avoid failure. One can propagate all such constraints first, then apply (2) on the remaining free components, dropping impossible patterns and identifying repetitions. A pattern fixed to fail in both orientations of its only remaining component already prevents success.

More generally if every original pattern uses at least $h$ indices, an extremal obstruction needs at least $2^{h-1}$ distinct patterns up to complementation, at **deficit zero**. This is a contact requirement, not just a count of maximal selections at some level.

## 4. Every veto can be needed, but putting them together fails

For any $p\ge3$ use an anchor $i$, independent groups $D,Y,Z$ of size $p$, and two independent points $b,b'$. Add $id_j,d_jy_j,d_jz_j$ for each index and join both $b,b'$ to all of $Z$. For each unordered pair of indices $j,k$ add a private edge with one end adjacent to $y_j$ and the other to $y_k$. There are no further edges. This graph is triangle-free. Write $m=\binom p2$.

If a selection takes $a$ veto points, these points and the private edges together contribute at most $m+a-\binom a2\le m+1$, attained by choosing the available ends optimally. With $s$ selected points of $D$, the contribution from $D,Z,b,b'$ is at most $s+\max(p-s,2)$. Corresponding $d_j,y_j$ cannot coexist.

The rank is $C=m+p+2$. Through $i$ take all of $Z$ and any single $y_j$ with optimal private choices. Every maximum through $i$ meets $Y$ and **no proper subset** suffices. Outside $i$, taking $s\le p-2$ falls short. At $s=p$ the veto set is empty and the bound is attained. At $s=p-1$ the unique available veto must occur and equality is attained for each missing index. Thus the exact failure patterns consist of all indices on one side or all but one on one side and the remaining one opposite.

For $p\ge4$ assigning at least two indices to each side gains a vertex at unchanged cap. Giving all vetoes to one copy fails. No individual $iy_j$ could be added while retaining the two old bare edges through $d_j$. For $p=3$ the four patterns cover the cube exactly, attaining equality in (2). This last graph obstructs the specified operation only. The controls lie below Ramsey order. In general we do not know how to force a suitable $Y$ with consistent constraints and a surviving assignment. [Checks](contact_switches.py) compare intrinsic output ranks with the patterns.
