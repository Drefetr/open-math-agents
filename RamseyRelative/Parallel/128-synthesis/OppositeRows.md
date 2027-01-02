# Spending the remaining order budget on both sides of a copy installation

The full copies of [MixedAnchorRows](MixedAnchorRows.md) admit two simultaneous extensions. One excludes the copies, the other excludes the original labels. The second can spend the loss from avoiding **all unused labels**, even when they have common neighbours with every full label. Overlap of the two row families can be allowed at a third, joint price. All three prices are computed in the same old graph.

## 1. Which copies may be kept?

Use a four-clique-free graph $H$ of safe rank at most $r$. Safety forbids bare edges and triangles. Fix independent labels $P$ and full labels $F\subseteq P$, with $U=P-F$. Add independent copies $Z=\{z_x:x\in F\}$ on the rows
$$
 D_x=N_H(x)\cup\{y\in P-\{x\}:N_H(x)\cap N_H(y)=\varnothing\}.
$$
One can enlarge $P$ independently of the number of copies. For safe $S$ in $H$ let $W(S)$ be the labels in $S\cap P$ sharing a neighbour with every other label of $S\cap P$. A singleton qualifies. Assume
$$
            |F\cap W(S)|\le 1+r-|S|\quad\text{for all safe }S.       \tag{1}
$$
This is exact for cap $r+1$ on the graph so far. Indeed retain each selected original and project selected copies whose labels are absent. The inserted labels are safe together by independence, copied contacts, and the fact that every new peer contact is bare. A repeated label shares a neighbour with every projected label distinct from it, since otherwise a bare peer contact to one of the repeated pair would have prevented selection. Conversely all the indicated repeats can be taken together with $S$. See [AnchorFibres §4](AnchorFibres.md). Row edges already have old tips and no row contains a triangle, so the graph is four-clique-free and old safety is unchanged.

For $B\subseteq V(H)$ write
$$
 f(B)=r-\max\{|S|:S\text{ safe in }H,\ S\cap B=\varnothing\}.
$$
Keep all tips in $B$ when taking this maximum.

## 2. Two families, three exact prices

Choose any two finite lists, with repetitions allowed.

* Left entries are independent sets $I_i$ in $H$ disjoint from every $D_x$. A new left point sees $Z\cup I_i$.
* Right entries are independent sets $J_j$ outside $P$ anticomplete to $P$. A new right point sees $P\cup J_j$.

Keep both sides independent. Join opposite points exactly when $I_i\cap(P\cup J_j)=\varnothing$. All added edges are bare. Indeed the two displayed neighbourhoods are independent and adjacent points have disjoint neighbourhoods there. Thus no old support changes.

For selected index sets $A,B$ write $I_A,J_B$ for their respective unions. Under (1) the necessary and sufficient conditions for cap $r+1$ are
$$
\begin{aligned}
 |A| &\le 1+f(I_A),\\
 |B| &\le 1+f(U\cup J_B),\\
 |A|+|B| &\le 1+f(P\cup I_A\cup J_B)
       &&\text{if } I_i\cap(P\cup J_j)\ne\varnothing
                    \text{ for every }(i,j)\in A\times B .
\end{aligned}                                                        \tag{2}
$$
Use nonempty families in each applicable line.

With only left points selected no copy can occur. With only right points selected no original label occurs, and all selected copies project injectively to their labels. Conversely **every** old safe set avoiding $U\cup J_B$ is attainable at its full size in that case. Replace every selected member of $F$ by its copy. No peer remains and no two copies interact. With both sides represented neither originals in $P$ nor copies are available. All remaining selections are exactly the old ones avoiding the displayed union. This proves (2), including necessity. It also permits combining the two families with different witnesses for each sublist.

In particular one empty entry on each side always fits. This restores the anchor and its neighbour even when the full rows overlap. For example the sufficient geometric choice that the full labels have pairwise disjoint neighbourhoods makes (1) automatic for every $P$.

## 3. Closed formula for two repeated rows

Choose one eligible $I$ and one eligible $J$. The maximum combined number of new points on the two rows, allowing either multiplicity zero, is
$$
 2+f(I)+f(U\cup J)
$$
when $I\cap(P\cup J)=\varnothing$. Otherwise it is
$$
 \min\{2+f(I)+f(U\cup J),\ 1+f(P\cup I\cup J)\}.                  \tag{3}
$$
Indeed only the largest multiplicities matter in (2), and the second bound in (3) is at least each individual allowance by monotonicity. Fill one allowance and then the remaining budget on the other.

If $L(c)$ denotes maximum four-clique-free order at safe cap $c$, put
$$
                    s=L(r+1)-|H|-|F|-2.
$$
Then $s\ge0$. For disjoint opposite neighbourhoods we obtain
$$
                 f(I)+f(U\cup J)\le s.                            \tag{4}
$$
For intersecting ones either (4) holds or **one** old safe set of size at least $r-s-1$ avoids $P\cup I\cup J$. In particular at $s=0$ every eligible right row can be avoided together with all unused labels by an old maximum, by taking the left row empty. For (4) the two maxima defining the losses can be different.

In one maximum-order first failure $G$ of cap $C$ take $H=G-N_G[v]$ and $r=C-1$. Then
$$
                          s=\deg_G(v)-1-|F|.
$$
Thus for every $F$ passing (1) one can spend precisely this residual budget before gaining order. The witness deficits in (4) are bounded in **sum** by this residual quantity. For a smaller-cap remainder with $r+1<C$ use $L(r+1)=M(r+1)$ by comparison at smaller caps. No jump monotonicity or edge tie is needed.

## 4. Prescribed vertices, including triangle links

The result extends unchanged to **safe** $I_i,J_j$ with the same disjointness and anticompleteness rules if each avoidance test on these rows is changed to a separate compatibility test. A selection must miss the isolates of each tested row and contain no edge internal to that row. Still require literal avoidance of $U$ or $P$ where specified. Do not merge rows before computing isolates. Each internal row edge already has a tip, the row has no triangle and the opposite contacts remain bare. No other new triangle is possible. The projection in Section 2 adds back only labels of $F$, all outside the tested right rows. This proves the extension.

In particular choose vertices $x,y$ outside $P$ with $N_H(x)$ disjoint from every $D_i$, $N_H(y)$ outside and anticomplete to $P$, and $N_H(x)$ disjoint from $P\cup N_H(y)$. Then
$$
 (r-\max_{S\ni x}|S|)+(r-\max_{S\ni y,\ S\cap U=\varnothing}|S|)\le s,     \tag{5}
$$
over safe selections in $H$. Indeed compatibility with a whole neighbourhood means its vertex can be included, since precisely the bare neighbours and the selected link edges block it. The second insertion avoids $U$. Apply (4) with these two neighbourhoods. Thus large conditional deficits at separated vertices compete for the same remaining order even when neither link is independent.

## 5. A linear separation even with no unused labels

Take $H$ to consist of $m\ge2$ disjoint edges and a disjoint $K_{2h,h}$, $h\ge2$. Let $F=P$ consist of one endpoint per edge, so (1) holds and $r=m+2h$. Both types of extra row are confined to the complete bipartite component. On the left the copy rows together cover every matching endpoint. On the right this follows from avoidance of $P$ and its neighbours.

Split the large shore into disjoint halves $I,J$. Each has loss $h$. The two families together install $2h+2$ points by (4)'s construction. With only one family allowed nonempty contacts and the other restricted to empty rows, at most $h+3$ points fit, even with arbitrary choices of independent rows. Indeed each nonempty row lies on just one shore. All large-shore entries together have allowance at most $h+1$, by testing their union and retaining the small shore. Small-shore and empty entries together have allowance at most one by retaining the large shore. The other family contributes at most one. With $I=J$ the joint price instead limits the two repeated rows to $h+1$ in total, so adding the separate allowances without checking the contacts is invalid.

This separates the row policies on a fixed opening below Ramsey order. It does not preclude cheaper reductions on that graph. The remaining question is whether a maximum-order failure must provide full labels passing (1) with sufficiently profitable opposite rows. [Finite checks](opposite_rows.py) compare (2) against intrinsic rank.
