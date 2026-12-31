# Growing the veto lists in one erasure witness

**Result.** Start at a marked edge with three independent sets that every excess witness meets. A successful step adds **two** such sets, without using up the old ones. The step is a list colouring with two unrestricted colours. With only one unrestricted colour it proves descent. Section 3 gives the obstruction at arbitrary distances, including a simultaneous matching for a pool. Section 4 gives a closed formula for separated centres.

This is a conditional structural theorem at symbolic cap. No existence of a successful first step is assumed.

## 1. The invariant

Use [one minimum-marked first failure](StructuralGuide.md), of order $M(C)+1$ and safe rank $C$, where $M(c)=R(3,c+1)-1$. A safe set avoids triangles and edges in no triangle. Erase a marked edge $uv$, giving $H$. Begin as in [ThreeVetoes](ThreeVetoes.md) with guards
$$
               A_1=\{u\},\quad A_2=\{v\},\quad A_3=N_G(u)\cap N_G(v).
$$
The last set is independent by four-clique exclusion. Maintain $g$ nonempty guards and $g$ lists $R_j$, initially empty. All $2g$ sets are pairwise disjoint and individually independent in $H$. Add between each $A_j,R_j$ all missing pairs with no common neighbour in **the original $H$**.

No new triangle occurs. A triangle using one addition fails the common-neighbour test, and two incident additions have their other endpoints in one independent set. Thus the output has fewer marks than $G$, and admits a safe $(C+1)$-set $W$. Every such $W$ is safe in $H$ and contains an original triangle through $uv$, since all other original forbidden sets persist. Hence it meets the first three guards and $T=W-v$ is an original maximum.

Maintain the invariant that **every** such $W$ meets every guard and avoids every list. For a fresh point $x$ outside the used sets, define its available indices by
$$
 D(x)=\{j:N_H(x)\cap N_H(a)=\varnothing\ \text{for all }a\in A_j,
                   \quad N_H(x)\cap R_j=\varnothing\}.
$$
Assigning independent batches to available indices keeps the invariant for old guards and lists. The output only gains bare edges, so each new witness was an old witness. Each new list point is bare-adjacent to every member of its guard, hence excluded. Existing bare contacts are allowed.

## 2. The two-colour extension

Choose $i$ with closed $G$-neighbourhood fresh. Write $B_i$ for its bare neighbours and $L_i$ for the graph on its marked neighbours. Pick $a\in D(i)$ and put $i$ on list $a$. Give every neighbour $x$ the palette $D(x)-\{a\}$. Bare neighbours must receive a palette index. For a proper colouring of $L_i$ also allow two unrestricted colours.

Append the indexed classes to their lists. Bare neighbours are isolated in the neighbourhood, so this is legal. Every witness omits $i$ and $B_i$. Since $T+i$ is unsafe in $G$, $T$ contains a link edge. Both endpoints must have unrestricted colours, necessarily different. Thus both unrestricted classes are nonempty and each is met by every witness. Make these classes new guards with empty lists. They are fresh, independent and disjoint, so the invariant holds with
$$
                            g'=g+2.                                  \tag{1}
$$
With just one unrestricted colour there can be no such edge, giving strict mark descent. The same contradiction applies if the two unrestricted classes are anticomplete. After any sequence, **one final witness** contains a selected edge for every step and the original triangle. In particular $g\le C+1$. The construction never chooses guards by inspecting a provisional witness.

## 3. What stops the process locally?

Take a longest sequence. For every fresh closed neighbourhood, either $D(i)$ is empty, or for **each** $a\in D(i)$ one of the following holds.

* Some bare neighbour has $D(x)\subseteq\{a\}$.
* There is a nonempty induced subgraph $K$ of $L_i$ satisfying
  $$
            \deg_K(x)\ge 2+|D(x)-\{a\}| \qquad(x\in K).               \tag{2}
  $$
  In fact $K$ can be taken vertex-minimal insoluble for those very palettes with the two unrestricted colours.

Indeed a colouring after deleting $x$ would extend if fewer colours were blocked by its neighbours. In (2) at least $g+1-\deg_K(x)$ indices other than $a$ are unavailable at $x$. Each requires an actual edge to an old list or a two-step walk to its guard in $H$. The walks can share internal points. This description requires no separation.

### Simultaneous version before or after stopping

Let $I$ be independent with $I\cup U$ fresh, $U=N_G(I)$. Use disjoint independent batches $P_1,\ldots,P_g$ covering $I$ and some of $U$. Partition the remainder of $U$ into $X$ and white points. White points contain no bare neighbour of any $i\in I$ and no whole link edge at any such $i$. For **every** permutation $\pi$ define
$$
 E_\pi=\bigcup_j\{x\in P_j:\pi(j)\notin D(x)\}.
$$
Then
$$
 |I|\le |X|+\min_\pi |E_\pi|
 \le |X|+\frac1g\sum_{x\in\bigcup_j P_j}(g-|D(x)|).                 \tag{3}
$$
The minimum is a linear assignment cost with entry $|\{x\in P_j:k\notin D(x)\}|$ in row $j$, column $k$. The second bound averages over permutations.

For the first bound install the available part of each batch at $\pi(j)$ and take a final $T$. Match $I\cap T$ to themselves, necessarily in $E_\pi$. For each $i\in I-T$ use as candidates the points of $T\cap(X\cup E_\pi)\cap U$ in actual blocking bare singletons or selected link edges at $i$. Every blocker meets these points by whiteness and the exclusions. For any subset of missing labels, removing the union of their candidates allows the whole subset to return to $T$ by independence. Maximal cardinality proves Hall, with images disjoint from the self matches. This proves (3) with all charges selected simultaneously for the given permutation.

## 4. Separated centres and Ramsey order

Take centres $i_1,\ldots,i_s$ at pairwise distance at least five in $G$ and at distance at least five from both endpoints. Write $h_j=\chi(L_{i_j})$, with empty link assigned zero. Then
$$
 \boxed{\quad h_t\ge 2t+2\quad\text{whenever }h_j\le 2j+2
                                \text{ for all }j<t.\quad}          \tag{4}
$$
All indices are available throughout the next closed neighbourhood, since earlier used points are within one step of earlier centres or endpoints. Before step $t$ there are $2t+1$ guards. Reserve one for the centre, put bare neighbours on any other list, and use the remaining $2t$ indices plus the unrestricted colours on the link. A value below $2t+2$ gives descent by the one-colour test. Equality permits extension. This proves (4) by induction. In particular two such separated links cannot both be four-colourable.

## 5. One cap for the entire sequence

The links share **one** order budget. Define
$$
 r(n)=\min\{a:M(a)\ge n\},\qquad
 b_1=1,\qquad b_k=b_{k-1}+\max\{k-1,r(b_{k-1}+k-1)\}\quad(k\ge2).
$$
Every triangle-free graph of chromatic number at least $k$ has order at least $b_k$. Indeed a maximum-degree vertex has degree at least $k-1$ by greedy colouring. Its neighbourhood is independent, so removing it (the neighbourhood) leaves chromatic number at least $k-1$. Hence the order is at least $b_{k-1}+k-1$. Ramsey now guarantees an independent set of size $r(b_{k-1}+k-1)$. Removing that set gives the other bound by the same induction.

Choose $w$ of larger degree among $u,v$. For any separated sequence as above,
$$
 \boxed{\quad \deg_G(w)+\sum_{j=1}^s \deg_G(i_j)\le C.\quad}        \tag{5}
$$
Indeed the open neighbourhoods are disjoint and pairwise anticomplete. Each is originally safe since it is triangle-free by four-clique exclusion and every internal edge has its centre as a tip. Their union is therefore safe in $G$. Distance four suffices for (5) alone.

If the first $s-1$ steps are successful, (4) and (5) give
$$
 \deg_G(w)+\sum_{j=1}^s \bigl(|B_{i_j}|+b_{2j+2}\bigr)\le C.
$$
This includes the next centre even if its link is too chromatic to proceed. Already $b_k\ge 1+\binom{k}{2}$ gives the explicit charge
$$
 \deg_G(w)+\sum_{j=1}^s |B_{i_j}|+
                 \frac{s(4s^2+15s+23)}6\le C.
$$
Thus the number of separated steps is $O(C^{1/3})$. This is an upper bound on how long growth can continue in a first failure.

The gap remains even before any growth. A distant cone with link chromatic number exceeding the available two-colour extension budget cannot start this step. Locally the centre itself may have no available index. Neither the order bound nor (3) yet rules out those obstructions in a first failure. [Local checks](growing_vetoes.py) test the witness invariant, the cost and the obstruction on controls below first-failure order. These are paper proofs.
