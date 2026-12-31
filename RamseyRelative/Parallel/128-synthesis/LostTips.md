# Paying for lost triangle supports and refunding exterior deletions

A deletion can pay even when **every** change of multiplicities with frozen conflicts fails, including fractional changes. We give an exact formula, a matching obstruction using the neighbourhood of a deleted tip, and a connected family separating this gain from both the frozen optimum and the rank change on the tested initial deletion.

## 1. The exact price on the original selections

Let $G$ be four-clique-free with intrinsic safe rank $C$, avoiding bare edges and triangles. Delete $Y$ and write $H=G-Y$. Give every remaining vertex $i$ a nonnegative integral request $h_i$ for extra independent copies. Write $h(B)=\sum_{i\in B}h_i$, $b=h(V(H))$. Use complete adjacency along surviving edges. Define
$$
 F_Y=\{uv\in E(H):\ \varnothing\ne N_G(u)\cap N_G(v)\subseteq Y\}.
$$
For a graph $J$ on survivors write $\tau_w(J)$ for minimum vertex cover weight at $w_i=1+h_i$. Then the exact output rank is
$$
 \boxed{\max_{T}\ \big[|T|-|T\cap Y|+h(T-Y)-\tau_w(F_Y[T-Y])\big]}       \tag{1}
$$
over inclusion-maximal original safe sets $T$. Indeed the only new forbidden sets on $T-Y$ are the indicated pairs. Independent subsets of those pairs lift with their full weight because all surviving classes are positive. Every output selection projects into one of the original $T$. This is the weighted version of the [deletion completion test](CoupledTraces.md#1-exact-completion-after-a-deletion).

At order $n=L(C)$ any $b>|Y|$ forces a row of (1) above $C$. In particular the obstruction to a proposed gain involves a **minimum weighted cover in a single row**. Counting lost tips or lost edges can overestimate this charge. Even an edge's cheaper endpoint can depend on which vertices receive copies.

## 2. A common restoration at one deleted tip

More generally take **any originally safe** $W\subseteq V(H)$ and put all requesting labels in $W$. One important choice is $N_G(y)-Y$ for $y\in Y$. Write $F=F_Y[W]$. Work with the maximal intrinsically safe sets $S$ of $H$ and put
$$
 A=S\cap W,\qquad d=C-|S|,\qquad U=N_F(A).
$$
Then $A$ is independent in $F$ and $U\subseteq W-S$. We use only active rows $h(A)>d$. All of $U$ can be added to $A$ in the original graph. In particular the requesting labels need not be removed to finance this restoration.

For an exterior payment $Z\subseteq V(H)-W$, list all **original** conflicts in $(S-Z)\cup U$. Each contains a point of $U$ by safety of $S$ and a point of $(S-W)-Z$ by safety of $W$. Project each onto any pair of those two types. Let $\nu_S$ be the maximum matching size of the resulting bipartite graph. Then
$$
             d+|S\cap Z|\ \ge\ |U|-\nu_S.                             \tag{2}
$$
Indeed delete a minimum cover of the projected pairs and use the resulting originally safe set of order $|S|-|S\cap Z|+|U|-\nu_S$. This proves (2) for every projection. One may minimize over projections separately in each row. In fact the minimum is exactly the smallest deletion hitting the listed conflicts, since any hitting point can be chosen in its projection.

The right endpoints are genuine exterior blockers. For $W=N_G(y)-Y$ they lie outside the original closed neighbourhood of $y$. If $u\in U$ is joined in $F$ to a selected $i$, every such blocker adjacent to $u$ is also nonadjacent to $i$, since all tips of $iu$ were deleted. This applies simultaneously to all selected owners of $u$. When the original conflict has two vertices in $S-Z$, their edge also has an actual surviving tip in $H$ by intrinsic safety of $S$.

## 3. A recovery or a common exterior matching

Fix $0\le s\le |Z|$. In every active row it suffices that **either** of the following hold:
$$
 |S\cap Z|\ge h(A)-d+s,\qquad\text{or}\qquad
 \nu_S\le |U|-h(A)-s .                                                 \tag{3}
$$
Use any one projection witnessing the second inequality. By (2) it implies the first. Delete $Y$ permanently and delete all but **any** $s$ vertices of $Z$, then perform the copies. By extending a projected selection to a maximal $S$ of $H$, the [refund argument](FullStarts.md#2-many-hits-pay-for-a-smaller-deletion) gives cap at most $C$ and order
$$
                        n+b-|Y|-|Z|+s .                               \tag{4}
$$
Restoring members of $Y$ at this step is not justified. They could put the supports back.

Consequently if $b>|Y|+|Z|-s$ at maximum order, one active $S$ simultaneously has $d+|S\cap Z|<h(A)+s$ and at least
$$
                \max(0,|N_F(A)|-h(A)-s+1)
$$
disjoint exterior contacts for **every** projection. There is a stronger form when $b>|Y|+|Z|$. Use maximal intrinsic selections of $H-Z$ from the outset. One of them is active by applying the copies there. On that same selection (2) with the paid vertices absent gives at least $|N_F(A)|-h(A)+1$ contacts. The tips supporting internal selected edges can now avoid $Z$ too.

For example with unit requests supported on $B\subseteq W$ of size $|Y|+1$, if $|N_F(A)|\ge |A\cap B|$ on every active row and no exterior contact is possible, deletion and copying gain a vertex. These tests allow arbitrary sizes of both $Y$ and $W$. They do not assume that different activations coexist.

## 4. An unconditional test at every deleted class union

At maximum order further maximize the sum of squared sizes of identical-open-neighbourhood classes as in [ClassLoads](ClassLoads.md). Use one such graph throughout. Let $Y$ be any nonempty union of whole classes, $k=|Y|$, and let $i$ be **any** surviving vertex. Then some intrinsic maximal $S$ in $H$ through $i$ has deficit at most $k-1$.

Indeed otherwise $k$ copies at $i$ would fit at unchanged order. The lost squares are at most $k^2$, whereas augmenting the surviving class of size $w_i$ adds $2kw_i+k^2$. Any new mergers only help. This proves the strict bound even when $i$ is in a smaller class than every removed class. More generally any allocation $h$ totalling $k$ with
$$
        \sum_{j\ {\rm surviving}}(2w_j h_j+h_j^2)>
        \sum_{j\ {\rm deleted}}w_j^2
$$
forces an active row, using class indices and total increments here. The row is intrinsic after deleting the entire union. The same argument applies to total increments above $k$ without a square condition.

**Common exterior contacts for a prescribed survivor.** For the same $i,Y,S$ and each $y\in Y\cap N_G(i)$ put
$$
        U_y=N_{F_Y}(i)\cap N_G(y).
$$
All of $U_y$ lie outside $S$. Apply (2) with $W=N_G(y)-Y$, using just $U_y$ in place of $U$ (its proof works for any subset). For every projection at least $|U_y|-k+1$ points match into $S$ outside **both** closed neighbourhoods of $i,y$. The same $S$ works for all these tests, although the matchings may differ. In particular if $k=1$, every new bare neighbour of $i$ is matched in one actual maximum. If $Y$ is a single class then all $U_y$ coincide with $N_{F_Y}(i)$.

In fact $N_{F_Y}(i)$ is independent, since adjacent members would still support one another's edges to $i$. Thus each conflict in the last test has a unique endpoint in $U_y$. The matching bound holds after projecting **every** such conflict to an arbitrary available exterior endpoint. A blocker with a second selected endpoint does not require that second endpoint to be disjoint across the matching.

## 5. A separation even against all frozen fractional changes

Take integers $k>0$, $0<u<k/2$, $s_0=k+u$. Start with a complete tripartite core of red, blue and green parts each of size $3k$. Choose $Y$ of size $k$ in red, $P$ of size $s_0$ in green and $Q$ of size $s_0$ in blue. Add two disjoint triangles with one vertex of each colour. Join the blue vertex $b_1$ of the first to $Y\cup P$, and the green vertex $b_2$ of the second to $Y\cup Q$. These are all further edges.

The graph is connected and properly three-coloured. All edges are marked. Disjoint triangles partition it, so its cap is at most $C=6k+4$. Each union of two colours attains that cap. Giving each of these three selections mass one half gives unit loads. Thus any nonnegative class weights satisfying the frozen cap constraints have total at most $3C/2=n$, even if fractional and allowed to vanish. This bound applies also when treating individual vertices as the coordinates.

Delete $Y$. The only newly bare edges are $b_1P$ and $b_2Q$, since their exact tip set was $Y$ and all other marked pairs retain a tip. The rank is still $C$, attained by the blue and green core and two points of each added triangle avoiding $b_1,b_2$. In fact deleting a proper subset of $Y$ changes no supports at all in the sense of (1), so no choice of copies after such a deletion gains order.

Request $s_0$ extra copies of each $b_i$. At the tip neighbourhood $W$ of Section 2 we have both nonred parts and $b_1,b_2$. Use as $Z$ the $2k$ remaining reds. Conditional on exactly $j$ of $b_1,b_2$ and exactly $z$ remaining reds in a selection, the upper bounds below follow by taking at most two core colours and omitting the forced parts of $P,Q$:
$$
\begin{array}{c|ccc}
 &j=0&j=1&j=2\\ \hline
 z=0 &6k&6k-s_0&6k-2s_0\\
 z>0 &3k+z&3k+z&3k-s_0+z
\end{array}
$$
These are exact unweighted core sizes. Both added triangles can supply two points each with the prescribed choices. Active rows require $j>0$ and $z>0$, and for either $j$ their excess $js_0-d$ is at most $z-(2k-u)$. Thus (3) holds with refund $s=2k-u$. The minimum additional exterior deletion among the reds is exactly $u$, since retaining more than $2k-u$ reds gives an excess at $j=1$. In the matching description $U$ consists of the forced anchors. After clearing $Z$ from the selection they can all return in $G$, since only the two nonred core colours remain selected and the tips $Y$ of the anchor contacts are absent from the selection. This restoration checks original safety only.

Paying all of $Z$ would lose $k-2u$ vertices. Refunding leaves the original cap and gains
$$
                         2s_0-k-u=k+u .
$$
**Exact optimum for red deletions and the two receivers.** If any point of $Y$ survives, every surviving edge stays marked, and the frozen bound applies. Otherwise write $R$ for the total number of deleted reds, $k\le R\le3k$. If $R<3k$, both single-receiver tests impose $h_i\le\min(s_0,R)$ by the table, taking all surviving reds or none. These conditions suffice since $h_1+h_2\le\min(2s_0,R+s_0)$. The optimal gain is
$$
                    2\min(s_0,R)-R .
$$
This already gives $k$ at $R=k$ by copying each receiver $k$ times. It peaks at $R=s_0$ with gain $s_0$. At $R=3k$ all blue-green core edges become bare. Taking just one nonred part gives the exact constraints $h_i\le3k$ and $h_1+h_2\le3k+s_0$, so the optimal gain is again $s_0$. Thus the overall optimum in this domain is $s_0$, and copying only one receiver never gives positive gain. The two receivers share the bill. The final endpoint illustrates why additional physical deletion can help more than its frozen charge.

This family separates the mechanisms below Ramsey order. It has linear order in the cap and no assertion is made about resistance to other deletions. The universal issue is finding a cheap payment or excluding the simultaneous exterior matching in an actual first failure.

[Checks](lost_tips.py) compare (1) with intrinsic output ranks, verify (2) against projections, and check the parametric construction by elimination of the colour classes.
