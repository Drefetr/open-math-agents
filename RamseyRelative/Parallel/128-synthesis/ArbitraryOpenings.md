# Arbitrary openings across a separator

**Main result.** A separator in a minimum-marked first failure has a weighted bound on how many pieces can be essential. Each piece must exhibit an actual excess after its removal, with a specified trace on the separator. Traces contained in one another compete for the same losses. This gives the permutation inequality (4) and an affordable deletion when it fails. In particular a first failure has no cut vertex.

On the same separator, arbitrary simultaneous openings admit an exact test by adding vectors of losses. A matching on boundary states gives a sufficient repair at any marked pivot, with a necessary shortage condition at every pivot if all repairs fail. The number of maximum sets in the pieces is unrestricted. The two tests do not yet give a universal dichotomy.

This continues [the separator formula](Selection.md#3-the-graph-separator-and-paid-sites), [simultaneous ownership](SimultaneousOwnership.md) and [whole-vertex openings](DistanceTwo.md). No local contact budget or fixed number of demands is used.

## 1. How much each piece has to cost

Let $G$ be a finite simple $K_4$-free minimum-marked first failure of least failing cap $C$ and order $M(C)+1$. A safe set contains no bare edge and no triangle. Write $S$ for the maximum safe size, $M(c)=R(3,c+1)-1$, $M(0)=0$, and $\Delta_d=M(C)-M(C-d)$. We use the smaller-cap comparison and superadditivity of $M$ by disjoint union. A set safe in an induced graph stays safe in the ambient graph, since deleting vertices cannot create a triangle witness for an edge.

Take a separator $Z$ of size $z$, with nonempty pieces $V_1,\ldots,V_k$, $k\ge2$. For §§1–3 it suffices that no original forbidden set (bare edge or triangle) meets two pieces. For §4 use a graph separator, so there are no edges between pieces. For each safe $B\subseteq Z$ put
$$
r_i(B)=\max\{|T|:T\subseteq V_i,\ B\cup T\text{ safe in }G\},
\quad a_i=r_i(\varnothing),\quad l_i(B)=a_i-r_i(B).
$$
These are ambient numbers. Each $a_i\ge1$, and the losses are nonnegative and increasing under inclusion. Combining actual optimizing sets in disjoint pieces gives
$$
D=C-\sum_i a_i\ge0,\qquad \sum_i l_i(B)\ge |B|-D.                 \tag{1}
$$
In particular $a_i<C$ and $n_i=|V_i|\le M(a_i)$.

For each piece compute the **intrinsic** cap after removing it, and define
$$
e_i=S(G-V_i)-(C-a_i),\qquad
u_i=a_i-\max\{d:0\le d\le a_i,\ \Delta_d<n_i\}.
$$
The maximum exists and is below $a_i$, since $\Delta_{a_i}\ge M(a_i)\ge n_i$. Necessarily
$$
1\le u_i\le e_i\le a_i.                                      \tag{2}
$$
Indeed, if $e_i<u_i$, deletion drops the cap by at least $u'=a_i-u_i+1>0$ at price $n_i\le\Delta_{u'}$. This is a paid step. In particular the elementary test $S(G-V_i)\le C-a_i$ already suffices for payment. No estimate of an unproved Ramsey increment is needed for that version.

Choose a maximum set of $G-V_i$ and let $B_i$ be its trace on $Z$. The set remains safe in $G$, so counting it piece by piece gives
$$
\sum_{j\ne i}l_j(B_i)\le |B_i|-D-e_i,\qquad l_i(B_i)\ge e_i.
$$
The second assertion uses (1). The sets for different $i$ need not extend simultaneously. All the losses are evaluated on the one original graph. Monotonicity gives the stronger joint constraint
$$
\boxed{\sum_{j:B_j\subseteq B_i}e_j\le |B_i|-D.}             \tag{3}
$$
Repeated traces count with their full multiplicity. These inequalities apply to any choices of maximizing sets and any grouping of the separated pieces into at least two nonempty parts.

## 2. A weighted separator theorem

For $z>0$ every such choice satisfies
$$
\boxed{\sum_i\frac{e_i}{(|B_i|-D)\binom z{|B_i|}}\le1.}     \tag{4}
$$
To prove it, group equal traces with weight $w(B)=\sum_{i:B_i=B}e_i$. Expose a uniformly random permutation of $Z$ and its chain of prefixes. Count $w(B)/(|B|-D)$ for each positive-weight prefix. Its expected total is the left side of (4).

Condition on the largest positive-weight prefix being a specified set $B$ of size $r$. This condition only restricts the order after reaching $B$ and the set of its first $r$ elements. The order inside $B$ is still uniform. A proper positive-weight subset $A$ is nonempty and occurs with conditional probability $1/\binom r{|A|}\le1/r$. Its divisor $|A|-D$ is at least one. Thus by (3) the conditional expectation is at most
$$
\frac{w(B)}{r-D}+\frac{r-D-w(B)}r\le1.
$$
The contribution is zero if there is no such prefix. This proves (4), including the singleton case.

Let $m$ be the largest size of an ambient safe subset of $Z$. Taking an empty maximum as zero, one obtains
$$
k\le\sum_i u_i\le \max_{D<r\le m}(r-D)\binom zr.             \tag{5}
$$
A violation means at least one of the actual deletions in §1 pays. For $z=0$ or $m\le D$ there can be no trace with positive excess. For $z=1$ the right side is at most one. Thus the graph is connected with no cut vertex. The same bound applies to a cut in the forbidden-set system.

There is a stronger localized test. For each $i$ enumerate the safe $B$ satisfying $|B|-D-\sum_{j\ne i}l_j(B)\ge u_i$. If this list is empty, deletion of $V_i$ pays. Otherwise replace the denominator in (4) for $i$ by its **largest** value over that list and the numerator by $u_i$. A sum above one certifies that some deletion pays. This uses only the original ambient table and valid prices. One may use any lower bound on $u_i$, including one.

## 3. What the count cannot decide

For integers $z>r\ge3$, take an independent boundary of size $z$. For every $r$-subset $A$ make one separate piece. Start with $r$ terminals indexed by $A$, join each terminal to its own boundary point, and put a fresh path of length three between each pair of terminals. There are no direct terminal edges. Write $m_0=\binom r2$. The graph is triangle-free. Optionally attach a triangle by a single bridge from one of its vertices to one terminal in one piece, counting the triangle in that piece. This supplies marks and changes that piece's profile by the constant two, since the other two triangle vertices are always usable.

With $t$ available terminals chosen, the largest internal contribution including those terminals is
$$
m_0+t-\binom t2.
$$
Each path gives one internal vertex unless both terminals are taken. Thus $a_i=m_0+1$ before the optional constant and the loss is exactly one when $A\subseteq B$, zero otherwise. With $b=|B|$ the net boundary gain is $b-\binom br$ (zero binomial below $r$). Its maximum is $r-1$, reached at $r-1$ and $r$. Set $C=S(G)$, so $D=r-1$. Removing one piece does not alter marks in any other piece. It increases the optimal net boundary gain to $r$, witnessed by its own $A$. Hence $e_i=1$ and equality holds in (4).

This is a parametric obstruction to improving the permutation bound from essential traces alone. It cannot be a first failure. A path interior vertex has closed neighbourhood of size three. Deleting it and its neighbours permits that vertex to return, so the drop is at least one. For these caps the [four-point step](../111-synthesis/Bridge.md) pays the price. In the optional marked version the attached triangle also permits direct sign descent. This example addresses the counting mechanism only.

## 4. Exact simultaneous repair across the same separator

Now use a graph separator. Open any nonempty $P\subseteq Z$ containing a marked endpoint. Any chosen opening can be included in such a boundary, allowing a single residual piece in this section. Put $H=G-P$, $W=Z-P$. **Recompute** witnesses in $H$. Install a triangle-free graph $F$ on $P$. A legal choice assigns to each site $p$ an independent row $I_p$ in $H$, with disjoint rows across edges of $F$. This makes all new edges bare and leaves the intrinsic statuses in $H$ unchanged.

First fix the parts $J_p=I_p\cap W$ obeying those conditions. For piece $i$ choose a tuple $L_{ip}\subseteq V_i$ of independent rows avoiding neighbours of $J_p$, disjoint across edges of $F$. For $B\subseteq W$ safe in $H$ let $r_i^H(B)$ be the conditional maximum in $V_i$ with $B$, evaluated in $H$. For each independent $A\subseteq P$ with $B\cap\bigcup_{p\in A}J_p=\varnothing$ record the loss
$$
d_i(A,B)=r_i^H(B)-\max\{|T|:T\subseteq V_i-\bigcup_{p\in A}L_{ip},\ B+T\text{ safe in }H\}.
$$
Here and below $+$ on sets denotes union. Witnesses stay in $H$ when contacts are excluded from the selection. Keep the entire vector from one tuple. A repair exists for these boundary rows exactly when one vector per piece satisfies simultaneously
$$
\sum_i d_i(A,B)\ge |A|+|B|+\sum_i r_i^H(B)-C                 \tag{6}
$$
for every indicated pair. Indeed the right side before subtraction of $C$ is the attainable size before the piece contacts are imposed. After imposing them, the maxima still combine across pieces since there are no edges across them. Conversely all tuples glue to legal rows under the fixed boundary choices. The output has strictly fewer marks. The same test works with a lower target cap if its order price has separately been paid.

In computation one may truncate each coordinate at its nonnegative required amount, discard dominated vectors, and combine pieces by componentwise addition and truncation. This preserves simultaneous realizability. It is insufficient to maximize each coordinate separately.

## 5. Transfer to another marked pivot

For each $p\in Z$ incident to a mark try $P=\{p\}$ and fix any independent boundary row $J\subseteq W$. Only sets $B$ disjoint from $J$ with
$$
|B|+\sum_i r_i^H(B)=C
$$
matter. Every such $B$ is tight also in the **original** ambient table (1), with $r_i^H(B)=r_i(B)$ for every piece. Indeed restriction can only decrease these maxima and their ambient sum cannot exceed $C$. The maximizing families may shrink. Use the actual surviving ones.

Join a remaining tight state $B$ to a piece $i$ if some independent row in $V_i$ avoiding $N_H(J)$ hits every conditional maximizer there for $B$. This is exactly a positive loss for that state. If the states can be matched to distinct pieces, combine the witnessing rows and $J$. This gives a repair at $p$, regardless of how many global tops have each trace. A whole product of local maximizers has been covered by one matched row.

More generally, for a set $Q$ of these states let $c_i(Q)$ be the largest number of them covered simultaneously by one legal row in piece $i$. In a first failure, **for every such pivot and every boundary row** there must be some nonempty $Q$ satisfying
$$
\sum_i {\bf1}_{c_i(Q)>0}<|Q|.                                \tag{7}
$$
This is the contrapositive of the matching test by Hall's theorem. It does not assert $\sum_i c_i(Q)<|Q|$. For exact coverage use (6), since a piece can sometimes cover multiple states. An empty conditional maximizing set as a member of the demand family cannot be hit.

Thus an obstruction at one vertex does not finish the analysis. On every separator containing it and other marked endpoints, both the essential traces (3)–(5) and the shortages (7) at **all** eligible pivots must coexist, and the full vector test must fail for every chosen opening. This is the remaining compatibility question. No argument here forces one of the alternatives on every graph.

## 6. A direct transfer test at a thin boundary

The following consequence also works without computing the full vectors. Fix $p\in Z$ incident to a mark, $W=Z-\{p\}$ and $H=G-p$. For any independent $J\subseteq W$ let $m_H(W-J)$ be the largest subset of $W-J$ safe **in $H$**. Define $\lambda_i(J)$ as the greatest reduction in $r_i^H(\varnothing)$ obtained by forbidding one independent row in $V_i$ avoiding $N_H(J)$. Again only the selection is restricted. Put $\eta_i=a_i-r_i^H(\varnothing)$.

Then
$$
\boxed{D+\sum_i(\eta_i+\lambda_i(J))\le m_H(W-J).}             \tag{8}
$$
Choose the maximizing rows simultaneously, which is possible because the pieces are anticomplete. Combine them with $J$. Any top missed by this row uses at most $m_H(W-J)$ boundary points and at most $a_i-\eta_i-\lambda_i(J)$ points in piece $i$. A strict reverse inequality therefore repairs $p$. The proof uses one common row for all missed states, even when the size estimate in (8) is loose.

In particular if $W$ is independent take $J=W$. Then $D=0$, every $\eta_i=0$, and every $\lambda_i(W)=0$. Thus in each piece the full maximizing family after removal of $p$ resists **every** independent row avoiding the other boundary neighbours. Any loss of a piece maximum, or any one successful such row in one piece, gives a strict mark reduction at $p$. This conclusion applies separately to all marked members of an independent separator.

For a simultaneous variant, open any $P\subseteq Z$ incident to a mark and set $H=G-P$, $W=Z-P$. Define $\eta_i,\lambda_i$ with this $H$. Install no site edges and give **all** sites the same combined row. The same proof gives
$$
D+\sum_i(\eta_i+\lambda_i(J))\le m_H(W-J)+|P|-1.
$$
Indeed a selection using any site misses the entire common row and adds at most $|P|$ sites. A selection using no site already obeys the cap.

Finally, if $D=0$, each singleton boundary vertex $p$ has $l_i(\{p\})\ge1$ somewhere by (1). Match boundary vertices to distinct pieces on these incidences. Each matched piece may absorb its assigned vertex without increasing its ambient cap. If the matching has size $t$, smaller-cap comparison on these disjoint enlarged pieces gives the additional necessary price
$$
z-t+\sum_i M(a_i)\ge M(C)+1.
$$
In particular a matching covering $Z$ pays by superadditivity. For an independent separator with a marked member, failure therefore requires both a Hall shortage for this absorption test and the zero-loss conditions above. A shortage for absorption does not imply a shortage for opening. They use different families.
