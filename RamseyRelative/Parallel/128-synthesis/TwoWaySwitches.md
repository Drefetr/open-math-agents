# Two directed path packings from one exterior comparison

The [sparse cover](SparseCutPayments.md) is an internal certificate. Here a third selection lets us test it with the same outside vertices in **both** directions. An underpriced switch admits those vertices cheaply. An overpriced switch charges them after they enter the third selection. This forces two large path packings with different terminal sets and different allowable arcs.

At the least failing cap, either a payment beats both deficits and the inserted population by more than $\lfloor\sqrt{C\log C}\rfloor$, or one independent exterior family forces $\Omega(C\sqrt{\log C/\log\log C}/\log^2 C)$ disjoint paths in each direction. The reverse test uses only the original sparse cover as its routing graph. All original constraints are frozen.

## 1. A price interval for all switches

Use a four-clique-free graph of safe cap $C$, with original bare edges and triangles forbidden. Write $d_F=C-|F|$. For independent $Y$ outside safe $F$ let $c_F(Y)$ be the minimum omissions admitting $Y$. For $h\ge0$ suppose there is **no** pair of disjoint safe sets $V,E$ and independent $Y\subseteq V$ with
$$
                    c_E(Y)-|Y|-d_V-d_E>h.                         \tag{1}
$$
For any disjoint safe $F,U$ and independent $Y$ outside both,
$$
                     |c_F(Y)-c_U(Y)|\le d_F+d_U+h .                \tag{2}
$$
Indeed insert $Y$ on the cheaper side at minimum cost, giving $V$ of deficit equal to the old deficit plus the price minus $|Y|$. Keep the more expensive side as $E$. A failed inequality constructs (1) directly.

Take disjoint safe sets $S,T,U$. Use $m$ disjoint crossing edges $s_i t_i$ from $S$ to $T$, writing $S_0,T_0$ for their shores. On these shores take any bipartite graph $H$ of original contacts including the matching and hitting every original forbidden clique inside their union. Draw $i\to j$ for each $s_i t_j\in H$, ignoring loops. Call this digraph $L$. Set
$$
                  D=C-m+d_U+h.
$$
For a partition of the indices into $A,B,Z$ with no arc from $A$ to $B$,
$$
             F=S_A\cup T_B,\qquad |c_F(Y)-c_U(Y)|\le D+|Z|.         \tag{3}
$$
Here subscripts pick the indicated indices and $Y$ is independent outside the three selections. Indeed $F$ is independent in $H$, hence safe, and has size $m-|Z|$. One side of a matched pair may be chosen even when the two shores are joined by long chains of implications.

## 2. Directed cuts and actual terminals

Fix such a $Y$ and write $a=c_{S_0}(Y), b=c_{T_0}(Y), c=c_U(Y)$. In particular $a,b\in[c-D,c+D]$. A blocker on a shore is a bare singleton or a pair completing a triangle with a point of $Y$. Identify shore points with their indices. Paths are vertex-disjoint within each packing. A common terminal gives a path of length zero. Separator vertices may include terminals.

**From the second shore to the first.** Choose any covers $P_S,P_T$ of the two blocker families. Add to $L$ the arcs $i\to j$ whenever $s_i t_j$ completes a triangle with a point of $Y$, obtaining $L_Y$. Then
$$
                \nu_{L_Y}(P_T\to P_S)\ge c-D .                    \tag{4}
$$
For a separator $Z$, let $A$ be all indices reachable from $P_T-Z$ after deletion, and $B$ the remaining undeleted indices. Then $F$ in (3) misses both covers and no mixed pair in $F$ completes a triangle with $Y$. Since $Y$ is independent this gives $c_F(Y)=0$. Apply (3) and directed vertex Menger. No claim is made that the added arcs can be dropped.

**From the first shore to the second.** On each shore choose any subfamily of blockers retaining the full price there. Write $K_S,K_T$ for their supports. Then
$$
          \nu_L(K_S\to K_T)\ \ge\
          \left\lceil\frac{a+b-c-D}{3}\right\rceil
          \ \ge\ \left\lceil\frac{c-3D}{3}\right\rceil .           \tag{5}
$$
Take reachability from $K_S-Z$ in $L-Z$ for a separator in this direction. The first recorded family lies on $S_{A\cup Z}$ and the second on $T_{B\cup Z}$. Removing $|Z|$ points from each shore loses at most $|Z|$ in each price, since a residual cover can be extended by those points. Thus $c_F(Y)\ge a+b-2|Z|$ by disjointness of the shores. Mixed blockers can only increase the price. Apply the upper bound in (3) and Menger. By [small supports](SparseCutPayments.md#small-supports-for-exact-prices) one may take $|K_S|\le2a, |K_T|\le2b$.

The support qualification matters. A chosen minimum cover may charge a point of a pair whose other endpoint has disappeared from the switch. For bare blockers alone the support is the set of required points. Both packings refer to the same matching and the same $Y$. The paths need not agree, be disjoint across directions, or return to the same candidate. Each path uses real crossing contacts alternating with matching edges, with the extra arcs of (4) witnessed by $Y$.

## 3. Simultaneous scale at Ramsey order

Suppose $n>M(C)$ at the least failing cap, where $M$ is the triangle-free Ramsey order function. Set $h=\lfloor\sqrt{C\log C}\rfloor$ and assume (1) fails throughout the graph. Start with any original maximum $S$, then take intrinsic maxima $T,U$ successively after deleting the preceding sets. These are originally safe with deficits $O(\sqrt{C\log C})$. Indeed for a positive deficit $d$ after $k\le2C$ deletions, smaller-cap comparison and disjoint union give $M(d)<k$.

Apply [SparseCutPayments](SparseCutPayments.md#2-consequence-at-the-least-failing-cap) to $S,T$ with $p=\lfloor C^{1/3}\rfloor$. Take a maximum matching of the resulting graph and restrict it and the graph to its matched indices. Thus $m=C-O(C^{2/3})$, $D=O(C^{2/3})$, and $H$ has at most $2m(p-1)$ edges. Fix any such choice before selecting candidates.

Write $g=\sqrt{\log C/\log\log C}$. Outside $S,T,U$ there are $\Omega(C^2/\log C)$ candidates with at most $A=O(\log C)$ neighbours on their union and singleton price $\Omega(g)$ on **each** of $S_0,T_0,U$. Use [the elementary weighted bound](BothDeficits.md#2-a-growing-price-without-an-independence-preprint) on each of these three sets with deficit $O(C^{2/3})$, taking the exceptional fractions sufficiently small. The total degree budget of the three original selections is at most $3C^2$, since every neighbourhood is safe. This also proves the contact truncation.

Greedily select independent candidates, excluding after each choice its closed neighbourhood, the neighbours of its contacts on $U$, and the neighbours of **both** matched points at every index it touches. This costs at most $C+1+2AC$ candidates per step. Keep a family $X$ of size $f=\Theta(C/\log^2 C)$. Contact sets on $U$ and matched index sets are disjoint across candidates. In particular for **every** $Y\subseteq X$,
$$
             c_U(Y)\ge \kappa g |Y|
$$
for some fixed $\kappa>0$, by additivity. The same additivity holds on every switch in (3), including switches chosen after seeing $Y$.

Consequently both (4) and (5) give $\Omega(g|Y|)$ paths whenever $\kappa g|Y|\ge6D$. At $Y=X$, at least half the paths in each guaranteed packing have length $O(\log^2 C/g)$ since there are only $m$ indices. In (4) all possible extra arcs for $X$ number at most $f A^2=O(C)$. If every candidate contact on the matched shores is bare, both graphs are $L$ and the terminal sets can be chosen to be the bare neighbours. In this case there are no zero-length paths. Different candidates touch disjoint indices and two bare contacts of a single candidate cannot form a triangle with a matching edge.

### One family across all switches

There is also an aggregate test that does not allow cancellation. For every switch in (3),
$$
        \sum_{x\in X}|c_F(\{x\})-c_U(\{x\})|\le 2(D+|Z|).           \tag{6}
$$
Use (3) on the positive and negative subfamilies separately. Thus for every list of $r$ full switches, all but at most $2rD$ candidates have exact agreement on the entire list. For example, order the strongly connected components with every successor first. Every prefix gives a full switch. At any $r=o(C^{1/3}/\log^2 C)$ chosen prefix boundaries, all but $o(f)$ candidates retain their exact price throughout. With only bare contacts on the matched shores, subtracting successive prefix prices forces equal numbers of contacts on the two shores in each intervening block for those candidates, including the empty and full prefix in the test.

## 4. Scope

The proof supplies an explicit paid comparison from a deficient separator in either direction. The remaining obstruction allows a strongly connected cover with short paths or concentrations of common terminals on marked matching edges. The two packings alone give no disjoint cycle decomposition. Establishing an order gain still requires a cap-preserving use of the payments or a separate reduction. These are paper results.

[Checks](two_way_switches.py) compare the separator and switch prices directly, including controls for the different arc and terminal rules.
