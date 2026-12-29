# Vertex cuts, neighbourhoods and marked components

Use [the setup and order bounds](README.md). Here $\Delta=\Delta(C)=M(C)-M(C-1)\ge4$. Sections 1–2 need **no** edge optimization until explicitly indicated. A graph cut is a partition $A,Z,B$ with $A,B$ nonempty and anticomplete, $t=|Z|$. Either shore can itself consist of several pieces. Put $d_Y(x)=|N(x)\cap Y|$.

## 1. Returning a vertex across a cut

For any $x$, let $f_Y(x)$ be the maximum size of a host-independent set among the neighbours of $x$ in $Y$ joined to it by ambient marked edges. Write $f(x)$ when $Y=V(G)$. We have
$$
                     \Delta+f(x)\le d(x)\le C.                    \tag{1}
$$
For the lower bound delete $x$ and all its neighbours except such an independent set. Every ambient-safe set remaining can take $x$. The order is therefore at most $M(C-1)$, giving (1). The upper bound uses safety of $N(x)$.

Choose the shore with smaller ambient rank as $A$. Set
$$
 a=\rho(A),\quad q=\rho(B),\quad b=C-a,\quad u=|A|,\quad v=|B|.
$$
Then $1\le a\le q\le b$ and $b\ge4$. In the next argument we only need $2\le a\le C/2$, $q\le b$, so $B$ could even be empty. Define the deficits
$$
 d=M(a)-u,\qquad e=M(b)-v.
$$
Both are nonnegative. The two-block merge gives
$$
                     t\ge a+2+d+e.                              \tag{2}
$$
In particular $Z$ is nonempty. The stronger exact bookkeeping at the preceding rank is
$$
 \begin{aligned}
  t-\Delta &= \lambda+\epsilon+d+e,\\
  \lambda &= a+1-\Delta(a)\ge0,\\
  \epsilon &= M(C-1)-M(a-1)-M(b)-a\ge0.
 \end{aligned}                                                   \tag{3}
$$
Use the closed-neighbourhood bound of the README and the merge at $(a-1,b)$. The formula follows on substituting $n=M(C)+1$. The deficit $e$ includes at least $M(b)-M(q)$, so unused rank can be credited here.

**Return inequality.** If $x\in A$ misses some $z\in Z$, put $\sigma=a-d_A(x)\ge0$. Then
$$
 \boxed{\begin{aligned}
  t&\ge\Delta+1+\epsilon+\sigma+f_A(x),\\
  t&\ge\Delta+2+f_A(x).
 \end{aligned}}                                                  \tag{4}
$$
Take an independent set $I$ attaining $f_A(x)$, and put
$$
             H=(A\setminus N[x])\cup I.
$$
All ambient-safe sets in $H$ admit $x$, so $\rho(H)\le a-1$. In fact
$$
          M(a-1)-|H|=\lambda+d-\sigma-f_A(x).
$$
This deficit and $e$ cannot both vanish. If they did, $H+z$ would have an ambient-safe $a$-set and $B+z$ an ambient-safe $(b+1)$-set, by (1) of the README. Both must contain $z$. Unite them at $z$ and add $x$. There are no edges between $A$ and $B$, no $xz$, and the only possible selected neighbours of $x$ are in $I$. This gives a safe $(C+1)$-set. Thus the two deficits sum to at least one. Substitution in (3) proves the first line of (4).

This already proves the second line if $\sigma\ge1$. If $\sigma=0$, every ambient-safe set in $B\cup (N(x)\cap Z)$ can be enlarged by all $a$ points of $N(x)\cap A$. Indeed the two neighbourhood pieces together are safe and $B$ is anticomplete to $A$. Hence
$$
       e\ge d_Z(x)\ge\Delta+f(x)-a .
$$
Apply (2) to get the stronger $t\ge\Delta+2+d+f(x)$. This last argument does not require a missed $z$. More generally if $0\le\sigma<a$ the same union gives
$$
       d_Z(x)\le e+M(b+\sigma)-M(b).                              \tag{5}
$$

**Universal connectivity.** If $a\ge2$ and some pair of $A\times Z$ is absent, (4) gives $t\ge\Delta+2$. Otherwise $A\subseteq N(z)$ for any $z\in Z$, so $u=a$ and $d\ge 2$ by $M(a)\ge2a$ from disjoint edges. Apply (3).

A rank-one shore is a singleton or a bare pair, since every pair there must be bare and three pairwise bare vertices are impossible. A bare pair has disjoint outside neighbourhoods, giving $t\ge2(\Delta-1)\ge\Delta+2$. For a singleton $x$, (1) gives $t\ge\Delta+f(x)$. This proves
$$
         \kappa(G)\ge\Delta,\qquad
         |A|,|B|\ge2\quad\Longrightarrow\quad t\ge\Delta+2.
$$
Here $\kappa$ is ordinary vertex connectivity. The host is not complete by its order and $K_4$-freeness. At $t=\Delta$ an isolated singleton has degree exactly $\Delta$ and all its edges are bare. The proof covers arbitrary graph cuts, including the possibility of disconnection before deletion.

**A bare boundary.** For a partition into two unions of marked components (allowing isolated labels), the crossing edges are bare. If the shores before deletion have sizes $u_0,v_0\ge2$, any crossing vertex cover has size at least
$$
                \min\{u_0-1,v_0-1,\Delta+2\}.
$$
A smaller cover would leave both shores of size at least two. One also has $\min\{u_0,v_0,\Delta\}$ without the size assumption. Equivalently the crossing bipartite graph has matchings of these sizes. To see the equality of the minimum cover and maximum matching sizes, start alternating paths at unmatched left vertices in a maximum matching, following unmatched edges to the right and matched edges to the left. No unmatched right vertex is reached, by augmentation. The unreached left and reached right vertices cover all edges and count one vertex per matched edge.

## 2. Multiple pieces and an internal marked link

Let the pieces $A_i$ of $G-Z$ be mutually anticomplete, with positive ranks $a_i<C$ summing to $C$. Write $e_i=M(a_i)-|A_i|$. For every $z\in Z$ some $i$ blocks it, meaning $\rho(A_i+z)=a_i$. Otherwise combine tops individually admitting $z$. Thus every blocked piece has $e_i\ge1$. A more general test is
$$
 e_i\ \ge\
 \max\{|Y|:Y\subseteq Z,\ \exists\text{ tops }T_j\subseteq A_j\ (j\ne i)
          \text{ with } Y\cup\bigcup_{j\ne i}T_j\text{ ambient-safe}\}.       \tag{6}
$$
Indeed every safe set on $A_i\cup Y$ can take all those other tops, whence $\rho(A_i\cup Y)\le a_i$. These lower bounds on different $e_i$ can be summed even with shared labels in the maximizing sets. They are separate order inequalities at smaller caps. Each original label of $Z$ still counts just once in $t$. When the rank sum is $C-h$, the same argument bounds $|A_i|+|Y|$ by $M(a_i+h)$ provided $a_i+h<C$.

For a blocked $z$ on piece $i$, any set in $A_i$ covering the bare contacts of $z$ and meeting the opposite pairs of triangles through $z$ in that piece hits every top there. Its size is therefore at least $\Delta(a_i)-e_i$ by deletion. This combines a local incidence test with the global deficit bound. A bare pair in $Z$ blocked on the same piece can be adjoined to that piece at its budget, giving $e_i\ge2$.

**Now minimize marked count** at the given cap and order as in [37 §1](https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/README.md). Let $A$ be any whole nontrivial marked component with $a=\rho(A)\le C/2$, let $Z$ be its full outside neighbourhood and $B$ the rest. By [README §4](README.md) take adjacent $x,y$ in a subgraph of marked minimum degree at least eight. Their $Z$-rows are disjoint since contacts out of $A$ are bare. By (2) there is a $z$ in $Z$, so at least one endpoint misses it. This endpoint has $f_A\ge3$. Indeed a triangle-free graph on six vertices contains an independent triple. Take three neighbours of any vertex of degree at least three, or else take a vertex and two nonadjacent points among its at least three non-neighbours. Apply this to six of the marked neighbours. Thus
$$
                 |Z|\ge\Delta+5                                   \tag{7}
$$
by (4), including the case $B=\varnothing$. At larger component ranks one can still use the smaller residual shore if present, (1), and the chosen-top bound [Tops §4](Tops.md). A sole full-rank component cannot be compared by induction at its own rank.

The incidence tests of [37](https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Incidence.md) and [38](https://github.com/Drefetr/open-math-agents/blob/0d417841f98731f6e04e6562298afb6010e1f94a/RamseyRelative/Parallel/38-exchange/Rigidity.md) apply to this same original minimizer. For example every nonempty component of the marked link of $x$ is nonbipartite. Otherwise signing its spokes by the shores would split every touched triangle. Each such link component is triangle-free and supplies at least two independent points. On a whole marked component these contributions add in $f_A(x)$, since any edge between two marked neighbours lies in the link. They strengthen both (1) and (4). No minimality statement is asserted for $G[A]$ in isolation.

## 3. When the bare count is maximized second

Adopt this further optimization only in §§3–4. A nonedge with no common neighbour could be added as a bare edge, preserving marked count and the cap bound. Thus every nonedge has a common neighbour. These statements need not hold on an arbitrary chosen first failure.

For any cut $A,Z,B$ as above, the rectangles
$$
          (N(z)\cap A)\times(N(z)\cap B),\qquad z\in Z,
$$
cover $A\times B$. Each factor is ambient-safe. Thus
$$
   taq\ge uv,\qquad d_Z(x)\ge\lceil v/q\rceil\ (x\in A),
   \qquad d_Z(y)\ge\lceil u/a\rceil\ (y\in B).                      \tag{8}
$$
If all contacts from $Z$ to $A$ are bare, the first factor is even host-independent, so $a$ can be replaced in (8) by $\alpha(G[A])$. Before this improvement, using $u,v\ge a$ yields
$$
 ta(C-a)\ge uv=a(n-t-a)+(u-a)(v-a),
 \qquad
 t\ge\frac{n-a+(u-a)(v-a)/a}{C-a+1}\ge\frac{n-1}{C}.
$$
The last comparison uses $(a-1)(n-C-1)\ge0$. In particular
$$
                    \kappa(G)\ge\max\{\Delta,\lceil M(C)/C\rceil\}.
$$
This second lower bound grows without limit even using just the merges. For $C=8k+j$, $0\le j<8$, use $k$ leaves of weight eight in (4) of the README. For $2^d\le k<2^{d+1}$, $P(k)\ge d2^{d-1}$, enough after division by $C$.

For arbitrary mutually anticomplete pieces $A_i$ partitioning $G-Z$, put $u_i=|A_i|$ and $a_i=\rho(A_i)$. Let $c_i$ be the minimum number of sets $N(z)\cap A_i$, $z\in Z$, needed to cover $A_i$. With at least two pieces these covers exist by diameter two. In particular $c_i\ge\lceil u_i/a_i\rceil$. Every vertex in piece $i$ sees at least $\max_{j\ne i} c_j$ labels of $Z$. These are simultaneous demands on one interface, giving
$$
           \sum_i u_i\max_{j\ne i}c_j
           \ \le\ \sum_{z\in Z}\sum_i d_{A_i}(z)
           \ \le\ tC-2|E(G[Z])|.                                  \tag{9}
$$
Use the maximum on the left because one separator label may serve several demands. Also $d_{A_i}(z)\le a_i$ individually.

If a piece contains a whole nontrivial marked component $U$, each row from $Z$ is independent on $U$, so $c_i\ge\chi(G[U])\ge6$. A proper colouring with at most five colours would sign its marked edges by pulling back a pentagon and its complementary pentagon on the colour set. Each triangle would split, contradicting minimum marked count. Hence if two different pieces each contain a whole nontrivial marked component then
$$
                   t(C+6)\ge 6n+2|E(G[Z])|.
$$
The six-colour argument does require a whole component, not just a surviving marked edge.

## 4. Overlap of the bare boundaries

Two anticomplete nontrivial marked components $U,V$ have at least **19 common outside neighbours** under the optimization of §3. Write $D$ for that common boundary. For every $x\in U$, the contacts of $x$ in $D$ cover $V$ by independent neighbourhoods, so there are at least six such contacts. Adjacent vertices of $U$ have disjoint contact sets by bareness.

Fix a marked vertex $x\in U$ and an odd cycle of length $2s+1$ in its marked link, supplied by §2. The cycle's contacts are disjoint from those of $x$. Each label can serve at most $s$ cycle vertices, so
$$
              |D|\ge 6+\left\lceil 6(2s+1)/s\right\rceil\ge19.
$$
For $k=2^d$, $d\ge1$, anticomplete components with outside neighbourhoods $Z_i$, add them in any order. Each after the first overlaps the previous union by at least 19. Combining this with (5) of the README gives
$$
             \sum_i |Z_i|\ge (4d+1)k+1+19(k-1).
$$
Here the left counts incidences with components. The actual discarded set is the union, with each label charged once. The 19-point overlaps concern full neighbourhoods. For arbitrary selected tops each pair of contact sets still shares at least one label by diameter two.
