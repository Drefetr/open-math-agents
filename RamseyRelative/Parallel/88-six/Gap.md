# The preceding gap from the cost-three block

**Lemma.** Suppose a block $U$ has ambient rank $p+1$, order $M(p)+3$, and six specified labels $F$ of which every top uses at least four. Assume comparison at $p-1,p,p+1$, $M(p+1)=M(p)+4$, and ambient $K_4$-freeness. Then $\Delta(p)\le p-4$.

The six representatives of [README §2](README.md) meet these hypotheses even with a double. Only the six chosen labels are distinguished in this proof. Put $W=U\setminus F$, $m=M(p)$. As in that section, $G[F]$ is triangle-free with all edges marked and no partition into independent triples.

## 1. Two operations

**Return.** For any three labels $I\subset F$ put $R=W\cup I$. Then $|R|=m$, $\rho(R)\le p$. For $x\in R$ and any independent set $A$ of ambient marked neighbours of $x$ in $R$,

$$
 \delta=\Delta(p)\le 1+d_R(x)-|A|. \tag{1}
$$

Indeed discard $x$ and its neighbours except $A$. Any remaining ambient-safe set can take $x$. Apply the order bound at $p-1$.

**Link deletion.** The link at $x$ in a graph is the graph on its neighbours. In a bipartite component keep the spokes to one shore and erase the spokes to the opposite shore, retaining isolated contacts. Kept spokes there become bare. Every lost triangle has a kept spoke now bare, and every previously bare edge survives. Thus every new safe set was safe before the operation. This works successively, since the links only lose vertices and edges. In particular for $H=G[W\cup J]$ with $|J|=4$, if $x,y\in J$ are adjacent, the link component of $y$ at $x$ is nonbipartite. Otherwise make $xy$ bare, contradicting the forced four labels at order $m+1$. This is the [65 §6][65] test.

Suppose for contradiction $\delta\ge p-3$. For any $x$ let $X_x$ consist of its ambient marked neighbours in $W$. Contacts bare in the ambient host are isolated in the link. For $x\in F$ write $D=d_F(x)$. Always $d_U(x)\le p+1$. If $D<4$, $d_U(x)\le p$ because the neighbourhood is safe and cannot be a top.

## 2. Excluding degrees three through five

Choose $I$ containing $x$ and as few of its neighbours as possible, retaining any desired $\max(0,D-3)$ of them. Thus $d_R(x)=d_U(x)-\min(D,3)$.

* For $D=3$, (1) permits at most one independent vertex in $X_x$. This gives $|X_x|\le2$ by triangle freedom. Choose four labels containing $x$ and exactly one of its neighbours. Its link apart from isolates has at most three vertices and is triangle-free, a contradiction.
* For $D=5$, (1) allows independence at most two on $X_x$ together with any two label neighbours. Every point of $X_x$ therefore sees at least four of the five. Any two share a label neighbour and cannot be adjacent, by $K_4$-freeness with $x$. The whole link is bipartite.
* For $D=4$, (1) allows independence at most two on $X_x$ together with any **one** label neighbour. For each such neighbour $y$, its contacts in $X_x$ are independent and its misses form a clique. Both have size at most two. For any **two** of the four neighbours the link on them and $X_x$ must be nonbipartite, by using the remaining nonneighbour of $x$ as the fourth label.

In the last case $|X_x|\ge3$ is necessary for an odd cycle. At three points every pair of the four label neighbours must complete a five-cycle. Each must see a two-set and two using the same two-set cannot complete a five-cycle, impossible with only three two-sets. At four points $G[X_x]$ is a path of length three. Indeed the triangle-free four-point graphs of independence at most two are a matching of size two, a four-cycle and this path. Only the path splits into an independent pair with an adjacent complementary pair. Every $y$ therefore sees exactly the two ends.

Let $w$ be a path end and $w'$ its path neighbour. Now $w$ sees $x$ and all four label neighbours of $x$. Its edge to $w'$ is marked via $x$, and $w'$ misses all four. Choose $I$ retaining two of those four and the unique missed label of $w$ if one exists, filling arbitrarily otherwise. Then $d_R(w)=d_U(w)-3\le p-2$. The two retained neighbours and $w'$ are independent marked neighbours of $w$ (the two spokes are marked via $x$). This contradicts (1).

At maximum degree two the only remaining graph is a pentagon plus an isolate. Indeed disjoint paths and even cycles can be balanced by alternating the larger shores of odd paths. The only possible odd cycle has length five.

## 3. The exterior of the pentagon

Index the cycle by $i$ modulo five and write $X_i$ for $X_x$ at label $i$. By (1) with both cycle neighbours omitted, $d_R(i)\le p-2$ gives $\alpha(X_i)\le2$. Thus $|X_i|\le5$. With just one cycle neighbour $j$ retained among the other three labels, the link on $X_i+j$ has an odd cycle. Consequently either

* $X_i$ is a four-point path, and **each** cycle neighbour sees exactly the two ends in it, or
* $X_i$ is a pentagon, and each cycle neighbour sees one or two nonadjacent vertices in it.

Indeed a triangle-free graph on five points of independence at most two is a pentagon by the degree bounds. With four points the extra label must complete a five-cycle through all four. In the pentagon case its component must meet the cycle.

Let $T_i=X_i\cap X_{i+1}$ be the common neighbours in $W$ of the edge $i(i+1)$, called its tips. They are independent. We record a consequence of (1) for $w\in W$ with $l=d_F(w)\ge2$. Choose $I$ omitting as many as possible of its label contacts, retaining any prescribed $\max(0,l-3)$ of them. Then

$$
 d_R(w)\le p-2,\qquad \alpha(X_w)\le2,\qquad |X_w|\le5. \tag{2}
$$

For $l=2,3$ use $d_U(w)\le p$, and for $l\ge4$ use $d_U(w)\le p+1$. At $l=3$ even $\alpha(X_w)\le1$ follows.

If $X_i$ is a pentagon and $w$ is a tip at $ij$, then **$w$ sees exactly $i,j$ among $F$**. Its two neighbours on $X_i$ are independent, marked at $w$ via $i$, and miss $j$ by $K_4$-freeness. This excludes $l=3$ by (2). At $l\ge4$ retain $j$ in the choice for (2). It forms an independent triple with those two neighbours, contradicting (1).

If some $X_i$ is a path, either end $w$ sees $i$ and both cycle neighbours. Neither neighbouring label can have a pentagon by the preceding paragraph. Thus both also have paths with $w$ an end, and propagation gives $w$ adjacent to all five labels of the cycle. As at degree four, retain the two cycle neighbours of $i$ in (2). They and the path neighbour of $w$ on $X_i$ form an independent triple of marked neighbours of $w$. This is impossible.

## 4. Delete a tip and split two links

All $X_i$ are now pentagons. Each $T_i$ has one or two points and the five tip sets are disjoint, since a tip sees exactly its two labels. For $w\in T_i$ use the induced graph on

$$
 (W\setminus\{w\})\cup\{0,1,2,3,4\}.
$$

Its order is $m+1$. If both links at $i$ and $i+1$ are bipartite, first expose the bare edge $(i-1)i$, then the bare edge $(i+1)(i+2)$ by the operation in §1. The second link is still bipartite and the first edge survives. These two disjoint prohibitions allow at most three of the five labels. The resulting cap is at most $p$, impossible.

At $i$ the link consists, apart from isolates, of the four-point path $X_i-w$ and the two nonadjacent cycle neighbours. Label $i+1$ sees at most one remaining tip. Hence an odd cycle requires $i-1$ to see **both ends of the path**. Equivalently $T_{i-1}$ is a pair and $w$ is its common neighbour on $X_i$. In this case say that end $i$ accounts for $w$. Each pair of nonadjacent points in a pentagon has a unique common neighbour on the pentagon. Thus each end of $T_i$ can account for at most one tip. Every tip must be accounted for at some end.

Some $T_i$ is a pair, since otherwise no end can account for any tip. For a pair, both ends must account for different members, forcing both neighbouring tip sets to be pairs. Hence **all five are pairs** and each tip is accounted for at exactly one end.

## 5. The sixth marked neighbour

Take $w\in T_i$ accounted for at $i$. On $X_i$ its two neighbours are exactly $T_{i-1}$. On $X_{i+1}$ it has two more neighbours, one being the tip $b\in T_{i+1}$ accounted for at $i+1$ (which sees both points of $T_i$). The other is the fifth point of $X_{i+1}$ outside $T_i\cup T_{i+1}$, since the other member of $T_{i+1}$ is not accounted for at $i+1$. These four neighbours are distinct and marked at $w$ via the respective labels.

* Take $a\in T_{i-1}$ accounted for at $i-1$. Its neighbours on $X_{i-1}$ are $T_{i-2}$. As $w$ is also a marked neighbour of $a$, (2) forces $w$ to see a point of this independent pair. This fifth contact is marked via $a$.
* At $b$ the two neighbours on $X_{i+2}$ are independent and outside $T_{i+1}$. Again (2) forces $w$ to see one of them, marked via $b$.

The last point belongs to $X_{i+2}\setminus T_{i+1}$. It cannot be in $X_{i+1}$, whose intersection with $X_{i+2}$ is exactly $T_{i+1}$. It cannot be in $T_{i-1}$ or $T_{i-2}$, since their members see only their own endpoints and neither edge uses $i+2$ modulo five. Likewise the fifth point was new because $T_{i-2}$ misses $i+1$ and is disjoint from $T_{i-1}$. Thus $|X_w|\ge6$, contradicting (2). This proves the lemma.

[65]: https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md
