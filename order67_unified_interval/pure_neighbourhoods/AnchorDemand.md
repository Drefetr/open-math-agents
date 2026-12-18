# Bare contacts into an independent thirteen

Assume a $K_4$-free graph on 67 vertices with no safe fourteen. Use ambient edge labels throughout. Every open neighbourhood is safe, so every degree is at most 13. No critical-core or diameter hypothesis is needed here.

Let $x$ be pure of degree 13, $S=N(x)$, $O=V\setminus(S\cup\{x\})$, and $c_z$ the number of bare contacts from $z\in O$ into $S$. Write $\ell$ for the number of low anchors in $S$, meaning those with bare degree at most five. Then

$$
\ell\le4,\qquad
\sum_{i\in S} b_i \ \ge\ 112+\gamma_\ell+\sum_{z\in O}(c_z-3)_+.
$$

Here $(\gamma_0,\ldots,\gamma_4)=(0,0,1,3,3)$. Each other nonadjacent pure root $y$ contributes $(|N(x)\cap N(y)|-3)_+$ to the last term. If $\ell\le1$ equality requires at most two users with three or more contacts. This improves the separate low cap five and raw doubled floor 192 to four and at least $198+2\gamma_\ell$.

## Delete arbitrary positions

More generally, fix any independent thirteen $S$ and a subset $L$ of $13-k$ of its positions. Let $U$ be any collection of vertices outside $S$ avoiding all bare contacts with $L$. Write $n=|U|$. The following bounds apply even if the root is included. The third row gives the number of distinct vertices outside $S$ that $L$ must touch bare, by taking every eligible vertex in $U$.

| $k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Upper bound on size of U | 1 | 3 | 6 | 9 | 14 | 20 | 25 | 32 | 39 | 48 | 54 | 54 | 54 |
| Lower bound on distinct neighbours | 53 | 51 | 48 | 45 | 40 | 34 | 29 | 22 | 15 | 6 | 0 | 0 | 0 |

In particular five low anchors of the root could meet at most $1+5\cdot4=21$ vertices counting $x$, contradicting the bound 22.

Every user $z\in U$ has a nonempty set of bare contacts in the remaining $k$ positions, since otherwise $S+z$ is safe. Users sharing any such position are nonadjacent. Thus each position has at most $k$ users, since all its users can be joined to $L$ in a safe set. For any set of $j$ positions we cannot find $j+1$ mutually nonadjacent users supported entirely in those positions. They would replace the positions and yield a safe fourteen.

A private user has a single contact. There is at most one per position. Let $P$ be the occupied positions with users $v_i$, and $M$ the other positions of $S\setminus L$. Write $p=|P|$ and $m=k-p$. A double user has exactly two contacts. Record all doubles by their unordered contact pairs, with counts $e,f,g$ of types $PP,PM,MM$ respectively. Each pair has at most two users and at most one if incident with $P$, by replacing two positions. Among any three missing positions there are at most three doubles, since their supports intersect pairwise. Consequently

$$
 g\le B(m),\quad B(2)=2,\quad B(m)=\binom m2\quad(m\ne2).
$$

For $m\ge3$ sum over triples. Also $f+2g\le km$.

## Count edges forced by replacements

On $P$ put a conflict graph $J$ joining $i,j$ if $v_iv_j$ is bare or forms a triangle via some member of $S$. Every $PP$ pair belongs to $J$. Otherwise its double and the two privates replace the two positions. Write $d_i$ for the number of $PP$ pairs incident with $i$, $o_i$ for its count of $PM$ pairs, $q_i$ for its degree in $J$, and $t_i$ for the indicator that $i$ lies in a triangle of $J$. Each $v_i$ needs its own bare anchor and at least $2t_i$ additional neighbours in $S$. Indeed the two incident edges in such a triangle are marked, and their witnesses in $S$ must differ by $K_4$-freeness. Thus at most $12-q_i-2t_i$ edges at $v_i$ can go to doubles.

The graph $J$ is $K_4$-free, so $e\le\lfloor p^2/3\rfloor$ by Turán. If it has $T$ triangles then summing $q_i+q_j\le p+|N_J(i)\cap N_J(j)|$ over edges and using Mantel in each link gives

$$
 \sum_i q_i^2\le \tfrac p2\sum_i q_i+3T
 \le \tfrac p2\sum_i q_i+\sum_i t_i\lfloor q_i^2/4\rfloor. \tag{1}
$$

Consider two doubles on $ij,ik$ with distinct leaves $j,k\in P$. Together with $v_j,v_k$ they would replace three positions unless $jk\in J$ or an edge joins one double to the opposite private. Indeed the doubles are nonadjacent and each is nonadjacent to its own private. If all three pairs $ij,ik,jk$ have doubles, each available private must be adjacent to the opposite double, since otherwise that private and the three pairwise nonadjacent doubles could replace the three positions.

For centres $i\in P$ there are $\sum_i\binom{d_i}2$ such paths. A closing $PP$ pair gives a triangle with three paths and three forced opposite edges. A path closed by an extra edge of $J$ may be skipped. At a leaf $j$ the number skipped is at most $t_jd_j(q_j-d_j)$, since the three vertices form a triangle of $J$. Divide the sum by two to count both leaves once. Outside the triangles of $PP$ pairs, each edge to a double pays for at most one path. Paying twice would require both endpoints of its double to be centres with the same opposite leaf and hence all three pairs to be present.

There is a second bound on the number skipped at occupied centres. At centre $i$ the graph $J$ on its $d_i$ neighbours via $PP$ doubles is triangle-free, since $J$ is $K_4$-free. Thus the number skipped there is at most $t_i\lfloor d_i^2/4\rfloor$ by Mantel, with zero when $i$ lies in no triangle of $J$. It is valid to average the two bounds on the total skipped.

For a missing centre $a\in M$, let $R_a\subseteq P$ be its $PM$ partners, $r_a=|R_a|$. There are $\binom{r_a}2$ paths. Across all missing centres at most $\tfrac12\sum_j o_j(q_j-d_j)$ may be skipped through extra edges of $J$. A closing $PP$ pair forces **both** opposite edges from its two private leaves to the two $PM$ doubles by the three-double argument. These are distinct additional costs beyond the one edge per path. For each $a$, at least $e-\sum_{j\notin R_a} d_j$ of the $PP$ pairs are inside $R_a$, since every excluded pair has an endpoint outside. Summed over missing centres this is $\sum_j o_jd_j-me$. Each edge from a private to a $PM$ double can pay at only its unique missing centre.

Finally, for a private with $o$ missing partners, every $MM$ double between those partners forces an edge to the private. A repeated $MM$ pair with just one endpoint a partner requires at least one of its two users to meet the private. Otherwise both users, the $PM$ user at that partner, and the private are mutually nonadjacent and replace three positions. Thus at most one user on each crossing pair can escape this charge. The number of edges to $MM$ doubles at this private is at least

$$
 A(o)=\max(0,g-B(m-o)-o(m-o)).
$$

Consequently $q_i+2t_i+A(o_i)\le12$ at each occupied position.

## Finite arithmetic

Combine the path counts with the private degree budgets and double both sides. Every tuple must satisfy

$$
\sum_{i\in P}\bigl[d_i(d_i-1)+2q_i+4t_i+2A(o_i)
 -(d_it_i+o_i)(q_i-d_i)+(2o_i-m)d_i\bigr]
 +\sum_{a\in M}r_a^2-f\le24p. \tag{2}
$$

Run `python3 -B AnchorDemand.py`. The checker multiplies (2) by 100 and adds 76 times (1), moving all terms of (1) to the left. At $(k,p)=(13,8)$ use 80 times (1) instead, and in (2) replace $d_it_i(q_i-d_i)$ by $0.6d_it_i(q_i-d_i)+0.8t_i\lfloor d_i^2/4\rfloor$ using the two skipped-path bounds with weights $0.6$ and $0.4$. For fixed $p,m,g$ and each $d,o$ it takes the minimum over $d\le q<p$, $t\in\{0,1\}$ and $q+2t+A(o)\le12$, skipping a row if these constraints are impossible. A finite dynamic programme sums $p$ such rows retaining their sums $\sum d_i=2e$ and $\sum o_i=f$. For $\sum r_a^2$ the minimum occurs by balancing $f$ over $m$ positions. All operations use integers. The relaxation does not assume the rows can be realised simultaneously.

Put $D=e+f+g$, $n=|U|$ and $C=\sum_{z\in U}\min(3,c_z)$. Then

$$
 k^2\ge C\ge\max(2n-p,3n-2p-D),\qquad p+D\le n.
$$

Taking the largest permissible $n$ gives the coverage table. For $k=13$ the bounds on $D$ in order $p=0,\ldots,13$ are

$$
78,71,66,61,57,53,50,48,44,42,39,37,35,33.
$$

At $n=53$ this proves $C\ge99$, with equality possible in the arithmetic only at $(p,D)\in\{(7,46),(8,44),(9,42)\}$. More generally, for $u=53-p-D$ users with at least three contacts the same rows give $5(C-99)\ge u-2$.

For the low refinement take $L$ to be the $\ell\le4$ low neighbours, $k=13-\ell$ and $U$ all members of $O$ avoiding bare contacts into $L$. Let $t=53-n\le4\ell$ be the number touched and $s\le\ell$ the number touched that are private. The checker takes the minimum $F_k(n)$ of the displayed lower bound over the surviving rows with $p+D\le n$. For every such $t$ it verifies

$$
 F_k(53-t)+2t\ge99+\ell+\gamma_\ell.
$$

The touched users contribute at least $2t-s$ clipped units, with a further unit for each touched user having three or more contacts. For $\ell=4$ the checked left side is $122-t$, so one can also add $16-t$ to the stated lower bound. Finally $\sum_{i\in S} b_i=13+\sum_{z\in O} c_z$, proving the claim.

## Repeated low contacts

Write $w=4\ell-t$, and let $i^L_{xz}$ count low anchors touched bare by $z$. Then

$$
 w=\sum_{v\in S\text{ low}}(5-b_v)+\sum_{z\in O}(i^L_{xz}-1)_+ .
$$

Thus a second pure root sharing several low anchors incurs this repetition cost even if the total intersection is at most three. The same rows in the checker give the following **additional** lower bound on the cap-three sum beyond $99+\gamma_\ell$.

$$
 (\ell-s)+|\{z\in O:i^L_{xz}>0,\ c_z\ge3\}|+
 \begin{cases}
 0 &\ell=0,\\
 \lceil w/2\rceil &\ell=1,2,\\
 (w-3)_+ &\ell=3,\\
 w &\ell=4 .
 \end{cases}
$$

Indeed the last term is bounded by $F_k(53-t)+2t-(99+\ell+\gamma_\ell)$, while the first two restore the slack in the touched users. For example, when $\ell=4$, a second nonadjacent pure root sharing two low anchors and three more anchors adds at least four to the raw bound. It costs one for repetition, one for being touched with three or more contacts, and two for clipping beyond three.
