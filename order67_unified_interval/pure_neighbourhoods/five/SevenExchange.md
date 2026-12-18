# A seven-root exchange

Let $B$ denote the vertices of bare degree at least eleven, all pure. Suppose $|B|\ge22$ and there is an independent seven in $B$. Then **some independent five in $B$ have at most 31 common nonneighbours outside those five**. The proof uses [FivePatterns](FivePatterns.md) and the small Ramsey upper bounds $R(3,8)\le28$, $R(3,7)\le23$, $R(3,6)\le18$ documented in [Research References](../../../Erdos%20151%20Research%20References.md). The degree-eight good colouring theorem used in FivePatterns applies at all these smaller degree caps.

For an independent set of $s$ vertices in $B$ denote the common nonneighbourhood outside the set by $Y$, its size by $z$, the singleton classes by $C_i$, the exact double classes by $C_{ij}$ and the union of all classes of multiplicity at least two by $W$. On $Y$ the ambient-safe cap is $13-s$, so the induced maximum degree has the same bound. Colour the inherited marked edges and use either colour together with the inherited bare edges, as in FivePatterns. The resulting triangle-free graph has independence number at most $13-s$. Thus $z\le27,22,17$ at $s=6,7,8$ respectively.

Suppose all independent fives in $B$ have $z\ge32$. We prove that at $s=6,7,8$ every independent set in $B$ has
$$z=57-5s.$$
Proceed in increasing order. Omitting root $i$ gains exactly that root and $C_i$ in the common nonneighbourhood, so $|C_i|\ge61-5s-z$. Counting incidences, with at most $s$ on each nonsingleton, gives
$$
 11s\le s(67-s-z)-(s-1)\sum_i |C_i|
       \le s(67-s-z)-s(s-1)(61-5s-z).
$$
Substituting $z=56-5s$ gives an upper bound of $s(16-s)<11s$ in each case. The upper bound is increasing in $z$, proving equality with the Ramsey caps.

At $s=7,8$ omitting any one root gives the preceding exact residual size, so every singleton class has size four, and $|W|=10$. At seven each $|C_{ij}|\le1$, since omitting those roots gives $22+2+8+|C_{ij}|$ common nonneighbours and FivePatterns bounds this by 33. At eight every $C_{ij}$ is empty, since the same deletion gives $17+2+8+|C_{ij}|=27$.

Suppose $a\in C_i\cap B$ at seven or eight. Replace root $i$ by $a$. The old root sees $a$, and the other three members of $C_i$ become residual. The residual size is unchanged, so $a$ sees exactly three vertices of $Y$. For $j\ne i$ the new singleton class at $j$ gains all of $C_{ij}$, whose members share the old root $i$ with $a$, and loses precisely the neighbours of $a$ in $C_j$. Its size stays four. Thus $a$ sees exactly $|C_{ij}|$ members of $C_j$. Among $W$ it can see at most three, since the old root $i$ already sees at least seven of the ten. Counting the old root, $Y$, $W$ and the other singletons gives
$$
 11\le d(a)\le 1+3+3+\sum_{j\ne i}|C_{ij}|.
$$
At eight this is impossible. At seven the total incidence on $W$ is at least $77-28=49$, so at most four of its members can have multiplicity two. As each exact pair occurs at most once, only one index $i$ can meet four such pairs. Thus at most four singleton vertices belong to $B$.

Now fix an independent seven. If $Y\cap B$ is empty, then $|B|\le7+10+4=21$. Otherwise each $y\in Y\cap B$ extends this seven to eight. The original seven singleton classes remain unchanged since the eight have no exact double classes. In particular they contain no member of $B$, and $y$ sees none of them. The new root has four singleton vertices, exactly its neighbours in $Y$. Therefore $y$ sees at least seven of the ten vertices of $W$. Any two such sets intersect, so $Y\cap B$ is independent by bareness.

For distinct $y,y'\in Y\cap B$, replace one of the seven roots by $y$. Then $y'$ is still residual. Every neighbour of $y$ in the old $Y$ is a singleton for the new seven. Applying the preceding extension argument to $y'$ shows it sees none of these. Thus the closed neighbourhoods in $Y$ of the vertices in $Y\cap B$ are disjoint five-sets. Consequently $5|Y\cap B|\le22$, giving $|B|\le7+10+4=21$ again.
