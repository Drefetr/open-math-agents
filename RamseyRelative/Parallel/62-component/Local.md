# Constructing a comparison with every cross pair fixed

These paper results use the [rank test](README.md#1-the-exact-fixed-cut-problem). They apply to several marked components too. Retain the entire exterior $B$. For a safe exterior choice $I$ let $F=X\setminus N(I)$ be the surviving part of the contact set $X\subseteq A$, with $T=A\setminus X$. Write $c_F$ for the least bound $C-|I|$ giving this $F$. Put
$$
s=\min_F c_F=C-S(G[B]).
$$
All original safe ranks on $T\cup F$ are at most $c_F$, measured in $G[A]$. In particular its rank on $T$ is at most $s$. An order comparison at this rank by itself says nothing about the required rows. We use new triangle-free graphs throughout.

## 1. Nested neighbourhoods

Suppose the rows $N(b)\cap A$ form a chain. Their union $X$ is independent, and so is the set of vertices of $B$ with nonempty rows, since two such rows meet. The $F$ form a chain as well. Order $X$ so that they are prefixes, of lengths $k_F$. Set
$$
 p=\max_F\big(k_F-2(c_F-s)\big)_+ .
$$

**Theorem.** A triangle-free replacement exists, with all cross pairs fixed, if
$$
                       |T|+p\le M(s).                         \tag{1}
$$
This holds in particular under smaller-cap comparison if $B$ is nonempty and some demand at $s$ retains at least $p$ points of $X$. In that event the original restriction to those points and $T$ already has intrinsic cap at most $s<C$. It furnishes only the order inequality (1).

For example if the exterior consists of $b>0$ independent vertices with identical nonempty row $X$, the test is
$$
 |T|+(|X|-2b)_+\le M(C-b).
$$
When $|X|\le2b$ there is no loss at all from the order bound on $T$. The theorem allows arbitrary ranks. The factor two comes from using two independent new vertices with different neighbourhoods at each chosen old vertex.

**Proof.** Write
$$
 d=\max_F\big(k_F-p-(c_F-s)\big)_+.
$$
Since $X$ is independent, $k_F\le c_F$, giving $p\le s$ and $p+d\le s$. Put the first $p$ labels of $X$ inside a triangle-free extremizer $H$ of rank $s$, together with all of $T$, filling with temporary labels up to $M(s)$. Its independence number is exactly $s$, since otherwise one could add an isolate. Choose the $p$ prescribed positions and $d$ other positions $v_1,\ldots,v_d$ in one independent $s$-set. This uses fresh labelling. The case $s=0$ uses the empty graph.

Group the next $2d$ labels into successive pairs. These labels exist, since for a demand achieving $d>0$,
$$
 k_F-p\le 2(c_F-s),\qquad 2d\le k_F-p .
$$
For pair $i$ give the first label row $\{v_i\}$ in $H$ and the second row $N_H(v_i)$. Leave every further label isolated and put no edges among the new labels. The two rows are individually independent and avoid the prescribed positions. Thus the graph is triangle-free and $X$ remains independent.

For a prefix of length $k_F$, write $m=(k_F-p)_+$. It has $\min(d,\lfloor m/2\rfloor)$ complete new pairs. Given any independent set on this restriction, for every pair selected in full one can insert its $v_i$ into the old part. That part misses both $v_i$ and all its neighbours. The insertions are distinct and simultaneous. A complete pair therefore costs at most one above the old bound even if both labels are taken, and also if at most one is taken. The total is at most
$$
 s+m-\min(d,\lfloor m/2\rfloor)\le c_F ,
$$
by the choices of $p,d$. Restrict away all temporary labels at the end. This last restriction is legitimate even if an inserted $v_i$ was temporary, since the count was made in the larger graph. This proves (1).

Among constructions reserving an initial segment and charging one unit for each further pair or singleton meeting the prefix, $p$ is least possible by the prefix bounds. This optimality concerns the indicated accounting rule only.

## 2. Two incomparable maximal neighbourhoods

Let the maximal rows be $U,V$. Every row lies in at least one of them. Write $L=U\setminus V$, $R=V\setminus U$, $W=U\cap V$, so $X=L\sqcup W\sqcup R$. In particular each subset of $W$ is anticomplete to the rest of $X$ in the original graph. The only permissible edges within $X$ for the replacement go between $L$ and $R$. The following packing rule works with arbitrary subrows, rank levels and overlap.

Choose $P\subseteq X$, $p=|P|\le s$. Partition $X\setminus P$ into groups of the following kinds.

| Group | Edges inside | Positions required in the old independent set, besides $P$ |
|---|---|---:|
| One label | None | 0 |
| One from each of $L,R$ | The edge | 0 |
| Any two labels | None | 1 |
| Two from one of $L,R$ and one from the other | Both edges across | 1 |

Let $d$ count the groups using one position. It suffices that
$$
 |T|+p\le M(s),\qquad p+d\le s,\qquad
 \#\{\text{groups meeting } F\}\le c_F-s\quad\text{for every }F.       \tag{2}
$$
In particular $P$ must contain all portions surviving at the least bound. One may test (2) on the undominated demands alone since the left side is monotone in $F$.

Use $H,P$ and the $d$ positions as in §1. For each group using a position give its two nonadjacent labels the two rows from §1. In a triple these are the labels on the same side. All other new labels have empty rows. Put no edges between groups. There is no triangle, since in a triple the singleton has empty row. Both maximal rows remain independent. Each group contributes at most one beyond the old count, using its position for a simultaneous insertion whenever both assigned labels occur. This proves (2). It allows a triple to survive together for a charge of one even when the bound is tight.

**Closed test when the only nonempty rows are $U,V$.** The demands are among $X,L,R,\varnothing$. Put $W$ in $P$, optionally with other labels. Split each of $L\setminus P,R\setminus P$ into $i_L,i_R$ singletons and $j_L,j_R$ pairs, respectively. Set $m_L=i_L+j_L$, $m_R=i_R+j_R$. With $d=j_L+j_R$ the first two inequalities in (2) and the following suffice, ignoring absent demands:
$$
 m_L\le c_L-s,\qquad m_R\le c_R-s,\qquad
 \max(m_L,m_R,d)\le c_X-s .
$$
Indeed match groups across the two shores whenever at least one is a singleton. The matching can have size $\min(m_L,m_R,i_L+i_R)$. Match as many pairs to opposite singletons as possible in both directions, then match remaining singletons to one another. This attains the minimum, by separating the cases of zero, one or two shores with unmatched pairs. The resulting number of groups is $\max(m_L,m_R,d)$ and each one-sided count is unchanged. This gives the claimed construction. If $W$ is too costly to reserve, (2) also allows it in the new groups.

## 3. A second test using two disjoint maxima

Here $X$ again has at most two maximal rows, allowing $U=V=X$. Choose $P\subseteq X$, $D=X\setminus P$ and a budget $0\le h\le s$. Use on $D$ the complete bipartite graph between its portions of $L,R$ and isolate its portion of $W$. Take no edges to the other block. Require for every trace
$$
 h+|F\cap D\cap W|+
       \max(|F\cap D\cap L|,|F\cap D\cap R|)\le c_F.            \tag{3}
$$
It remains to fit $P,T$ at cap $h$ with $P\cap U,P\cap V$ independent. Each of the following suffices.

* $|P|\le h$ and $|P|+|T|\le M(h)$. Put $P$ inside one maximum.
* For $w=|P\cap W|$ and $k=h-w\ge0$, both exclusive portions of $P$ have size at most $k$, and $|P|-w+|T|\le M(k)$. Set the common $w$ aside as isolates. Put the two exclusive sets inside disjoint maxima of a cap-$k$ extremizer.
* More generally split $h=h_1+h_2$ and $P=P_1\sqcup P_2$ with $P\cap W\subseteq P_1$, $|P_1|\le h_1$, and both exclusive portions of $P_2$ of size at most $h_2$. If $|P|+|T|\le M(h_1)+M(h_2)$, place $P_1$ inside one maximum of the first extremizer and the portions of $P_2$ inside disjoint maxima of the second. Fill unused places with $T$ and restrict.

For the disjoint maxima, some maximum must avoid any given independent set in an extremizer. Otherwise that set as a new bare row permits one more vertex with no rank increase. This also proves the claim at rank zero with empty sets. In (3) the last two terms give the exact independent rank on the surviving part of $D$.

## 4. A small complementary rank

A separate sufficient test uses [39, Interface §2](https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Interface.md). Insert vertices of $T$, then $U$, then $R$. A predecessor link is triangle-free. While inserting $T,U$ it lies in $T$, and its vertices are safe in $G[A]$ since all its edges have the current centre as witness. Thus it has size at most $s$. For a last vertex of $R$ the link consists of an independent part in $L$ and at most $s$ vertices of $T$.

If $s\le3$ this last link becomes bipartite on deleting at most one edge. When there is at most one edge within the $T$ part, delete it. Otherwise that part is a three-vertex path. Each vertex of the independent part sees only one shore of the path by triangle-freeness, so the whole link is bipartite. Colour the new spokes by the shores and in the exceptional-edge case flip to oppose its colour if necessary. Every triangle splits. Either side including the bare edges gives the required $J$ since its independent sets are old-safe and it uses only original edges. For a single independent $X$ one can use $s\le7$ by the full link lemma of 39, with no last group. This is a derived signing, with no signing hypothesis on either block.

None of these sufficient tests has been proved necessary for existence of a local replacement.
