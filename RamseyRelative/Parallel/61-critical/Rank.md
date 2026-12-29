# Noncolourable restrictions of small ambient rank

**Paper theorem.** In a finite $K_4$-free graph let $A$ have ambient safe rank at most $r$. If $G[A]$ has no signing splitting every triangle, then $r\ge8$ and the following bounds hold.

| $r$ | Upper bound on $|A|$ | Lower bound on $M(r)$ | Minimum deficit |
|---:|---:|---:|---:|
| 8 | 25 | 35 | 10 |
| 9 | 35 | 39 | 4 |
| 10 | 42 | 45 | 3 |

In particular **the unrestricted comparison holds through cap ten**. A signable host already has a triangle-free comparison on its own vertices. [60 §1](../60-synthesis/Bridge.md) and 59's cap-eight construction give 35, 39, 43, sufficient for comparison. Section 3 supplies the optional 45. The upper bounds use no minimality of the host, signing distance, diameter bound or Ramsey induction.

## 1. Counting extensions of a neighbourhood

Inside $G[A]$ take an edge-minimal noncolourable subgraph $Q$ without isolates. For $v\in Q$ write
$$
 P=N_Q(v),\qquad h=h_v=|P|,\qquad m=m_v=|E(Q[P])|.
$$
Use $b_v$ for the number of **ambient bare** neighbours in $A$. Every neighbourhood restricted to $A$ is ambient safe, so all degrees within $A$ are at most $r$. By [48 §4](../48-synthesis/Bridge.md) we have $h\ge8$. Indeed a signing of $Q-v$ extends across a link on at most seven vertices by the one-edge bipartization in [39 §2][39]. Every edge of $Q$ has at least two triangle witnesses in $Q$, since a signing off one edge extends over at most one triangle. Thus $\delta(Q[P])\ge2$ and $h+b_v\le r$.

For triangle multiplicities $c_e$ in $Q$,
$$
 \sum_v m_v=\sum_e c_e\ge3|E(Q)|=\tfrac32\sum_v h_v. \tag{1}
$$
Indeed a nonzero vector in the kernel of the triangle by edge incidence matrix would give both signs on every touched triangle. Sign the remaining edges by minimality, a contradiction as in [37, Incidence][37]. Thus there are at least as many triangles as edges. Unqualified vertex and edge sums are in $Q$.

Write $L_v$ for the points of $A-(P\cup\{v\})$ individually extending $P$ in ambient safety and $\ell_v=|L_v|$. The bounds needed for $r\le10$ are

| $r-h$ | $b_v=0$ | $b_v=1$ | $b_v=2$ |
|---:|---:|---:|---:|
| 0 | 0 | — | — |
| 1 | 3 | 2 | — |
| 2 | 8 | 6 | 4 |

At slack one the extensions form a clique. A bare neighbour $t$ of $v$ belongs to it and has no contact with $P$, so every conflict with $t$ must be a bare edge. Two such neighbours of $t$ cannot be adjacent. At slack two, $L_v$ has independence at most two. Its complement is triangle-free with independence at most three, of order at most eight. Indeed on nine points each degree would be three by the bound five for a triangle-free graph of independence two on the non-neighbours, contradicting parity. The bound five follows by looking at three neighbours or three non-neighbours of one point on six vertices.

At slack two with one bare neighbour $t$, at most two points of $L_v$ have bare contact with $t$ since these are independent. The rest apart from $t$ extend $P+t$ and form a clique. With two bare neighbours $t,t'$ they are nonadjacent and $P+t+t'$ is full. Each other extension needs a bare contact with one of them. At most one has a bare edge to $t$ alone, since two such extensions are independent and would extend $P+t'$ together. The same applies with the roles reversed. Each bare star has at most two leaves, so at most two points in total are possible beyond $t,t'$ even allowing double contacts.

Put $N=|A|$, $B_v=\sum_{u\in P}b_u$. For $x\in A-(P\cup\{v\})$ let $t_x$ count **ambient marked** contacts into $P$ and $W_v=\sum_x(t_x-2)_+$. Every point outside $L_v$ in this domain has either a bare contact or two marked contacts closing a triangle. Thus
$$
 2N\le 2+(r+1)h+2\ell_v-2m+B_v-W_v. \tag{2}
$$
Indeed $2\,\mathbf 1_{x\notin L_v}+(t_x-2)_+$ is at most $t_x$ plus twice the bare contacts. At most $(r-1)h-2m-B_v$ marked contacts leave $P$ towards this domain, since $Q$ uses only marked edges. Sum (2), use $\sum B_v=\sum h_v b_v$ and (1), and bound $2N$ by the average of
$$
 2+(r-2)h+2\ell_v+h b_v .
$$
For $r=8,9$ these expressions are at most 50 and 70 respectively.

## 2. Repeated contacts at rank ten

Take $r=10$ and suppose $N\ge43$. Count the extra witnesses in $Q$ of edges in the link at $v$,
$$
 T_v=\sum_{e\in E(Q[P])}(c_e-1).
$$
Then $\sum T_v=\sum_e c_e(c_e-1)\ge2\sum m_v$ by (1) and Cauchy–Schwarz. Let $e_x$ count edges of $Q[P]$ for which $x$ is an extra witness **in $Q$**, zero for $x\notin Q$. Thus $\sum_x e_x=T_v$. Define
$$
 g_x=\begin{cases}(2e_x-4t_x+6)_+ & t_x\ge2,\\0 & t_x<2,\end{cases}
 \qquad g_v^*=\sum_x g_x .
$$
Since $2e_x\le t_x+3(t_x-2)_+ + g_x$,
$$
 2T_v\le9h-2m-B_v+3W_v+g_v^*. \tag{3}
$$
Summing (3) gives $3\sum W_v\ge\sum(B_v-g_v^*)$ by (1). Thus (2) bounds $2N$ by the average of
$$
 2+8h+2\ell_v+\tfrac23 h b_v+\tfrac13 g_v^*. \tag{4}
$$

Here is the full error estimate. Write $K=13h-84+2\ell_v$. By (2), $B_v\le2h$ and $N\ge43$, we have $W_v\le K-2m$. The triangle-free graph on the $t_x$ contacts gives $e_x\le\lfloor t_x^2/4\rfloor$. Also $m\ge e_x+h-t_x$ since each omitted vertex of $Q[P]$ has degree at least two and each lost edge accounts for at most two incidences. A positive contribution needs $t_x\ge7$, is even, and satisfies
$$
 W_v\le K-2h-2t_x+4,\qquad
 g_x\le K-2h+6-W_v-2t_x. \tag{5}
$$
It uses at least $t_x-2$ units of $W_v$. At $t_x=7,8$ its size is at most 2, 6 respectively.

| $h$ | $b_v$ | max $\ell_v$ | max $K-2h$ | bound on $g_v^*$ | bound on three times (4) |
|---:|---:|---:|---:|---:|---:|
| 8 | 2 | 4 | 12 | 0 | 254 |
| 8 | 1 | 6 | 16 | 2 | 252 |
| 8 | 0 | 8 | 20 | 6 | 252 |
| 9 | 1 | 2 | 19 | 2 | 254 |
| 9 | 0 | 3 | 21 | 6 | 246 |
| 10 | 0 | 0 | 26 | 8 | 254 |

For $K-2h\le12$ a contribution would give $W_v\le2$. Up to 19 there can be at most one contribution since $W_v\le9$, and at $t_x\ge8$ the second bound in (5) gives at most 3, hence at most 2. Up to 21 there can be at most two. With two, $W_v\ge10$ forces $t_x=7$ for both by (5). With one, $t_x\ge9$ gives at most 2 and the other sizes already suffice. At 26 there are at most three. With three, $W_v\ge15$ gives at most 2 each by evenness. With two, either both have $t_x=7$ or $W_v\ge11$, giving at most 4 each for $t_x\ge8$. With one, $t_x\ge9$ gives at most 7 and hence at most 6.

Every entry in the last column is less than $3\cdot86$, contradicting $N\ge43$. This proves the upper bounds.

## 3. A 45-vertex input for the separator bound

On $\mathbb Z/45$ join differences $\pm1,\pm3,\pm5,\pm12,\pm19$. The difference set is sum-free by addition, so the graph is triangle-free. Here is a paper check of the independence bound, also checked by two enumerations in [check.mjs](check.mjs).

Suppose eleven points are independent. Each cyclic gap is at least two, and an odd gap is at least seven. There must be one or three odd gaps by parity and the total 45.

With one, cut there and halve the other gaps. This puts eleven points in $[0,19]$ avoiding differences 6 and 13 (original differences 12 and $45-19$). Each residue modulo six holds at most two. At least three of the four length-three classes must use both ends. Two consecutive such classes give difference 13.

With three odd gaps $7+2x_i$, halve the even runs between them. Their spans $L_i$ and counts $n_i$ satisfy $\sum(L_i+x_i)=12$, $\sum n_i=11$. No span equals six. Across a gap $7+2x$, distances from the two facing ends cannot sum to $d=6-x$, by the forbidden 19. When all spans are at most five we have
$$
 n_i+n_j\le d+1+(L_i-d)_++(L_j-d)_+.
$$
Indeed the selections in $[0,d]$ are disjoint after reflecting one, with the same bound by direct counting if $d<0$. For $d<0$ the right side is $L_i+L_j+1-d\ge L_i+L_j+2$. The excess terms sum to at most $x$ by $L_i+L_j+x\le12$ and each span at most five. Summing gives $22\le21$.

Otherwise there is one long run of span $L\ge7$. Let the other spans be $R,S$, the parameters flanking $L$ be $x,y$, and the opposite parameter $z$. Distances $A,B$ from the two short runs' ends facing the long run forbid, measured from its left, the sets $6-x-A$ and $L-6+y+B$. Both lie in $[0,L]$ since $R+S+x+y+z=12-L\le5$. They overlap in at most one point since overlap requires $a+b=R+S+z$ for $a\in A,b\in B$. Counting these exclusions with the long run's points gives $L+1\ge10$. For $L=12$ the short runs are singletons and the long run holds at most seven by residues modulo six. For $L\le11$ it holds at most six, so $R+S\ge3$ and $L=9$. Equality forces all gap parameters zero, both short runs full and their forbidden union $[3,6]$. The long run must be $\{0,1,2,7,8,9\}$, violating difference six.

[37]: https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Incidence.md
[39]: https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Interface.md
