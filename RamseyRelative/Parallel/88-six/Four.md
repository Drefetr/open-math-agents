# A forced-four bound at rank eleven

Use [the ambient convention](README.md). The following statement can be used independently.

**Lemma.** Suppose an induced domain $H$ is unsignable, $\rho(H)\le11$, and every safe eleven-set in $H$ contains a fixed four-set $J$ inducing at least two edges. If at most one vertex has degree eleven in $H$, then $|H|\le45$.

**Application to $p=10$.** Fix the six representatives $F$ in $U$. At least ten four-subsets of $F$ induce at least two edges.

* At degree at least four take the centre and any three others. With a pentagon use its five four-subsets and the remaining point with each consecutive triple.
* Otherwise the graph is bipartite with maximum degree at most three. It cannot split into independent triples. In the connected case the bipartition is $2+4$, and there is a degree-three point on the small side since there are at least five edges. Its star leaves an edge on the two unused points by connectedness. In the disconnected case a component of size five can be balanced with the isolate, since a four-leaf star is excluded. A component of size four can be balanced unless it is a three-leaf star with an edge left over. Components of size at most three can be balanced by orienting the odd components alternately. For a three-leaf star plus an edge take the centre with three leaves, two leaves and one endpoint, or one leaf and both endpoints. This gives $1+6+3=10$ choices.

The degree within $U$ is at most eleven because a neighbourhood is ambient-safe. Degree eleven in $H=G[W\cup J]$ requires all neighbours in $U$ to survive. That neighbourhood is a top, so its intersection with $F$ must be exactly $J$. Each such vertex therefore counts in at most one restriction and consumes four incidences from the six representatives. There are at most $66/4$ such vertices in total. Some eligible $J$ thus has at most one. This $H$ is unsignable by [§2](README.md) and has order $M(10)+1\ge46$ by [61 §3][61]. The lemma excludes it.

## 1. Retaining the actual degrees

Take an edge-minimal unsignable subgraph $Q$ of $H$, on its support. Write $q$ for its support size and $N=|H|$. We use [61 §1][61] and the intrinsic witness theorem as in [77 §1](../77-synthesis/Bridge.md). For $v$ on the support put $P=N_Q(v)$, $h=|P|$, $m_v=|E(Q[P])|$. Thus

$$
h\ge8,\qquad 2\sum_v m_v\ge3\sum_v h_v,\qquad
\sum_v(h_v-8)\ge16.
$$

The first estimate extends a signing across a link on at most seven vertices. For the second, the triangle-edge incidence matrix has trivial real kernel by minimality, so there are at least as many triangles as edges. The third is the prior intrinsic excess bound. Minimality concerns $Q$ alone.

Let $d=d_H(v)$ and $b$ count neighbours in $H$ joined to $v$ by ambient bare edges. Thus $h+b\le d\le11$. Write $L$ for points outside $P+v$ in $H$ extending $P$ in ambient safety, and $\ell=|L|$. Write $c_x$ for the number of contacts of $x$ into $P$ in $H$, and put $W_v=\sum_{x\notin P+v}(c_x-2)_+$. This sum uses **all** contacts. A nonextension costs a bare contact or two marked contacts. Weighting bare contacts twice and others once therefore pays both the two units per nonextension and $W_v$. Summing the available weights from $P$ gives

$$
 2(N-1-h-\ell)+W_v
 \le \sum_{u\in P}(d_u+b_u-1)-2m_v.
$$

Indeed the spokes to $v$ are marked and internal edges of $Q[P]$ use both ends. Summing over $v$, each $u$ occurs $h_u$ times. Consequently

$$
 2Nq+\sum_v W_v \le \sum_v B_v,\qquad
 B_v=2+(d_v-2+b_v)h_v+2\ell_v. \tag{1}
$$

## 2. Three types of extensions

Call a point type R if $J\subseteq P$, type T if three labels belong to $P$ and the fourth is an ambient bare neighbour of $v$. All others are ordinary. A bare neighbour has no edge to any other neighbour. As $J$ has at most one isolate, an ordinary point misses a label outside both $P$ and its bare neighbours. This includes $v\in J$, when the missing label can be $v$ itself.

Delete that label for an ordinary point, or the bare label for T. The remaining domain has ambient rank at most ten and retains $P$. With $b'=b$ in the ordinary case and $b'=b-1$ for T, [61 §1][61] gives the following bounds, including one possible lost extension.

| $h$ | $b'$ range | $\ell$ at most |
|---|---|---|
| 8 | 0 to 2 | $9-2b'$ |
| 9 | 0 to 1 | $4-b'$ |
| 10 | 0 | 1 |

If the deleted label is $v$ itself, any bare neighbours still lie in the domain and retain their noncontacts with $P$. The same counting argument therefore applies. For clarity, with slack one the extensions form a clique of at most three. A bare neighbour in it forces any conflict with it to be bare, leaving at most two vertices. With slack two the extensions have independence at most two, hence order at most eight by $R(3,4)\le9$ applied to the complement. A bare neighbour rules out at most two by bare contact, leaving at most three more besides itself. With two bare neighbours, every other extension must conflict with one of them by a bare edge. At most one hits the first alone and at most one hits the second alone, by adjoining two such nonadjacent points with the other neighbour. Each bare star has at most two leaves, allowing at most two further extensions in total. These bounds apply before adding the one possible loss.

For type R the original slack is $s=11-h$. The graph on $L$ has independence at most $s$, since independent extensions can be taken together. For $s=0,1,2,3$ its order is bounded by $0,3,8,19$ respectively, using $K_4$-freeness and the elementary Ramsey bounds $R(3,4)\le9$ and $R(4,4)\le20$. The former follows by degree parity on nine vertices, the latter by the usual binomial recursion. For $b>0$ count the $b$ bare neighbours, then at most $bs$ other extensions having a bare contact to one of them. The rest extend $P$ together with all $b$ bare neighbours individually, since each bare neighbour misses $P$. They have independence at most $s-b$. In particular we can use

| $h$ | bounds for $\ell$ in order $b=0,\ldots,11-h$ |
|---|---|
| 8 | 19, 12, 11, 12 |
| 9 | 8, 6, 6 |
| 10 | 3, 3 |
| 11 | 0 |

## 3. Charging common witnesses

With $R_v,T_v$ the type indicators and $e_v=[d_v=11]$, substitution in the two tables gives

$$
 B_v+3(h_v-8)\le92+12R_v+4T_v+18e_v. \tag{2}
$$

All type R and T vertices are outside $J$ and see all of $J$. They are pairwise nonadjacent since $J$ contains an edge and the host is $K_4$-free. Thus at an R vertex every other such vertex lies outside $P+v$ and has at least four contacts to $P$. At a T vertex it has at least three. For their counts $r,t$,

$$
 \sum W_v\ge(2r+t)(r+t-1),\qquad
 12r+4t-(2r+t)(r+t-1)\le24.
$$

Indeed with $n=r+t$ the expression is $5n-n^2+(9-n)r$. At $n\le9$ it is at most $14n-2n^2\le24$ for integer $n$, and beyond nine it is negative. Summing (2) and applying (1) gives $2Nq\le92q+24+18-48<92q$, proving the lemma.

[Trace88.lean](Trace88.lean) proves (2), the overlap inequality and the sum conclusion under the displayed numerical hypotheses. [check.py](check.py) also checks the selection of $J$ by two finite enumerations.

[61]: https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/Rank.md
