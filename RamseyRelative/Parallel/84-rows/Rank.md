# A rank-eleven deficit from exchanges at a top

**Theorem (paper).** Let $D$ be a vertex set in a finite $K_4$-free graph. If $\rho(D)\le11$ and the induced graph on $D$ has no edge signing splitting every triangle, then
$$
                               |D|\le51.
$$
This does not require a first failure, optimization, or induction. All prohibitions below use the original graph. The bound $M(11)\ge52$ is checked separately in [Checks](Checks.md).

## 1. A weighted contact inequality for any top

Let $S$ be any top in a domain, and $X$ any subset of the domain outside $S$. Write $w_S(x)$ for the number of neighbours of $x$ in $S$ plus the number of bare neighbours there. Thus bare edges count twice. Then

$$
              \sum_{x\in X} w_S(x) \ \ge\ 4|X|-2|S|.                 \tag{1}
$$

Call $u\in S$ available to $x$ when $(S-u)+x$ is safe. Charge one unit at every available $u$, with a second unit if $xu$ is bare.

* Each $u$ receives at most two units. All points using it are adjacent to it since $S+x$ is forbidden and every new prohibition must use $u$. They are pairwise adjacent, since two nonadjacent ones could replace $u$ together. With $u$ this is a clique, so there are at most two such points. If one uses a bare edge it is the only one.
* Each $x$ sends at least $4-w_S(x)$ units. Weight below two cannot block it. At weight two there is either a bare contact or a triangle with both other vertices in $S$. These give two units at one vertex or one at each of two. At weight three a bare contact leaves just one other neighbour, so removing the bare contact suffices. With three marked contacts the neighbours in $S$ span at least one edge and no triangle, by $K_4$-freeness. One vertex covers all their edges. Removing it suffices.

Summing gives (1). This argument counts actual one-point exchanges and never asks for a deletion witness at a prescribed edge. [Slots84.lean](Slots84.lean) proves (1) from the blocking and pairwise adjacency properties just used.

## 2. Counts inside one witness

Put $n=|D|$ and suppose $n\ge52$. Take an edge-minimal unsignable subgraph $Q$ of $G[D]$. Sum over its $q$ supported vertices only. At each $v$ write

| Symbol | Meaning |
|---|---|
| $P,h$ | $N_Q(v)$ and its size |
| $m$ | number of edges of $Q[P]$ |
| $d,b$ | degree in $G[D]$ and number of ambient bare neighbours in $D$ |
| $T$ | those $b$ bare neighbours |
| $\beta$ | $\sum_{u\in P}(d_u+b_u-11)$ |

We use three witness facts. The first two are from [61, Rank §1](https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/Rank.md). The third is the existing intrinsic theorem used by [77, Bridge §1](../77-synthesis/Bridge.md).

1. $8\le h$, and all $Q$ edges are ambient marked. Indeed every such edge lies in at least two triangles of $Q$ by extension across a single edge. A triangle-free link of size at most seven is bipartite after deleting at most one edge by [39, Interface §2](https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Interface.md). A signing off $v$ would extend by signing the spokes by those two classes, inverting them if necessary to split the exceptional triangle.
2. $2\sum m\ge3\sum h$. In the triangle-by-edge incidence matrix of $Q$, a nonzero real kernel vector would give both signs on every triangle meeting its support. The complement of that support can be signed by minimality. Thus there are at least as many triangles as edges. Each triangle contributes three to $\sum m$.
3. $\sum(h-8)\ge16$ by [`Erdos151.Cap18.project_intrinsic16`](../../../Cap18Research/Lean134/sources/WitnessProject.lean). After relabelling and padding $Q$ by isolates on the host vertex set, minimality and the preceding marked-edge property give exactly [`Witness`](../../../Cap18Research/Lean134/sources/Baseline.lean). Isolates do not enter the excess.

Every domain neighbourhood is safe since each internal edge has the centre as witness and a triangle would create a $K_4$. Hence $h+b\le d\le11$. Symmetry of $Q$ gives
$$
                    \sum\beta=\sum h(d+b-11).                      \tag{2}
$$
The term $d-11$ retains the lost capacity of neighbours of degree below eleven.

Consider the weighted contacts from $P$ to $D\setminus(P\cup\{v\})$. Each $u\in P$ has total weight $d_u+b_u$, of which one goes to $v$. Every edge of $Q[P]$ accounts for two further units in this sum. Therefore the outgoing weight is at most
$$
                            W=10h+\beta-2m.                         \tag{3}
$$

**Full degree.** For $d=11$ take $S=N_G(v)\cap D$ and $X=D\setminus(S\cup\{v\})$. This $S$ is a top. The $P$ part contributes at most $W$ to (1), and each of the $11-h$ other points contributes at most 20, since one of its at most eleven neighbours is $v$. Hence
$$
                     4(n-12)-22\le W+20(11-h).                    \tag{4}
$$

**Lower degree.** Let $L$ consist of the $\ell$ points of $D\setminus(P\cup\{v\})$ individually extending $P$ in safety. Every remaining point costs at least two units in (3), by a bare edge or a triangle. Thus
$$
                     2(n-1-h-\ell)\le W.                          \tag{5}
$$
Write $s=11-h$ and $K(1)=3,\ K(2)=8,\ K(3)=17$. When $d<11$ we have $1\le s-b\le3$ and
$$
                     \ell\le b+bs+K(s-b).                          \tag{6}
$$
Indeed $T\subseteq L$ is independent and anticomplete to $P$. For each $t\in T$, its ambient bare neighbours in $L$ are independent, so they can all extend $P$ together and number at most $s$. Remove $T$ and the union of those bare neighbour sets from $L$. Each remaining point extends $P\cup T$, as a triangle using it and a member of $T$ would need an edge from that member into $P\cup T$. Any independent subset of those points extends $P\cup T$ simultaneously, so has size at most $s-b$.

The last order bounds are elementary. A $K_4$-free graph of independence one has at most three vertices. For independence at most two, its complement is triangle-free of independence at most three. On nine vertices each degree in the complement would be three, impossible by parity. Indeed neighbourhoods there are independent and six non-neighbours would contain an independent triple. The six-vertex fact follows by examining three neighbours or three non-neighbours of one point. Finally on eighteen vertices a point has nine neighbours or nine non-neighbours, giving a four-clique or independent four-set by the nine-vertex result or its complement.

## 3. Summing with the degree loss

Set $e=n-52\ge0$. In (4) or (5) subtract the left side from the right. Replace $\beta$ by $h(d+b-11)$ and $2m$ by $3h$ **only in the sum**, using (2) and witness fact 2. This gives a nonnegative upper bound for the total slack. The resulting summands at $e=0$ are bounded as follows. For general $e$ subtract $4e$ in the first line and $2e$ in all other lines.

| Degree | $h$ | $b$ | Bound on $\ell$ | Upper bound at $e=0$ |
|---|---|---|---|---|
| 11 | 8, 9, 10, 11 | $\le11-h$ | unused | $82-2h-h^2$, giving $2,-17,-38,-61$ |
| $\le10$ | 8 | 0, 1, 2 | 17, 12, 11 | $-4,-6,0$ |
| $\le10$ | 9 | 0, 1 | 8, 6 | $-14,-9$ |
| $\le10$ | 10 | 0 | 3 | $-16$ |

For the lower degree lines the expression is $-102+9h+2\ell+h(d+b-11)$. In all cases the upper bound is at most $2-9(h-8)-2e$. Consequently
$$
             0\le 2q-9\sum(h-8)-2eq
               \le 2(52+e)-144-2e=-40,
$$
since $1\le q\le n$. This proves the theorem. [Rank84.lean](Rank84.lean) checks the local bounds and the sum for arbitrary lists satisfying the displayed hypotheses. The proof does not depend on a numerical search.

## 4. The comparison at eleven

The 52-vertex triangle-free graph in [Checks](Checks.md) gives $M(11)\ge52$. Every unsignable domain of rank at most eleven therefore has at least one unit of deficit at budget eleven. In a signable host keep all bare edges and one sign of marked edges. There is no surviving triangle, and an independent set in this graph is safe in the host. This proves the unrestricted $K_4$-free comparison at eleven, extending the through-ten result of 61. In particular a least failing cap would be at least twelve.

## 5. Two smaller budgets (paper only)

For completeness the same count improves the earlier upper bounds at budgets nine and ten to **29 and 39**, respectively. This is optional for the separator theorem. By the excess and $h\le d\le r$, a budget below nine is impossible.

Write $r=9,10$ and test orders $n=n_0+e$ with $n_0=30,40$ respectively and $e\ge0$. Replace 11 by $r$ in $\beta$ and (2). The contact upper bound becomes $W=(r-1)h+\beta-2m$. For $d=r$ the full inequality is
$$
                4(n-1-r)-2r\le W+2(r-1)(r-h).
$$
For $d<r$ use (5) with this $W$ and (6) with $s=r-h$. After the same two substitutions in the sum, at $e=0$ the full expression is $2r^2+4r+4-4n_0-2h-h^2$, and the lower-degree expression is $2-2n_0+(r-2)h+2\ell+h(d+b-r)$. Here are the resulting bounds in increasing order of $h$ starting at eight.

| $r$ | Full | Lower degree, maximizing over $b$ |
|---|---|---|
| 9 | $2,-17$ | $-4$ |
| 10 | $4,-15,-36$ | $-2,-9$ |

At nine the same bound $2-9(h-8)-2e$ gives total at most $60-144$. At ten use $4-12(h-8)-2e$. For $e=0$ its total is at most $160-192$. For $e=1$ it is at most $82-192$, and for $e\ge2$ at most $-192$. All are negative. Together with $M(9)\ge39$ and $M(10)\ge45$ from [77, Bridge §1](../77-synthesis/Bridge.md) this gives deficits at least ten and six.
