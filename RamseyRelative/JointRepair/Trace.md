# Crossing covers and a two-copy construction

These are paper proofs. There is no assumption of a signing or edge minimality in the crossing-cover theorem.

## 1. Statement

Use [65 §1][65]. Let $G$ be a finite simple $K_4$-free graph. A safe set avoids bare edges (edges in no triangle) and triangles. Assume its maximum size is at most $C$. Put $M(r)=R(3,r+1)-1$, $M(0)=0$ and $\Delta(r)=M(r)-M(r-1)$ for $r>0$. Assume every $K_4$-free graph of safe cap $r<C$ has order at most $M(r)$. This supplies only an order bound.

Partition the host into $U,V$ and $s$ remaining points. The ambient ranks $a,b$ of the two blocks are their maximum safe sizes using the marks of $G$. Assume
$$
2\le a\le b,\qquad a+b=C+1,\qquad 0\le s\le a-2.
$$
Call the attaining selections tops. Suppose $d$ listed bare edges or triangles in $U\cup V$, each meeting both blocks, cover all pairs of tops. That means every union of a top from each block contains a listed constraint. Other constraints are allowed. Set $t=a-s$ and $\epsilon=[a<b]$.

**Theorem.** The following suffices for $|G|\le M(C)$.
$$
\boxed{d\le\max\{t+4,\ 2t+1+\epsilon\}.}
$$
In particular at $s\le a-4$ one can use nine constraints, or ten at unequal ranks. The conclusion allows a new triangle-free graph at the original order by restricting an extremizer. Sections 2–3 also work for a cover by products of top subfamilies with a common point in each factor, as in [39 §2][39].

**Seven constraints.** At $d=7$ a failure requires $s=a-2$, $a\ge13$, and
$$
 |G|=M(C)+1,\qquad M(C)=M(a-1)+M(b-1)+a+5.
$$
The seven constraints are vertex-disjoint. Sections 4–5 give the remaining order patterns and signing restrictions. There is no proof here that every failure has a cover of the required size.

## 2. Order and traces

We may work with $C\ge13$ by [104][104] and [111 §1][111]. Thus $b\ge7$. Write
$$
 c_U=|U|-M(a-1),\qquad e_U=M(a)-|U|
$$
and similarly for $V$ at $b$. The deficits $e_U,e_V$ are nonnegative. Intrinsic safety after restriction implies ambient safety since every selected edge with a surviving witness was marked in $G$.

The ordinary merge in [110 §1][110] gives $M(p+q)\ge M(p)+M(q)+p+1$ for $1\le p\le q$, $q\ge3$. Apply this at $(a-1,b)$ and $(a,b-1)$, sorting inputs as needed. A failure forces
$$
 c_U\ge t+1+e_V,\qquad c_V\ge t+1+\epsilon+e_U.                 \tag{1}
$$
Indeed the respective bonuses are $a$ and $a+\epsilon$. If $a\ge4$, [107 Reuse §1][107] also gives
$$
 M(C)\ge M(a-1)+M(b-1)+a+5,\qquad c_U+c_V\ge t+6             \tag{2}
$$
where the second inequality assumes failure. Both input ranks are at least three. The unequal construction is a paper input. The [balanced case][107b] is proved in Lean.

The trace of a top consists of the indices whose entire part in that block it contains. In the product version use membership in the corresponding factor. Let $h_U,h_V$ be the minimum hitting sizes on indices. Traces on opposite sides intersect. Thus every $U$ trace has size at least $h_V$, while some $U$ trace avoids any prescribed $h_U-1$ indices. Also, deleting one representative per hitting index destroys all tops, so smaller-cap comparison gives
$$
 c_U\le h_U,\qquad c_V\le h_V,\qquad h_U+h_V\le d+1.        \tag{3}
$$

Suppose $c_U+c_V=d+1$ at failure. In $U$ set $c=c_U$, $k=c_V=d+1-c$. Then $h_U=c,h_V=k$. Every top uses at least $k$ indices and every $k$-subset occurs as an exact trace by avoiding its complement. Every $c$ indices hit. Two parts on this side cannot share a point since taking both indices in a $c$-set would save a vertex in the deletion argument. This uses $c\ge3$ from (1). The same facts hold on $V$ with $c,k$ exchanged.

Choose a representative in each part on $U$ and write $F$ for the set of representatives. Since $k\ge3$, every triple of $F$ lies in a top. Thus $G[F]$ is triangle-free and all its edges are marked in $G$. In particular $F$ itself is ambient-safe. This argument works for every choice of representatives.

## 3. One site from either independence bound

Under the preceding equality hypotheses, **if $k\ge c$ then $e_U\ge1$**. Add a fresh site to $G[U]$ as follows.

* If $G[F]$ has an independent $c$-set, use that set as the neighbourhood. All new edges are bare and this row hits every top.
* Otherwise use **all of $F$** as the neighbourhood. It induces no triangle, so the new host is $K_4$-free. Any old edge marked by a new triangle was already marked in the ambient host. Consequently the old part of every intrinsically safe selection is ambient-safe. Every top contains at least $k\ge c$ representatives, hence an edge of the row, and cannot take the site.

Both hosts have safe cap at most $a<C$, giving $|U|+1\le M(a)$. The full row requires comparison for $K_4$-free hosts at the smaller cap.

Now suppose $d\le2t+1+\epsilon$. Equations (1) and (3) force equality throughout, $e_U=e_V=0$ and $(c_U,c_V)=(t+1,t+1+\epsilon)$. The attachment contradicts $e_U=0$. If $a\ge4$ then (2) and (3) also exclude $d\le t+4$. If $a\le3$ then $\epsilon=1$ and $t+4\le2t+2$. This proves the theorem.

## 4. Seven constraints

Suppose $d=7$ at failure. Section 3 forces $t=2$. First exclude $a\le3$ without using (2). Then $\epsilon=1$, $h_V\ge4$ and $c_U\ge3$. Every four indices hit the $U$ tops and every $U$ trace has size at least four. Choose one representative per index. Every four indices have at least three distinct representatives by the deletion bound. Thus no representative occurs three times and there cannot be two repeated pairs. A top of size at most three could cover four indices only by including the unique repeated representative. That point would hit all tops, impossible.

Now (2) and (3) force $c_U+c_V=8$ and equality in the order bound of (2), since $|G|=M(a-1)+M(b-1)+a+6$. Section 2 applies. Up to swapping equal ranks, the possibilities are

| Ranks | $(c_U,c_V)$ | $(e_U,e_V)$ | $(\Delta(a),\Delta(b))$ |
|---|---|---|---|
| $a=b$ | $(4,4)$ | $(1,1)$ | $(5,5)$ |
| $a=b$ | $(3,5)$ | $(2,0)$ | $(5,5)$ |
| $a<b$ | $(3,5)$ | $(1,0)$ | $(4,5)$ |

Indeed (1) gives the cost possibilities. At $(4,4)$ the attachment on both sides forces both deficits positive. Equation (1) then forces equal ranks and both deficits one. At $(3,5)$ we have $e_V=0$ and $1\le e_U\le2-\epsilon$ by the attachment on $U$ and (1). Equal ranks require $\Delta(a)=\Delta(b)$, fixing the remaining entry.

In the unequal case,
$$
 M(C)=M(a)+M(b-1)+a+1.
$$
Since $\Delta(a)=4$, [110, prepared_promote][110] supplies a prepared graph of order $M(a)$ from rank $a-1\ge3$. No prepared graph at $b-1$ can attain $M(b-1)$, since [110, prepared_double][110] would add $a+2$. In particular $\Delta(b-1)\ne4$ since $b-2\ge3$, and $b\ne a+1$.

## 5. Two copies when a majority of labels is compulsory

**Lemma.** Let $H$ be triangle-free of order $n$ with independence number at most $a$. Suppose $F$ is independent, $|F|<2k$, every independent $a$-set uses at least $k\ge1$ members of $F$, and one uses exactly $k$. Then
$$
 M(2a-1)\ge 2n+a-1.
$$

Write that attaining set as $P\cup T$ with $P\subseteq F$, $|P|=k$, $T\cap F=\varnothing$, and put $R=F\setminus P$. Take two copies of $H$. Between their copies of $F$ add all edges except $R_L\times R_R$. Match corresponding copies of $T$. For each $x$ in $T$ or in a fixed $(k-1)$-subset of $P$ add a new vertex seeing exactly the two copies of the **original** open neighbourhood $N_H(x)$. All new vertices are mutually nonadjacent.

Each old point sees an independent set in the opposite copy. Each new row avoids the matching on $T$ and misses $P$ on both sides because $P\cup T$ is independent. Thus any cross pair inside the row would have to use $R$ on both sides, where no edge was added. This proves triangle freedom.

Take an independent selection. Forget the cross edges and replace selected new points by unused copies of their indices. For indices in $T$ the matching guarantees an unused copy. For indices in $P$ the two copies are adjacent as well. The replacements are jointly independent in the disjoint union by the row rule and independence of $P\cup T$. We can ensure that one side uses fewer than $k$ members of $F$.

* If a side initially used no $F$, at most $k-1$ replacements can enter $F$ there.
* If both sides used $F$, the cross edges force both selections in $F$ to lie in $R$. All copies of $P$ are free. Send every replacement indexed by $P$ to the left. The right still uses at most $|R|<k$ labels.

That side has at most $a-1$ points, proving the cap. The number of new vertices is $|T|+k-1=a-1$.

**Application.** In any block of §4 with a good signing, the seven representatives are independent in the host. Indeed retain the intrinsically bare edges and either sign of the marks. Each resulting graph is triangle-free with independent sets ambient-safe. Deleting the $c-1$ representatives outside any prescribed $k$-subset leaves order $M(r-1)+1$ at block rank $r$. An independent $r$-set must exist and must use all $k$ surviving representatives. This works for each sign. Every pair survives some such choice and every host edge is retained on at least one side.

At $(4,4)$ a signing on either block gives the lemma with $k=4$, $n=M(a-1)+4$. It yields $M(C)\ge2M(a-1)+a+7$, contradicting §4. Hence both blocks are unsignable. At $(3,5)$ the cost-five block is unsignable since independent representatives would give a five-point row hitting every top, contradicting $e_V=0$. For unequal ranks the cost-three block is also unsignable. Otherwise give two adjacent new sites disjoint independent triples of representatives. Each triple hits every top and the new edges are bare. This gives $e_U\ge2$ against §4.

In every pattern there is now an unsignable host of cap $a$ and order $M(a)$. Use the cost-five block at equal ranks when present. Otherwise use the unsignable $U$ with $e_U=1$ and apply §3. A signing of the enlarged host would restrict to one of $G[U]$. Below nine an edge-minimal unsignable subgraph would have minimum degree eight on its support and positive total excess over eight by [104 §1][104]. This is impossible since every neighbourhood is safe. At ranks nine through twelve the unsignable ceilings $25,36,48,59$ are strictly below achievable orders $39,45,52,60$ by [111, Domains][domains] and [104][104]. Thus $a\ge13$.

## 6. Finite checks

The following controls check the local arguments only. They are unnecessary for the proofs.

* Generate labelled triangle-free graphs by adjoining each point on every independent row in the preceding graph. Among 133,501 graphs on seven points, the full-row branch of §3 is needed in 0 cases at $c=3$ and 13,842 at $c=4$. Check each independent row chosen in the first branch against every $(8-c)$-subset and in the other branch check that each such subset spans an edge.
* For each $1\le d\le9$ and $d/2<k\le d$, take $F=[d]$ and $P=[k]$. Enumerate every ordered pair of subsets $A,B$ of $F$ allowed by the cross edges of §5. For each subset $J$ of the first $k-1$ labels, when both old subsets are nonempty add $J$ on the left. Otherwise add $J\setminus A$ on the left and $J\cap A$ on the right. All 677,717 cases increase the total count by $|J|$ and leave one count below $k$. The matching on $T$ is separate.

[39]: https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/README.md
[65]: https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md
[104]: https://github.com/Drefetr/open-math-agents/blob/d2b64b32bedccd8a65608d0287894ad26fda9eeb/RamseyRelative/Parallel/104-deficit/README.md
[107]: https://github.com/Drefetr/open-math-agents/blob/b5aa8ef152de1347b0387403227c4d233e8f4421/RamseyRelative/Parallel/107-balanced/Reuse.md
[107b]: https://github.com/Drefetr/open-math-agents/blob/b5aa8ef152de1347b0387403227c4d233e8f4421/RamseyRelative/Parallel/107-balanced/README.md
[110]: https://github.com/Drefetr/open-math-agents/blob/c49d28aa29e230de06c724853e5eb024c332f4fe/RamseyRelative/Parallel/110-prepared/README.md
[111]: https://github.com/Drefetr/open-math-agents/blob/59ed764c1523e9e9c515f25aff42139b4d8ed626/RamseyRelative/Parallel/111-synthesis/Bridge.md
[domains]: https://github.com/Drefetr/open-math-agents/blob/59ed764c1523e9e9c515f25aff42139b4d8ed626/RamseyRelative/Parallel/111-synthesis/Domains.md
