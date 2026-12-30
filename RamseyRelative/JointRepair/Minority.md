# Minority triangles and the two-centre return at fourteen

**Theorem.** Let $A$ be a finite simple $K_4$-free graph admitting a good signing. Suppose that **in every good signing**, each marked edge is the unique edge of its sign on some triangle. If $A$ has a triangle, then

* it has at least 54 marked edges, independently of the cap
* if its intrinsic safe cap is at most twelve, it has at most 64 vertices.

Consequently a least-cap failure at $C=14$ admits neither of the nine-vertex deletions in [111, LossNine §1](../Parallel/111-synthesis/LossNine.md). This is a statement about the ambient and full-hit hypotheses there. It does not establish a general two-rank gain of nine.

An edge is marked if it lies in a triangle, bare otherwise. A safe set contains no bare pair and no triangle. A good signing assigns one of two signs to each mark and splits every triangle. Throughout the counting argument use the markings of $A$, including on restrictions. Every neighbourhood is safe by clique freedom.

The proof uses the checkpoint [59ed764](https://github.com/Drefetr/open-math-agents/commit/59ed764c1523e9e9c515f25aff42139b4d8ed626). Sections 2–4 adapt [104 §§1–3](https://github.com/Drefetr/open-math-agents/blob/d2b64b32bedccd8a65608d0287894ad26fda9eeb/RamseyRelative/Parallel/104-deficit/README.md) and [104, Thirteen §§1–3](https://github.com/Drefetr/open-math-agents/blob/d2b64b32bedccd8a65608d0287894ad26fda9eeb/RamseyRelative/Parallel/104-deficit/Thirteen.md). We give the counts here because our subgraph is signable, can have degree seven and has no assumed lower bound on total degree excess.

## 1. A minimal signed subgraph

Suppose there is a mark. Among nonempty edge subsets of the marked graph choose a smallest $K$ admitting a signing of all its edges splitting its triangles, with **every edge** a minority somewhere in every such signing. In this minimization sign even an edge that has lost all its tips, meaning common neighbours of its endpoints. Such an edge cannot satisfy the minority condition. The full marked graph qualifies. Write $S$ for the vertex support. In this section all triangles, degrees and links are in $K$.

No nonempty proper subset of edges can be signed so that every touched triangle already has both signs. Indeed the blank graph admits a signing by restriction. Each signing of it extends, and a blank edge can be minority only in an all-blank triangle. This contradicts minimality. Every edge has at least two tips. If it has just one, every signing after erasing it extends, and the erased edge must be minority on its unique triangle in every extension. All remaining edges must therefore be minority elsewhere, again violating minimality.

The triangle versus edge incidence matrix has independent columns over the reals. The signs of any nonzero kernel vector split the touched triangles, forcing full support. On each triangle the minority entry then has absolute value equal to the sum of the other two absolute values. An edge of smallest magnitude could never be minority. With
$$
 P_v=N_K(v),\quad h_v=|P_v|,\quad m_v=|E(K[P_v])|,
$$
we obtain
$$
 I=\sum_{v\in S}(2m_v-3h_v)
   =6(\#\text{triangles of }K-|E(K)|)\ge0. \tag{1}
$$

**Spoke recolouring.** Each link $K[P_v]$ is triangle-free of minimum degree at least two. It cannot be bipartite. Nor can it have two distinct edges whose individual deletion makes it bipartite. In either case take any signing of $K-v$ splitting its triangles and fix any retained edge $e$. Bipartition the link, if necessary ignoring one such link edge $f\ne e$. Give opposite spoke signs to the classes, reversing the signs if needed to split the triangle on $f$. This extends the signing. At $v$ the edge $e$ cannot be minority since its two spokes, if present, have opposite signs. Thus every retained edge is minority already in $K-v$, a smaller nonempty qualifying graph.

It follows that $h_v\ge7$ and that $m_v\le9$ when $h_v=7$. Indeed a shortest odd cycle is induced. Through six vertices there must be a pentagon, possibly with one extra vertex joined to two nonconsecutive cycle points. Any cycle edge can be the only monochromatic edge of a two-colouring of the pentagon. If the extra vertex is present, choose any edge off the short path between its neighbours and extend the colouring. At seven vertices a shortest seven-cycle gives just seven edges. With a pentagon, ten edges require two adjacent extra vertices seeing disjoint independent pairs on the cycle. Up to symmetry these pairs are $02$ and $13$. Colour $0,1,2,3$ alternately and give each extra vertex the colour opposite its cycle neighbours. Either $34$ or $40$ can be the only monochromatic edge, impossible.

For larger $h=h_v$, a shortest odd cycle of length $k$ gives
$$
 m_v\le k+(h-k)(k-1)/2+\lfloor(h-k)^2/4\rfloor
 \le 1+\lfloor(h-1)^2/4\rfloor . \tag{2}
$$
Use independence of each outside vertex's contacts on the cycle, Mantel on the rest and $k\ge5$.

**Size of the support.** No partition of $S$ into two triangle-free sets exists. Signing within parts versus across them would split every triangle while no crossing edge could be minority. In particular the nonneighbours of each $v$, excluding $v$, contain a triangle since its link is triangle-free. Also every link of order $h$ has minimum degree at most $2h/5$. On a shortest odd cycle of length $k$ an outside vertex has at most two contacts. Otherwise consecutive contacts around the cycle have gaps at least two, with an odd gap of length at most $k-4$, giving a shorter odd cycle. Sum the degrees on the cycle to get at most $2h$.

By (1) some vertex has degree at least eight. If $|S|\le12$ this vertex has degree eight and exactly three nonneighbours forming a triangle. Each link vertex sees at most two of those three, hence has link degree at least $7-1-2=4$, impossible since $4>2h/5$ for $h=8,9$. At $|S|=13$ the same argument excludes degree nine, and larger degrees leave fewer than three nonneighbours. Thus the degrees are seven and eight. Their contributions to (1) are at most $-3$ and $2$ respectively, so at least eight vertices have degree eight. Choose a vertex of degree eight. Its four nonneighbours include a triangle, so each link vertex sees at most three of the four. Each has link degree at least three, and at least four if it has degree eight in $K$. There are at least three such neighbours since only five vertices can have degree seven. This gives link degree sum at least 27, contradicting (2).

At order fourteen every degree is at most ten. For degrees seven through ten the upper bounds on $2m_v-3h_v$ are $-3,2,7,12$. By (1),
$$
 0\le I\le -3\cdot14+5(2|E(K)|-7\cdot14).
$$
Thus $|E(K)|\ge54$. At order fifteen, at most 53 edges would force fourteen sevens and one eight, violating (1). At larger orders minimum degree seven suffices. This proves the first assertion.

## 2. Extension and exchange counts at cap twelve

Now suppose $A$ has order $N$ and safe cap at most twelve. Every degree in $A$ is at most twelve. At $v\in S$ abbreviate $P=P_v$, $h=h_v$, $s=12-h$, $m=s+1$. Write $b_u$ for bare degree in $A$, $b=b_v$ and $H=\sum_{u\in P}b_u$. Thus $b\le s$ and $H\le5h$.

Outside $P\cup\{v\}$ let $\ell$ count individual safe extensions of $P$ and let $Z$ consist of the $z$ points with no contact to $P$. The $b$ bare neighbours of $v$ are independent centres in $Z$. Each has at most $s$ bare neighbours among the extensions, since these leaves are independent and can take $P$ together. At most $s-b+1$ are exclusive to that centre among the bare stars, by taking all other centres as well. Unhit noncentres among the extensions have independence at most $s-b$ by adjoining the centres and $P$. Counting the hit noncentres by incidences and using the Pascal bound on $R(4,s-b+1)$ yields
$$
 b\le z\le\ell\le B(s,b)
 =b+\lfloor b(2s-b+1)/2\rfloor+\binom{s-b+3}{3}-1.
$$
Replace $B(5,0)$ by 44. Among the extensions any point has at most twelve neighbours and its nonneighbours have independence at most four. The bounds $R(4,3)\le9$, $R(4,4)\le18$, $R(4,5)\le32$ follow from the triangle-free bounds below and the Ramsey recurrence.

Use edge weight two for bare edges and one for marks. On $Z$ the weight is at least $2f_s(z)$, where $f_s$ is the triangle-free edge floor at independence cap $s$. Indeed restrict a good signing of $A$ and count the two sides with bare edges retained on both. Independent sets on each side can take $P$. To compute the floors start with $f_0(0)=0$. For each positive $s$ take the least nonnegative integer $a$ admitting $z$ degrees summing to $2a$ with $0\le d\le\min(s,z-1)$, all previous indices available and
$$
 za\ge\sum_d (d^2+f_{s-1}(z-1-d)).
$$
The sum uses the degree list with multiplicity. Deleting a closed neighbourhood lowers the cap by one and removes exactly the sum of the degrees of the neighbours. Sum over centres to obtain the test. Stop at the first impossible size by heredity. The last available orders through $s=5$ are $0,2,5,8,13,18$.

**Assignments.** At each outside point $x$ write $a_x,t_x$ for the bare and marked contacts to $P$. The following rules request units at positions of $P$, with total $j_x$.

* A sole contact requests one there. One bare and one marked contact request one at the bare endpoint.
* With only marked contacts, two adjacent contacts request one at each. Three inducing a path request one at the middle. Three inducing a single edge request half at each end of that edge.
* All other cases request zero.

Realize integral requests and round the halves as in 104 §2. For each isolated third contact $y$ make a multigraph on $P$ with one edge between the other two contacts per requester. It has $n\le9$ edges since $y$ already sees $v$ and at least two link neighbours, none requesters. At each endpoint take a largest independent group of its incident requesters. In total at least $n$ assignments result. For incidence degrees at most four, triangle freedom in each neighbourhood gives at least half at each position. Otherwise take a position of degree $d\ge5$. It supplies at least two and its neighbours together supply at least $d$ by taking the parallel classes, independent by clique freedom. Those neighbours have degree sum at most $n$ since the underlying graph is triangle-free. Now $2+d\ge(d+n)/2$, and the other positions have degree at most $n-d\le4$.

The assigned family $X_u$ at $u$ works simultaneously with $P-\{u\}$. It lies in the safe neighbourhood of $u$. Each requester works individually after removing $u$. A triangle with two requesters would require an old vertex outside the neighbourhood of $u$ by clique freedom. A bare requester cannot meet another requester. Otherwise such an old vertex could only be an isolated third contact shared by two members of the same independent group. Thus $|X_u|\le m$.

Set
$$
 R=\sum_x(3a_x+t_x+j_x+2[P+x\text{ safe}]+2[x\in Z]-4),
 \qquad D=mh-\sum_u |X_u|,\qquad T=mh-\sum_x j_x+R .
$$
Each summand of $R$ is nonnegative by the rules. In particular a nonextension with no bare contact needs an edge among its marked contacts. Hence $T\ge D+R\ge0$. If $B_1,B_2$ count points assigned once and twice, then
$$
 2B_2=mh-D-B_1,\qquad H\le B_1+R. \tag{3}
$$
Indeed $H=\sum_x a_x$, since edges within $P$ and spokes are marked. A single bare contact is either assigned once or has slack at least one. At least two bare contacts give slack at least their number.

## 3. Using the same no-contact set at every position

For each $u$, every safe subset of $Z\cup X_u$ takes $P-\{u\}$ and thus has size at most $m$. Extend $X_u$ there to a maximal safe row of size $t$ by adding $i$ points from $Z$. Write $c=m-|X_u|$, so $i\le c$ and $t=m-c+i$.

The total deficit $\sum_x(4-w_x)_+$ outside this row in that domain is at most $2t(m+1-t)$, where $w_x$ is contact weight to the row. Here is the exchange argument of 104 §3. Each point is blocked. A single bare edge alone charges two at its position, and with a single mark charges one there. The cases with only marks and weight below four charge the units or halves of §2. At a position use the same independent groups for half charges. A group of size $j\le12$ has independence at least $j/4$ by triangle freedom and the bounds at orders three, six and nine. Thus the charge is at most twice the number that can replace the position together. The simultaneous safety proof in §2 uses only safety of the row and clique freedom. At most $m+1-t$ can replace each position, proving the bound.

Each added point supplies at most $2s$ weight inside $Z$ since its neighbours in $Z$ can take $P$. Therefore the weight between $Z$ and $X_u$ is at least
$$
 4(z-i)-2t(m+1-t)-2si\ge4z-2m-(2s+4)c .
$$
Sum over $u$. Distinct recipients cost at most $24z-4f_s(z)-2b$ by the degree bound, internal weight and the bare contacts to $v$. A duplicated recipient sees at most $s$ points of $Z$ by neighbourhood safety. Thus
$$
 (4h-24)z+4f_s(z)+2b-2mh\le(2s+4)D+2sB_2.
$$
Inserting (3) and $T\ge D+R$ gives
$$
 (s+4)T\ge X=(4h-24)z+4f_s(z)+2b+sH-(s+1)(s+2)h. \tag{4}
$$

## 4. Summation and exact control

We have $\sum_x(a_x+t_x)\le11h-2m_v$ by subtracting the spokes and at least the link edges of $K$. Inserting this and $\sum_x a_x=H$ in the definition of $T$ gives
$$
 8N+4m_v+2T\le8+2(16+s)h+4(\ell+z)+4H .
$$
Sum over $S$. Since $\sum H=\sum h_v b_v$ by reversing the edges of $K$, we may replace $4H$ by $3hb+H$ in the sum. With (1) and (4) this yields
$$
 8N|S|+2I\le\sum_{v\in S} U_v,\qquad
 U_v=8+2(25-h)h+4(\ell+z)+3hb+H-2X_+/(s+4).
$$
Add $5I$ on both sides. Bound the resulting summands on the right by §1, using $m_v\le9$ for $h=7$ and (2) otherwise.

| $h$ | Maximum $U_v$ in the integer ranges | Upper bound on $5(2m_v-3h)$ | Sum |
|---:|---:|---:|---:|
| 7 | $1594/3$ | $-15$ | $1549/3$ |
| 8 | $502$ | $10$ | $512$ |
| 9 | $3292/7$ | $35$ | $3537/7$ |
| 10 | $1322/3$ | $60$ | $1502/3$ |
| 11 | $2058/5$ | $95$ | $2533/5$ |
| 12 | $380$ | $130$ | $510$ |

Every sum is below $520$. Since $I\ge0$ and $S$ is nonempty, $8N<520$. This proves the theorem.

Run the standard-library [arithmetic replay](minority.py) from the repository root.

~~~bash
python3 -B RamseyRelative/JointRepair/minority.py
~~~

It checks the short links with a pentagon fixed, excludes all support degree lists below 54 edges, regenerates the edge floors by minimizing cost at each degree sum, and checks all 132,704 integer rows with $0\le b\le s$, $b\le z\le\ell\le B(s,b)$, $z$ an available floor index and $0\le H\le5h$. Both exact fractions and direct cross multiplication give the strict separation. The graph deductions are paper proofs.

## 5. Consequence at fourteen

Write $M(q)=R(3,q+1)-1$. In a least-cap failure of order $M(14)+1$, suppose a deletion of nine vertices satisfies either the ambient or the full-hit hypotheses of [111, LossNine §1](../Parallel/111-synthesis/LossNine.md). The induced remainder $A$ has intrinsic cap at most twelve. Smaller-cap comparison and two four-point steps give
$$
 M(12)\ge |A|=M(14)-8\ge M(12).
$$
By [111, Domains](../Parallel/111-synthesis/Domains.md), $M(14)\ge73$ and unsignable domains at twelve have at most 59 vertices. Hence $|A|\ge65$ and $A$ is signable. Both gains being four, the edge-criticality result used in 111, LossNine §1 applies to both triangle-free sides of every signing. If a mark were never minority in one signing, deleting it on its side would still hit every triangle and retain every bare pair, contradicting criticality. By the theorem $A$ is triangle-free.

Now [111, LossNine §3](../Parallel/111-synthesis/LossNine.md) applies unchanged. No edge remaining in $A$ can have two original tips, so the nine deleted vertices cover all edges of a minimal unsignable witness in the original graph. The signing argument there contradicts this cover. Thus the loss is at least ten in these two applications at fourteen. Combined with the earlier exclusions, loss nine first remains open at $C\ge15$.
