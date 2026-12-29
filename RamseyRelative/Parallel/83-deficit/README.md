# 83 · Order deficits from simultaneous neighbourhood returns

**A rank-eleven unsignable domain has at most 49 vertices.** There is a triangle-free graph of order 51 at that cap. In a least-cap failure this rules out a 14-cut between unsignable shores, even with marked contacts. In the six-constraint reduction of [65](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md), **the two equal ranks must be at least 13**, so $C\ge25$. The extra step at twelve uses three compulsory points on a restriction of the cost-four block.

Write $M(r)=R(3,r+1)-1$, with $M(0)=0$. A least-cap failure has cap $C$ and order $M(C)+1$, with comparison at every smaller cap. The following bounds concern *any* finite $K_4$-free graph and any induced unsignable domain of ambient rank at most $r$. There is no edge optimization, separator or induction hypothesis in the upper bounds.

| Budget $r$ | Order at most | Certified lower bound for $M(r)$ | Deficit at smaller caps, at least |
|---:|---:|---:|---:|
| 9 | 25 | 39 | 14 |
| 10 | 38 | 45 | 7 |
| 11 | 49 | 51 | 2 |
| 12 | 62 | 58 | 0 |

Rank nine uses one extra density input in §4. The last zero uses smaller-cap comparison. The actual bound there includes $M(12)-62$. Equations (5) and (7) below keep the dependence on the witness, the gap and the returns at arbitrary ranks. The unrestricted comparison remains open.

## 1. One witness and one set of markings

Use the conventions of [77, Bridge](../77-synthesis/Bridge.md). A bare edge lies in no triangle. Safety forbids triangles and bare pairs. A top in $D$ has maximum size $\rho(D)$ under the markings of $G$. Intrinsic safety on $G[D]$ implies ambient safety. A good signing splits each triangle between the two signs. Each side together with bare edges is triangle-free and its independent sets are safe. On a restriction, edges that lose their last witness can be assigned arbitrarily to a sign, with all ambient bare edges kept on both sides.

Take an edge-minimal unsignable subgraph $Q$ of $G[D]$. Write $q$ for its support size, $h_v=d_Q(v)$ on that support and $E_Q=\sum_v(h_v-8)$. We use the following inputs.

* Every edge has at least two triangle witnesses in $Q$, by extending a signing across a single edge. Consequently every spoke is marked even intrinsically in $D$. Adding isolated points gives precisely a `Witness G Q` of [Baseline](../../../Cap18Research/Lean134/sources/Baseline.lean). The theorem `Erdos151.Cap18.project_intrinsic16` of [WitnessProject](../../../Cap18Research/Lean134/sources/WitnessProject.lean) gives $q\ge19$ and $E_Q\ge16$.
* Each link $Q[N_Q(v)]$ is triangle-free and cannot be made bipartite by discarding at most one edge. Otherwise sign $Q-v$ and give opposite spoke signs to the two classes, flipping them to split the exceptional triangle if necessary. In fact its vertex cover number is at least four. A cover of at most three vertices spans at most two edges. At most one is already excluded. Two make a path, and every vertex off the cover sees either only the middle point or a subset of the ends, so the link is bipartite. The bound $h_v\ge8$ is the small-link lemma used in [61, Rank §1](https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/Rank.md). Here is a direct proof. A nonbipartite link on at most seven points has a shortest odd cycle of length seven (then the whole graph is the cycle), or five. In the latter case each of the at most two extra vertices sees at most two, nonconsecutive, cycle vertices. If the extra vertices are nonadjacent, cut the cycle at an edge avoiding the short two-edge path of each such pair. At most four edges are excluded. Colour the resulting path alternately and extend to the extra points. If the two extra vertices are adjacent, their cycle contact sets are disjoint. Take an independent cycle pair containing the contacts of one and avoiding the contacts of the other, prioritizing a two-contact vertex. With only single contacts this is possible since each cycle point has two non-neighbours. Use the pair as one colour class. There is only one monochromatic cycle edge and the two extra vertices can receive opposite colours.
* For $P=N_Q(v)$ write $m_v=|E(Q[P])|$ and for an edge $e$ of $Q$ write $c_e$ for its number of triangle witnesses there. Then
  $$
  \sum_v m_v=\sum_e c_e\ge \tfrac32\sum_v h_v. \tag{1}
  $$
  Indeed the triangle by edge incidence matrix on $Q$ has trivial real kernel. A nonzero kernel vector splits every touched triangle by signs and the remaining edges admit a signing by minimality. Thus there are at least as many triangles as edges. This is the [37 incidence argument](https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Incidence.md) applied solely to $Q$.

Every neighbourhood restricted to $D$ is ambient-safe. For each support point let $b_v,p_v$ count respectively its bare and marked neighbours in $D$, **both with the markings of $G$**. Thus $h_v\le p_v$ and $b_v+p_v\le r$. In particular $r\ge9$ by the excess.

## 2. Extensions of the same row

Fix $v$, put $h=h_v$, $s=r-h$, $b=b_v$, $N=|D|$ and $P=N_Q(v)$. For $x\in D\setminus(P\cup\{v\})$ let $a_x,t_x$ be the bare and marked contact counts into $P$. Let $L$ consist of those $x$ with $P+x$ safe, and $L_0$ of those with no contact at all. Write $\ell=|L|$, $z=|L_0|$. The following table bounds $\ell+z$.

| $s$ \ $b$ | 0 | 1 | 2 | 3 | 4 |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 |
| 1 | 4 | 4 |
| 2 | 13 | 10 | 10 |
| 3 | 26 | 20 | 18 | 16 |
| 4 | 46 | 36 | 31 | 27 | 26 |

Here are the details, including bounds for larger slack. The $b$ bare neighbours $T$ of $v$ lie in $L_0$ and are independent. A bare star in $L$ centred in $T$ has at most $s$ leaves as they are independent and extend $P$ together. Points of $L\setminus T$ with no bare contact to $T$ have independence number at most $s-b$. Any independent set of them can be taken with $P\cup T$, since $T$ is anticomplete to $P$. Hence
$$
 \ell\le b+bs+\binom{s-b+3}{3}-1 .
$$
This uses the elementary Pascal bound for $R(4,s-b+1)$, obtained by splitting into neighbours and non-neighbours of one point. When $b=s$, every other point needs a bare contact to $T$. At most one point per star is exclusive to that star. Two would be independent and could take $P$ and all other centres. Counting incidences gives $\ell\le b+\lfloor(bs+b)/2\rfloor$. At $s=b=2$ we allow **five** extensions. The star count in 61 §1 does not by itself show four. With centres $t_1,t_2$, exclusive leaves $x_1,x_2$ and a common leaf $y$, the bare pentagon $t_1x_1x_2t_2yt_1$ meets those local tests and has independence two. This is a check of the counting step only. We do not rely on the nine- or ten-rank order bounds from that step.

At $s=3,b=2$, at most three points avoid both stars, at most two are exclusive to each, and at most six incidences are available. Thus the star union has size at most five, giving $\ell\le10$ (the table allows eleven). At $s=b=3$ there are at most three exclusives and nine incidences, giving $\ell\le9$. At $s=4,b=3$ the corresponding bounds are three points avoiding the stars, at most two exclusive per star, and twelve incidences, giving $\ell\le15$. In each case exclusives at one centre are independent and can take all other centres.

We have $z\le M(s)$, with $z+1\le M(s)$ if $\ell>z$. Indeed $L_0$ with at most one additional extension has rank at most $s$ since any safe selection there can take $P$. For $s\le5$ the restriction is signable by the witness degree bound. For arbitrary $s$ use smaller-cap comparison when available. Upper bounds at $s=0,1,2,3,4$ are $0,2,5,8,13$. On six points take three neighbours if possible, otherwise take a point and two nonadjacent non-neighbours. On nine points a triangle-free graph without an independent four would have all degrees three by the six-point bound and neighbourhood independence, violating parity. The next bound follows by the Ramsey recurrence. Thus if the bound $U$ on $\ell$ exceeds the corresponding upper bound $A$ on $M(s)$, use $U+A-1$, otherwise $2U$.

## 3. Simultaneous returns at every point of the row

For each $u\in P$ keep $P-u$ and add a family $X_u$ of outside points from $D\setminus(P\cup\{v\})$. We will count the following assignments, counting a point again if assigned to another $u$.

1. A point with exactly one contact in $P$ goes to that contact, regardless of its marking.
2. A point with no bare contact and exactly two marked contacts that are adjacent goes to **both** contacts.
3. For three marked contacts, no bare contact, and a path on the three, assign to the middle point.
4. For three marked contacts, no bare contact, and just one edge $uw$ on the three, request half a unit at each end of that edge. At $u$, group requests by the isolated contact $y$. In each group take a maximum host-independent set of requesting points.

**Return lemma.** $(P-u)\cup X_u$ is ambient-safe. The whole new family is in $N_G(u)$, so internally safe. Each new point sees only marked edges to an independent subset of $P-u$. For a triangle with two new points the old point would have to be outside $N_G(u)$ by $K_4$-freeness. Only the isolated contacts of rule 4 can do this, and at each such contact we chose an independent group. Thus $|X_u|\le s+1$. This is the application of `star_safe` in [Deficit83.lean](Deficit83.lean).

**Loss in rule 4.** Put
$$
 \pi(p)=\begin{cases}
 0 &p\le8,\\
 1 &9\le p\le11,\\
 2 &12\le p\le13,\\
 p &p>13 .
 \end{cases}
$$
At $u$ the total of the half requests is met up to $\pi(p_u)/2$. To see this, the requesting points are marked neighbours of $u$. Colour each by its other edge end $w\in P\cap N_G(u)$. Two of the same colour are nonadjacent by the forbidden $K_4$ on $u,w$ and those two points. If two colours suffice we lose nothing. Otherwise the requesters together number at most $p_u-4$, since $v$ and at least three distinct colours are additional marked neighbours of $u$. Take the disjoint union of the triangle-free group graphs. Its independence number is the sum of their independence numbers. Through four points it is at least half the order, on five it is at least two, on six to eight at least three, and on nine at least four. This proves the displayed allowances. Larger ranks can use any improved bound on this same shortfall.

Let $j_x$ count the units in rules 1–4 **before** the loss, with two halves making one. Set $B_v=\sum_{u\in P} b_u$ and $\Pi_v=\sum_{u\in P}\pi(p_u)$. Then
$$
 \sum_x a_x=B_v,\quad
 \sum_x t_x\le (r-1)h-2m_v-B_v,\quad
 \sum_x j_x\le h(s+1)+\Pi_v/2. \tag{2}
$$
Every edge in $P$ is marked by $v$, and $m_v$ counts only the edges supplied by $Q$. In particular this estimate does not spend edges marked only in $G$ as witnesses in $Q$.

**Point count.** For every outside point,
$$
 4\le 3a_x+t_x+j_x+2{\bf1}_{x\in L}+2{\bf1}_{x\in L_0}. \tag{3}
$$
For extensions the only case needing an assignment is one marked contact. Off $L$, a lone bare contact already scores four by rule 1. Otherwise a bare contact and any other contact suffice. With no bare contact there must be a triangle on $P+x$ through $x$. Rules 2–4 handle $t_x=2,3$ and four marks suffice thereafter.

Let $R_v$ be the sum of the nonnegative differences in (3). Doubling, summing and using (2) yields
$$
 8N+4m_v+2R_v\le
 8+2(4+r+s)h+4(\ell+z)+4B_v+\Pi_v. \tag{4}
$$
Crucially, $B_v$ and $\Pi_v$ have a common source. On summing, their combined contribution is exactly $\sum_u h_u(4b_u+\pi(p_u))$. Applying (1) gives the **domain inequality**
$$
 \boxed{8Nq+2\sum_v R_v+4\left(\sum_v m_v-\tfrac32\sum_v h_v\right)
 \le\sum_v\left[8+2(1+2r-h_v)h_v+
 4(\ell_v+z_v)+h_v(4b_v+\pi(p_v))\right].} \tag{5}
$$
All rows use the same $Q$. This also gives a deficit bound by subtracting the resulting order ceiling from $M(r)$.

### Retaining repeated witnesses

For use with [61, equations (2)–(5)](https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/Rank.md), let $k_x$ count the **$Q$** contacts to $P$ and $e_x$ the $Q$ edges among those contacts. Define $W_v=\sum_x(t_x-2)_+$, $T_v=\sum_x e_x$. Then
$$
 T_v=\sum_{e\in Q[P]}(c_e-1),\qquad
 \sum_v T_v=\sum_e c_e(c_e-1)\ge2\sum_v m_v
$$
by (1) and Cauchy–Schwarz. No other point of $P$ witnesses a link edge. The exact count of $Q$ contacts is $K_v=\sum_{u\in P}(h_u-1)-2m_v$. In particular
$$
 3W_v\ge 2T_v-K_v-\sum_{x:k_x\ge2}(2e_x-4k_x+6)_+.
$$
This follows pointwise using $k_x\le t_x$. Here $e_x\le\min(\lfloor k_x^2/4\rfloor,m_v-h+k_x)$ by triangle freedom and link minimum degree two, counting the edges lost on omitting $h-k_x$ vertices. The first bound follows by summing the degree sums on edges (each at most $k_x$) and using Cauchy–Schwarz.

One can take the smaller right side for $8N$ in (4) and in
$$
 8N\le 8+4(r+1)h+4(\ell+z)-8m_v+4B_v-4W_v. \tag{6}
$$
Indeed $2{\bf1}_{x\notin L}+(t_x-2)_++{\bf1}_{x\in L\setminus L_0}\le 2a_x+t_x$. Use the actual tuple $(a_x,t_x,k_x,e_x,j_x)$ in both tests. For example a double contact witnessing a link edge uses two returns in (3), whereas a common contact set of size $k_x\ge5$ contributes at least $k_x-4$ to $R_v$ as well as $k_x-2$ to $W_v$. One cannot subtract both savings from the same inequality. The uniform numbers below already follow by dropping $R_v$ in (4).

## 4. Evaluation and actual smaller-cap remainders

Use §2, $b\le r-h$ and $p\le r-b$ in (5). The maxima for the summand and a valid decrease $\lambda$ per excess degree are as follows.

| $r$ | $h=8$ | 9 | 10 | 11 | 12 | $\lambda$ |
|---:|---:|---:|---:|---:|---:|---:|
| 9 | 232 | 197 | | | | 35 |
| 10 | 320 | 285 | 238 | | | 35 |
| 11 | 408 | 381 | 334 | 283 | | 27 |
| 12 | 512 | 477 | 438 | 387 | 344 | 35 |

If $A$ is the first entry, $8Nq+\lambda E_Q\le Aq$. In particular $8N<A$ and $(A-8N)N\ge16\lambda$ since $q\le N$. This gives $26,38,49,62$, respectively, before the extra density input at nine. At eleven, $N=50$ would require $400\ge432$. At twelve, order $M(12)-e$ requires $35E_Q\le (512-8M(12)+8e)q$, with the two additional savings in (5) still available. For example $e=0$ forces $35E_Q\le48q$, and $e=1$ forces $35E_Q\le56q$.

**One extra point at nine.** If $N=26$, then $35E_Q\le24q\le624$. The excess is even by the degree sum, so $E_Q=16$ and $q\ge24$. But the `small` field of [WitnessInputs](../../../Cap18Research/Lean134/sources/Witness.lean), supplied by `projectWitnessInputs` in [WitnessProject](../../../Cap18Research/Lean134/sources/WitnessProject.lean), gives $2q<3E_Q$. Its hypotheses hold since $Q$ is minimal and $K_4$-free, all degrees are at most nine and $0<q\le26$. This contradiction gives $N\le25$. This optional refinement is not used for the rank-eleven or cost-four proofs.

Now suppose $r<C$ in a least-cap failure, write $\Delta_j(r)=M(r)-M(r-j)$ and $e=M(r)-N$. All smaller-cap comparisons here use the actual induced subgraph before any rebuilding. If a safe set of $j$ roots can be added to every safe selection on $H\subset D$ disjoint from the roots, then
$$
 e+|D\setminus H|\ge\Delta_j(r)+d_H. \tag{7}
$$
Here $d_H=0$ always works. When $G[H]$ is unsignable one may use **any proved deficit at budget $r-j$**, including $14,7,2$ at nine through eleven. This follows by comparison at that budget. It does not transport a trace to a graph chosen by order.

For $x\in D$ keep an independent family $I$ of $f$ ambient marked neighbours in $D$ and all non-neighbours except $x$ itself. Then $d_D(x)\ge\Delta(r)+f-1-e+d_H$. Some $x$ admits four by the excess and the nine-point argument, so $e\ge\Delta(r)-r+3$. At $r=12$ a return of cost at most $8-e$ leaves a signable domain, since $N-|D\setminus H|\ge50$ by the 58-point example. In particular this holds for $f\ge5+e$.

For a **simultaneous** test take $x$ and all of $I$ as the roots. For each $y\in I$ let $c_{xy}^D$ count the common neighbours in $D$ and choose $f_y$ independent marked neighbours of $y$ outside $N_D[x]$. Delete $N_D[x]$ and for each $y$ delete the remaining neighbours outside this choice. If $o$ is the sum of the latter deletion sizes minus the size of their union, (7) gives
$$
 e+1+d_D(x)+\sum_{y\in I}(d_D(y)-1-c_{xy}^D-f_y)-o
 \ge \Delta_{1+f}(r)+d_H .
$$
The roots form a safe star. No common neighbour of a root edge remains, and no single root has two adjacent retained neighbours. In particular $o$ includes every duplication among the bare rows of the leaves. For one leaf we can retain extra neighbours on both sides. For each $xy\in E(Q)$ let $F_x(y)$ be the maximum size of an independent marked row at $x$ containing $y$. Then
$$
 |E(Q)|(\Delta_2(r)+1-e)+\sum_{xy\in E(Q)}(F_x(y)+F_y(x)+d_{H_{xy}})
 \le\sum_x h_x d_D(x).
$$
Indeed keep both chosen rows with the respective opposite root removed. They are disjoint and avoid the opposite neighbourhoods. Thus the two-root cost is $2+d_D(x)+d_D(y)-c_{xy}^D-F_x(y)-F_y(x)$, and $\sum c_{xy}^D\ge3|E(Q)|$ by (1). Take $H_{xy}$ from both maximizing rows. At $e=0,1$ this tests the same degree distribution as (5), without assuming the remainders are extremizers.

## 5. Three compulsory labels and the cost-four block

**Transfer lemma.** Let $W$ be an induced domain of order $N+1\ge52$, with a three-set $T$ spanning at least one host edge. Suppose every $W-i$ for $i\in T$ has ambient rank at most eleven. If $G[W]$ is unsignable then **at least two vertices of its minimal witness have degree twelve in $W$**.

Indeed $\rho(W)\le12$ and every ambient-safe twelve-set contains $T$. No point of $T$ has degree twelve, since its neighbourhood omits itself. Use $Q$ in $W$ as before. Let $H$ count its supported points of $W$-degree twelve. Call a row shifted if **every** label is in $N_Q(v)$ or is bare-adjacent to $v$. There are $k\le7$ such rows. Their centres form an independent set, by the host edge in $T$ and $K_4$-freeness. Fix an edge of $G[T]$. At every shifted centre both of its ends must be $Q$-neighbours, since the spokes to them form a triangle. In the $Q$ link of either end the complement of the centres is a vertex cover of size at least four, and each endpoint has $Q$-degree at most eleven. This argument is needed only if $k>0$.

In an ordinary row discard a label $i\in T$ outside $N_Q(v)$ that is not bare-adjacent to $v$. In a shifted row discard an endpoint of the fixed edge in $T$. Write $P'=N_Q(v)-i$, $h'=|P'|$, $m'=|E(Q[P'])|$, $s=11-h'$, and $b'$ for the bare neighbours of $v$ in $W-i$. For a centre $v\in T$ choose $i=v$. In every case $b'=b_v$. All extensions and simultaneous returns are counted **inside $W-i$**. There are at least $N-h'-1$ outside points, even if $v=i$. Thus no rank-twelve return is charged as a rank-eleven return.

For contacts from $u\in P'$, bound the number available using the whole $W$ and remove the spoke to $v$ even if $i=v$. Put $D_u=11+{\bf1}_{d_W(u)=12}$, with $b_u,p_u$ measured in $W$. The bare and marked contacts together have the following precise upper bound, summing only the chosen outside points:
$$
 \sum_x (3a_x+t_x)
 \le 10h'-2m'+\sum_{u\in P'}(2b_u+D_u-11).
$$
An omitted bare contact can only reduce the left side. Rule 4 still uses $p_u$ in $W$, so $v$ is counted in its loss proof even when $i=v$. Hence (4) holds with $r=11$, the primed row data and the neighbour term replaced by
$$
 \sum_{u\in P'}\left[4b_u+2(D_u-11)+\pi(p_u)\right].
$$
Enlarge this sum to all $u\in N_Q(v)$ before summing over $v$. This transfers each charge exactly $h_u$ times, independently of which labels were discarded.

Here is the arithmetic after that transfer. Write $J(s,b')$ for the §2 table and $D=D_v$. A row contributes at most
$$
 8+2(15+s)h'+4(m_v-m')+4J(s,b')
 +h_v(4b_v+2(D-11)+\pi(D-b_v))-6h_v. \tag{8}
$$
The $-6h_v$ is valid **in the sum** by (1). For an ordinary row $h'=h_v\le11$. For $D=11$ the §4 bound is $408-27(h_v-8)$. For $D=12$ the ordinary row still has $h_v+b_v\le11$ since those neighbours all survive. Increasing the degree allowance by one adds at most $3h_v\le33$ to (8).

In a shifted row $h'=h_v-1$. The lost link edges number at most $h_v-4$, since the neighbours of the discarded point in the link are independent and its vertex cover number is at least four. Putting $s=12-h_v$ in (8) and subtracting $408-27(h_v-8)$ gives the following upper bounds, maximizing over $0\le b_v\le D-h_v$.

| $D$ | $h_v=8$ | 9 | 10 | 11 | 12 |
|---:|---:|---:|---:|---:|---:|
| 11 | 38 | 34 | 14 | −10 | |
| 12 | 82 | 80 | 74 | 56 | 46 |

In particular the weaker allowances $42$ per shifted row and $90$ per degree-twelve vertex suffice. Thus
$$
 8Nq+27E_Q\le408q+42k+90H .
$$
As $N\ge51$ and $27\cdot16>42\cdot7+90$, this proves the transfer lemma. The choice of discarded label matters. Deleting a bare contact just because it is outside $Q$ could change the extension bound.

**Application to 65.** Assume the residual of [65 §§1,6](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md), using [52 §2](https://github.com/Drefetr/open-math-agents/blob/3f8d148c3f4202e87a932a8b3094289f618b26af/RamseyRelative/Parallel/52-six/README.md). In particular the cost-four block $V$ is unsignable of full order $M(a)=M(a-1)+4$ with $a<C$. Section 4 excludes $a\le11$. At $a=12$ the six singleton labels $F$ induce a triangle-free graph with independence at most three and every ambient top of $V$ contains at least three labels. Let $Y=V\setminus F$.

For **every** triple $T$ of labels spanning an edge, $W=Y\cup T$ has order $M(11)+1$ and deleting any member of $T$ drops the rank to at most eleven. It is unsignable. Otherwise keep a signed side containing a chosen edge in $T$ (if bare, either side). The resulting triangle-free graph forces an independent twelve-set. It would be ambient-safe and would have to use all three labels, contradicting that edge.

There are at least twelve such triples. If all label degrees are positive they are in $[1,3]$. The number of triples spanning an edge is $4|E(F)|-\sum_i\binom{d_F(i)}2$, at least $6\cdot2$ by summing $2d-\binom d2$. If a label is isolated the other five have independence at most two, hence form a pentagon by the degree bounds, giving fifteen triples.

For each triple the transfer lemma forces at least two points of $Y$ with twelve neighbours in $W$. Each has degree at most twelve throughout $V$, so its label neighbourhood is **exactly** that triple. These demands use at least $2\cdot12\cdot3=72$ edges from $Y$ to the labels. But their total degrees in $V$ are at most 72 and at least one edge is internal. This excludes $a=12$ without choosing a common signing, a signing deletion or an optimizer for $V$.

**A restriction at thirteen.** If $a=13$ in 65 then $58\le M(12)\le63$. To see the upper bound put $N=M(12)$ and run the same argument on each triple, now at row budget twelve. In (8) use $16+s$ in place of $15+s$, $s=12-h'$, $D=12,13$ and $2(D-12)$ for the degree surcharge. Now $k\le8$ and $H$ counts degree thirteen. The extra extension row for $s=5$ in increasing order of $b$ is
$$
 (69,58,49,45,39,38).
$$
Indeed $M(5)\le19$ by $R(3,6)\le20$. With no bare centre use $R(4,6)\le52$ by $R(4,4)\le18$ and $R(4,5)\le32$, all from the same elementary recurrence. At four centres, at most eight exclusive leaves and twenty incidences give at most fourteen points on the stars, plus three avoiding them. The other columns use §2 directly.

Subtract $512-35(h_v-8)$ in the shifted rows. The maxima at $h_v=8,\ldots,D$ are $(50,42,34,18,10)$ for $D=12$ and $(86,92,86,84,82,65)$ for $D=13$. Ordinary high rows add at most $3\cdot12$. Hence
$$
 8Nq+35E_Q\le512q+50k+42H .
$$
If $N\ge64$ this forces $H\ge3$, since $50\cdot8+42\cdot2<560$. The same distinct-triples argument would require at least 108 contacts against at most 78. This is a necessary interval only under the residual hypotheses.

## 6. Separators and joint contacts

Write $d(9)=14,d(10)=7,d(11)=2$ and $d(r)=0$ thereafter. These deficits are valid also at the indicated budgets above the actual rank. They may be raised using (5), (7) or $\Delta(r)-r+3$ when larger.

For two anticomplete unsignable shores $A,B$ of ranks $a,b$, let $t$ count the other vertices, $m=\min(a,b)$ and $j=C-a-b$. Taking two tops gives $j\ge0$, so both ranks are below $C$. The merge and thirteen-step iteration of [77](../77-synthesis/Cut77.lean) give
$$
 t\ge m+2+4j+\lfloor j/3\rfloor+d(a)+d(b)+{\bf1}_{j=0}.
$$
For the final unit, first omit it to see that the separator is nonempty. At $j=0$ pick any point $x$ of it. If both ranks increase on adjoining $x$, combine the two sets witnessing the increases. Both include $x$, so the union has $C+1$ points. A bare pair or a triangle in it would lie in one of the two sets, since the two shores are anticomplete. Thus **at least one enlarged shore has unchanged rank**. It still contains its old unsignable subgraph, so its *original* deficit is at least $1+d$ there. This argument applies even when separator contacts are marked. In particular a smaller shore of rank eleven cannot be full or one short, whichever shore blocks $x$.

The minima at $m=9,10,11$ are at least $26,20,16$ respectively. For $m\ge12$ we have $t\ge m+3$. Thus $t\ge15$ and equality forces $m=12$, $j=0$ and total deficit one. The full shore increases at every separator point and the other shore blocks each point. A full unsignable domain at rank twelve follows on the smaller shore, either directly or by enlargement. In particular $58\le M(12)\le62$ and $\Delta(12)\le9$ in that case.

For $k\ge2$ mutually anticomplete unsignable domains $A_i$ in descending rank $a_i$, take any top in each. Let $X$ be their joint outside neighbourhood, excluding all the domains. Set $R=\sum_i a_i$ and $w_i$ equal to the binary digit sum of $i$, starting at zero. The proof of [77 §3](../77-synthesis/Bridge.md), using the rank merge of [63](https://github.com/Drefetr/open-math-agents/blob/d14140d844702593c9aad92b248ca8e4cbdc2b38/RamseyRelative/Parallel/63-cuts/Cuts.md), gives
$$
 |X|\ge k+\sum_{i<k}(w_i a_i+d(a_i))+
 \begin{cases}1&R=C,\\ \min(R,C-R)+1&R<C.\end{cases}
$$
Indeed the remaining outside points have rank at most $C-R$. Merge the domains by splitting each list at the largest power of two strictly below its length. The right sublist has smaller or equal total rank and earns that rank plus one. Its extra right turn removes one leading bit of the original index. Merge the outside rank when positive. At $R=C$, the preliminary bound gives a point of $X$ and the same blocking argument as above gives the extra unit on one domain. This counts distinct labels, including shared contacts. Each summand is at least $\min(14+9w_i,7+10w_i,2+11w_i,12w_i)$.

| $k$ | 2 | 4 | 8 | 16 |
|---:|---:|---:|---:|---:|
| [77](../77-synthesis/Bridge.md) | 14 | 49 | 141 | 367 |
| Here | 15 | 53 | 152 | 395 |

For **whole nontrivial marked components**, minimize marked count at the given order and cap first. A signable such component would allow deletion of one sign. Every lost triangle would contain a retained edge now bare, since all triangles touching these marks are internal. Old bare edges remain bare. This contradicts minimality. Thus the unsignability premise holds for these components. No secondary bare-count choice is used.

## 7. Verification and hand-off to 94

**Paper scope.** The main domain and transfer theorems, their combinatorial counts and the applications to 65 and 77 are paper results. The rank-nine refinement uses the additional small-density input cited in §4. The lower bounds 39 and 45 are from [59, Credit](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Credit.md) with the four-point step, and [61, Rank §3](https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/Rank.md) respectively. We do not use a five-point step or any exact unknown Ramsey value.

**Finite witnesses.** [check.py](check.py) uses layers of $\mathbb Z/n$ in the displayed order. Internal differences include both signs. Cross differences are target minus source in order $AB,AC,BC$ or just $AB$.

| Order | $n$ | Internal positive steps by layer | Cross steps | Independence |
|---:|---:|---|---|---:|
| 51 | 17 | $(7,8),(2,6),(1,4)$ | $(0,1,4,5),(0,3,6),(4,9,14)$ | 11 |
| 58 | 29 | $(4,6,7,9),(4,6,13,14)$ | $(0,2,3,5)$ | 12 |

The first check tests every triple and generates all independent sets by choosing their next point in increasing order and filtering out its neighbours. This counts 8,568 and 32,625 maximum sets respectively. The second develops all translates of each base edge, tests neighbourhood independence and enumerates each layer separately by including or excluding its largest remaining point. On 51 it tries every compatible pair in the first two layers and takes the largest permissible third selection. On 58 a nonempty first selection can be translated to contain zero, and the empty selection is tested too. The layer counts are $(1123,1123,953)$ and $(14153,17517)$. Both methods give the indicated independence numbers. The code also checks the arithmetic tables without a solver or external input. There is no computational graph nonexistence premise beyond the checked independence bounds on these explicit graphs.

**Lean scope.** [Deficit83.lean](Deficit83.lean) imports only `Init`. In `Erdos151.RamseyRelative.Deficit83`, `join_safe` joins safe sets with anticomplete differences. The reusable `star_safe` says that if $A$ is safe, $B\subseteq N(u)$, every cross edge is marked, no new point makes a triangle with two old ones, and each old point outside $N(u)$ sees an independent subset of $B$, then $A\cup B$ is safe in a host with triangle-free link at $u$. The hypotheses are explicit. `point_charge` and `row_bound` prove the scalar steps with doubled assignment counts. `ordinary` and `shifted` prove the finite row inequalities for §§4 and 5 through row budget eleven in the shifted case and twelve in the ordinary case. `domain`, `compulsory` and `two_shores` give the numerical implications from their displayed premises, using the weaker rank-nine deficit 13. The extraction of these premises from $Q$, the sharper rank-nine estimate and the thirteen-rank application remain on paper. No earlier Lean chain was rebuilt.

Use Python 3.12 and Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). From the repository root run

~~~bash
set -eu
d=RamseyRelative/Parallel/83-deficit
python3 -B "$d/check.py"
out=$(mktemp -d)
cp "$d/Deficit83.lean" "$out/"
(
  cd "$out"
  export LEAN_PATH=.
  lean -j2 -o Deficit83.olean Deficit83.lean
  leanchecker -v Deficit83
  leanchecker -v --fresh Deficit83
)
~~~

The checks passed. The nine axiom reports contain only `propext`, `Quot.sound` and, in some proofs, `Classical.choice`.

**First open implication.** At rank twelve the general bound 62 still admits full order or a deficit of one. For 94, replace the small-rank deficit vector in 77 by $(14,7,2)$ at $9,10,11$ (or $(13,7,2)$ using only the intrinsic excess). Replace the 14-cut analysis by the 15-cut necessary conditions in §6. In 65 use $a\ge13$, with $M(12)\in[58,63]$ if $a=13$. For the next test, keep the common $Q$ across the remainders in (7) and the shifted rows (8). In particular a full rank-twelve domain must lose that witness in every single return costing at most eight. No argument here forces the required deficit at every larger rank or forces a separator in an arbitrary first failure.

**Provenance.** Refreshed `research/rr-77-synthesis` at `2769369847204c86047042aa5c5c99864268f210`, identical to the reference. Direct Git transport failed TLS verification. At the pre-publication recheck the source still matched. The GitHub connector created the previously absent `research/rr-83-deficit` at that SHA. The local selection of source files was read at that exact commit and the historical inputs at their linked pins, checking Git blob hashes. All additions are under `RamseyRelative/Parallel/83-deficit/`. No older path or import was edited.
