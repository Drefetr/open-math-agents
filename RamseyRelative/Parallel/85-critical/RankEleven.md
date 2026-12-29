# Rank eleven excludes the fourteen-cut

**Theorem (paper).** Let $D$ be any domain in a finite $K_4$-free graph, with ambient safe rank at most eleven. If the graph induced on $D$ has no signing of its edges splitting every triangle, then
$$
                         |D|\le49.
$$
This is an intrinsic order bound. It assumes neither first failure nor any optimization of the edge counts. An independently checked 52-vertex construction in §6 gives **deficit at least three** from $M(11)=R(3,12)-1$.

In particular the all-pairs case at $b=11$ is impossible. The same conclusion holds for arbitrary contact witnesses. In the notation of the [report](README.md), $B$ is unsignable of rank eleven and order $M(11)$ when $b=11$. In the other orientation $a=11$, even $A$ of order $M(11)-1$ is too large. Section 7 records what the eight-label intersection argument gives separately.

## 1. Witness and notation

Work in the intrinsic graph $G$ on $D$, of order $N$. An intrinsically safe set lifts to the original ambient graph. Thus we may use cap eleven throughout, with all edge markings computed in $G$. A bare edge belongs to no triangle. Every other edge is marked. A safe set avoids bare pairs and triangles. Neighborhoods are safe because their edges have the center as a witness and the graph is $K_4$-free.

Take an edge-minimal unsignable subgraph $Q$ and let $S$ be its support, of size $s$. Isolates can be added to use the same vertex type as $G$. At $v\in S$ write
$$
 P=N_Q(v),\quad h_v=|P|,\quad m_v=|E(Q[P])|,\quad
 d_v=d_G(v),\quad b_v=\text{bare degree in }G.
$$
The last two quantities are also defined off $S$. Use
$$
 \beta_v=d_v+b_v-11,\quad B_v=\sum_{u\in P}\beta_u,\quad
 H=\sum_{v\in S}(h_v-8).
$$
For local formulas omit subscript $v$ where unambiguous. Every edge of $Q$ belongs to at least two triangles there, since otherwise a signing after erasing that edge extends. We use three witness facts.

1. $8\le h_v\le d_v\le11$ and $b_v\le d_v-h_v$. The lower bound is the small-link extension in [61, Rank §1][rank]. On at most seven neighbors a triangle-free link can be made bipartite by deleting at most one edge. Signing the spokes by the two sides, with a global flip to handle that edge if necessary, would extend a signing off $v$.
2. $\sum_{v\in S}(2m_v-3h_v)\ge0$. As in [61][rank], the real triangle versus edge incidence matrix of $Q$ has independent columns. Otherwise sign the nonzero entries of a kernel vector by their signs. Every touched triangle has both signs, and the remaining proper edge subgraph can be signed by minimality. Thus there are at least as many triangles as edges. Each triangle contributes three to $\sum m_v$.
3. $H\ge16$ by [§1 of the synthesis](../77-synthesis/Bridge.md). More precisely the earlier [`project_intrinsic16`][intrinsic] takes $K_4$-freeness and a [`Witness`][baseline]. Minimality and containment in the marked edges, verified above, give exactly that witness. Its excess is the sum $H$. We use this theorem as an existing input.

The key identity for summing local bounds is
$$
                    \sum_{v\in S} B_v=\sum_{v\in S}h_v\beta_v. \tag{1}
$$
The coefficient on $B_v$ will stay **one** even though the coefficient on $N$ changes between the cases.

## 2. Paying four per outside vertex by exchanges

Take a safe $U$ of size eleven, or a safe ten-set with no one-point safe extension in $G$. For $x\notin U$ count contacts to $U$ with weight two on bare edges and one on marked edges. Write this sum as $w(x)$. Every $U+x$ is unsafe.

If $w(x)<4$, charge the deficit $4-w(x)$ to vertices $u\in U$ that permit $U-u+x$ in safety.

* With a bare contact there is exactly one, and there is at most one marked contact. Charge the bare endpoint at most two units.
* With no bare contact, two marked contacts must close a triangle when there are just two. Both removals work, so charge one to each endpoint.
* With three marked contacts, the edges among them are nonempty and have a common endpoint, since a triangle there would make a $K_4$ with $x$. Charge one to a common endpoint.

At a fixed $u$, all charged points are neighbors of $u$ and hence induce a triangle-free graph. An independent set of them can replace $u$ together. Any forbidden set involving at least two of them would require an edge between them. A point charged via a bare edge is isolated among these neighbors.

For $|U|=11$, the charged points therefore form a clique of size at most two, and a bare charge stands alone. The charge is at most two per $u$. For $|U|=10$, the charged points have independence at most two, hence at most five vertices by the six-vertex Ramsey bound. With one isolated bare charge, the others form a clique of size at most two. With two bare charges there are no others. Thus even with double charges the total is at most five per $u$. Consequently on **any** $X$ outside $U$,
$$
 4|X|\le\sum_{x\in X} w(x)+
 \begin{cases}22& |U|=11,\\50& |U|=10\text{ without extension}.\end{cases} \tag{2}
$$
This uses the same isolation that makes a bare-contact exchange on a top unique. No criticality of the individual edges of $G$ is needed.

## 3. Three local inequalities

Put $Y=\{y:b_y=11\}$ and $y_v=|N_G(v)\cap Y|$. These vertices lie outside $S$. Let $T=N_G(v)$. Whenever $U$ contains $T$ and $X=V(G)-(U\cup\{v\})$, the contribution to $\sum_X w(x)$ from $P$ is at most
$$
                  10h+B_v-2m_v.
$$
Indeed at $u\in P$ there are $11+\beta_u$ units overall. Subtract the marked contact to $v$ and the contacts inside $Q[P]$. Every member of $T-P$ can contribute at most 20 since at most ten other neighbors remain. If it lies outside $Y$ this improves to 18. For a bare contact to $v$, either its degree is at most ten or it has at least two marked edges. For a marked contact to $v$ it has at least two marked edges and another neighbor inside $T$, the triangle witness. In the latter case subtract at least two from total weight at most 20.

**Degree eleven.** Take $U=T$. Substituting in (2) gives
$$
 4N+10h+2m_v+2(11-h-y_v)\le290+B_v. \tag{3}
$$
Indeed the outside count is $N-12$, and the weight off $P$ is at most $20(11-h)-2(11-h-y_v)$.

**Degree ten.** If $T$ has an extension $z$, use the eleven-set $U=T+z$ in (2). The extra vertex contributes at most 22, giving $4N+10h+2m_v\le292+B_v$. Otherwise take $U=T$, with $N-11$ outside points after excluding $v$, giving the uniform bound
$$
                  4N+10h+2m_v\le294+B_v. \tag{4}
$$

**Degree at most nine.** Let $\ell_v$ count individual extensions of $P$ outside $P+v$. Every nonextension uses weight at least two into $P$. Counting from $P$ as before gives
$$
                  2N+2m_v\le 2+12h+2\ell_v+B_v. \tag{5}
$$
The extensions have independence at most $11-h$ because an independent subfamily extends $P$ jointly. Thus $\ell_v\le17$ at $h=8$ and $\ell_v\le8$ at $h=9$. For clarity, a triangle-free graph on nine vertices without an independent four would have every degree three. Each degree is at most three, and six nonneighbors would supply an independent triple by the six-vertex bound. This violates parity. Taking complements bounds the order of a $K_4$-free graph of independence at most two by eight. At order eighteen any vertex has nine neighbors or nine nonneighbors, forcing a $K_4$ or an independent four by the same nine-vertex result.

## 4. Summing without losing the neighbor identity

Suppose $N\ge50$. Write $m=|Y|$ (distinct from the local link numbers $m_v$), $A=\sum_{v\in S}y_v$ and $D_0=3s-H=\sum_{v\in S}(11-h_v)$. Here $A$ counts the edges between $S$ and $Y$. We have $A\le D_0$ and $s+m\le N$.

For each $v$ the local bound implies
$$
 2(N-50)+19(h-8)+2(11-h-y_v)
 +(2m_v-3h)+h\beta_v-B_v \le 10. \tag{6}
$$
Here are the upper bounds on the left **before** adding $19(h-8)$. Use $2(N-50)\le4(N-50)$ in (3) and (4), and $\beta_v\le2d_v-11-h$. For (4) and (5) add back at most $2(11-h)$ for the neighbor term. For (3) it is already present.

| Case | $h=8$ | $h=9$ | $h=10$ | $h=11$ |
|---|---:|---:|---:|---:|
| $d=11$ | 10 | −9 | −30 | −53 |
| $d=10$ | 4 | −19 | −44 | |
| $d\le9$ | 6 | −15 | | |
| Required upper bound $10-19(h-8)$ | 10 | −9 | −28 | −47 |

Now sum (6), using (1) and the incidence sign in §1. This gives the main constraint
$$
        2(N-50)s+19H+2(D_0-A)\le10s. \tag{7}
$$
In particular $s\ge31$ and $N\le54$, since $H\ge16$. Also
$$
                    A\ge (N-52)s+136. \tag{8}
$$

## 5. The same bare neighborhoods at all centers

For $y\in Y$ let $p_y=|N_G(y)\cap S|$. Its neighborhood is an **independent** eleven-set. Each point off the closed neighborhood needs a bare contact into it, since no triangle can use two points of the independent set. At most eleven points have just one such contact. Indeed each is a bare exchange and two distinct replacements at the same endpoint could be taken together. Hence
$$
  2(N-12)-11\le\sum_{u\in N_G(y)}(b_u-1)\le110-8p_y.
$$
Each supported neighbor has bare degree at most three. This forces $p_y\le5$, whence $A=\sum_Yp_y\le5m$.

If $N\ge51$, (7) gives $s\ge38$. But $136-s\le A\le5(54-s)$ gives $s\le33$. Thus only $N=50$ remains, with
$$
      31\le s\le38,\qquad 136-2s\le A\le5m\le5(50-s). \tag{9}
$$

For each $y\in Y$ count paths $y,u,v$ of two bare edges ending at $v\in S-N_G(y)$. The same exchange argument gives at least $2(s-p_y)-11$ paths. Count the middle points **on the same graph** as $y$ varies.

* For $u\in S$ each oriented bare edge $uv$ inside $S$ has at most two choices of $y$, since $b_u\le3$. There are at most $D_0-A$ such oriented edges, so use $2(D_0-A)$.
* For $u\in Y$ the number is at most $p_u(11-p_u)$.
* Else let $p$ count bare neighbors in $S$. As $b_u\le10$ the contribution is at most $p(10-p)\le25$.

Moving $2A$ from the lower count to the upper count changes the middle term for $u\in Y$ to $p_u(13-p_u)\le40$. Thus
$$
 (2s-11)m\le2(D_0-A)+40m+25(50-s-m).
$$
By (7), $2(D_0-A)\le10s-304$, so
$$
                       (2s-26)m+15s\le946. \tag{10}
$$
If $s\le32$, (9) forces $m\ge15$ and the left side is at least $36\cdot15+15\cdot31=1005$. Otherwise $m\ge12$ and the left side is at least $40\cdot12+15\cdot33=975$. This contradiction proves $N\le49$.

## 6. Comparison and transfer to 94

[order52.py](order52.py) gives the 52-vertex triangle-free graph of M. Kolodyazhny (2015), decoded into upper neighbor lists from [Ramsey Graph Repository, 3-12-52-1](https://www.ramseygraphs.org/graph/3-12-52-1). It verifies the mathematical input independently of the site's verdict. In particular $M(11)\ge52$. No exact value or conjectural gap is needed.

* Every $K_4$-free host of safe cap at most eleven has order at most $M(11)$. An unsignable one has order at most $49\le M(11)-3$. In a signable one keep all bare edges and either sign. This graph is triangle-free and its independent sets are safe. Together with [61][rank] this gives comparison through eleven.
* In [77 §1](../77-synthesis/Bridge.md) one can take $d(11)=3$. The result applies at budget eleven as well as at actual rank eleven. In particular a full-order unsignable block at smaller-cap budget must have budget at least twelve.
* For the two-unsignable-shore cut of [77 §3](../77-synthesis/Bridge.md), write $r$ for the lesser actual rank, $j$ for the unused rank and $e_1,e_2$ for the deficits. The order bound is $t\ge r+2+4j+\lfloor j/3\rfloor+e_1+e_2$. At $j=0$ some shore blocks any chosen separator point. Apply the same deficit bound with that point included, gaining one. Consequently $r=11$ requires **at least 17** separator vertices, or **20** when both ranks are eleven. The previously established lower bounds at ranks nine and ten are 18 and 16. At $r\ge12$ use $r+3$. Thus the uniform lower bound is now **15**, including cuts with marked incidences. This consequence uses smaller-cap order comparison at a first failure. There is no claim that a cut is present.

The rank-eleven obstruction settles the all-pairs question in the prescribed setting regardless of contact minimality. In particular, adding a hypothesis about pairs is unnecessary for the exclusion. At rank twelve the corresponding order deficit is unresolved by this argument.

## 7. What the eight-label and pair tests give directly

This is a separate conditional transfer, using the assumptions of [85 §§1–4](README.md) with $b=11$, without invoking the new order bound. It identifies the witness choices retained by the eight-label argument. The stronger exclusion in §§1–6 does not depend on the existence of an eight-set.

Suppose $|W|=8$ and $F_B(W)\le1$. In $B\cup W$ adjoin one new center $c$ adjacent just to $W$, giving a graph $J$ of cap at most twelve. All new edges are bare. Let $q\in B$ have four independent marked neighbors in $B$, with any such four denoted by $I$. By (4) of the report,
$$
          d_B(q)+|N_W(q)|=12.
$$
In particular every label in $W$ must either see $q$ or have a contact in $N_B(q)$. Otherwise that label could be added to the twelve-point neighborhood of $q$ in $J$.

Put $W'=W-N_W(q)$ and $R=(B-N_B[q])\cup I$. Returning $q$ shows that $R$ has ambient rank at most ten and
$$
                D'=R\cup W'\cup\{c\}
$$
has ambient rank at most eleven in $J$. Its order is exactly $M(11)$ since $J$ has order $M(11)+9$ and the return removes $12+1-4=9$ points. For any independent set $L$ in $R$, there is an ambient eleven-set in $D'$ avoiding $L\cup\{c\}$. Indeed add a site on that independent row over the intrinsic graph on $D'$. No old edge gains a triangle. Smaller-cap comparison forces a twelve-set and it uses the site. Drop the site and lift the remainder to $J$. This eleven-set uses a nonempty $V\subseteq W'$ since $R$ has rank at most ten.

For **each** $x\in N_W(q)$ we may take **any** independent $L$ containing $P_x-q$ in $R$. The containment is possible since $P_x$ is independent. Return $q$ and add $x$ to the eleven-set. The only defect is $xq$. If there is a common $A$-near off $R_W$ in the notation of the report, it completes the same choice to a $(C+1)$-witness in the original host. Thus every such contact has a witness on $\{x\}\cup V$ inside $W$, for each $I$ and each enlargement $L$, with that fixed near. A pair witness through $xq$ need not be the witness obtained here. The forced intersections of [Contacts §3](Contacts.md) apply to the actual pair choices.

For $z\notin W$ missing $q$, take $L=P_z\cap R$ instead. This time returning $q$ and adding $z$ gives a safe thirteen-set in $B\cup W'\cup\{z\}$, forcing $h_B(V+z)\ge2$. Thus a minimal two-rank demand through $z$ survives after removing **all** the $W$-contacts of $q$. It must use $z$ since $F_B(W)\le1$. In particular $|V|\ge2$ by the pair-hit condition.

## 8. Verification scope and commands

The graph arguments above are paper proofs. [RankEleven85.lean](RankEleven85.lean) checks the two exchange charge calculations, the row bounds, their sum over any list of vertices, the numerical path bounds and the final contradiction. The reusable theorem `Erdos151.RamseyRelative.Eleven85.order_le_49` takes the local inequalities (3)–(5), their extension bounds, the witness excess, incidence sign, neighbor identity and the stated counts of degrees and paths. Its variable `m` counts vertices of bare degree eleven. It does not extract those inputs from a graph. The only import is `Std`. The prior witness theorem is used on paper, without rebuilding its import chain. No computation of a Ramsey graph enters the Lean proof.

The finite control checks triangle-freeness by neighborhood intersections and by triples. Independence is checked both by computing the independence polynomial by deleting a vertex or its closed neighborhood, and by enumerating maximal cliques of the complement by a pivoted set recursion. Both counts give 11,303 sets of size eleven and none larger. The second enumeration finds 7, 83, 1,223, 17,278 and 11,303 maximal independent sets of sizes seven through eleven, respectively.

From the repository root with Python 3.10 or later and Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) run the following.

~~~bash
set -eu
p=RamseyRelative/Parallel/85-critical
python3 -B "$p/order52.py"
tmp=$(mktemp -d)
(cd "$p" && lean -o "$tmp/RankEleven85.olean" RankEleven85.lean)
(cd "$tmp" && LEAN_PATH="$tmp" leanchecker --verbose RankEleven85)
(cd "$tmp" && LEAN_PATH="$tmp" leanchecker --fresh --verbose RankEleven85)
~~~

The follow-up starts at [150c473b](https://github.com/Drefetr/open-math-agents/commit/150c473b32a8ba705c730c43957d360f29292810) on `research/rr-85-critical`. The synthesis base and 61 pin are unchanged. For the nine axiom reports the only dependencies observed are drawn from `propext`, `Classical.choice` and `Quot.sound`.

[rank]: https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/Rank.md
[intrinsic]: https://github.com/Drefetr/open-math-agents/blob/ec36dac83749dea747cebcba658966d24645b8a3/Cap18Research/Lean134/sources/WitnessProject.lean
[baseline]: https://github.com/Drefetr/open-math-agents/blob/ec36dac83749dea747cebcba658966d24645b8a3/Cap18Research/Lean134/sources/Baseline.lean
