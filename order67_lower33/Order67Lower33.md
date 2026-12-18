# Erdős 151 · A lower bound of 33 highs at order 67

18 December 2026 · Computer-assisted proof

**Theorem.** Assume the project reductions, comparison floors, critical-graph results and catalogue inputs of Order67Lower30. In a $K_4$-free graph on 67 vertices with no safe fourteen-set, if the marked graph has no good colouring, the original number $H$ of high vertices satisfies

$$
\boxed{H\ge 33}.
$$

The new step excludes $H=32$. At small excess, the decisive freedom is to put some of the most expensive highs into a four-coloured starting graph. Each edge there is selected exactly once across the three selections. In the other cases a uniform random insertion order gives a useful guaranteed saving. Both methods work because a high that ever needs the seven-spoke extension has no later marked neighbour.

A bare edge is an edge in no triangle. All other edges are marked. A vertex is high if it has at least six bare neighbours. A safe set contains no bare edge and no triangle. A good red/blue colouring of the marked graph has no monochromatic triangle. When one exists, retaining the bare edges and one colour already gives a triangle-free comparison whose independent sets are safe. Thus the theorem advances the lower frontier for the Erdős comparison. For the separate question allowing either colouring branch and demanding a safe set itself, the earlier bound of 30 remains in force. This result gives no existence claim at 33.

## 1. Reducing to four excesses

Use the previous bound of 32 in the included Order67Lower32 and assume equality. Complete among existing highs by adding an edge between nonadjacent highs with no common neighbour as long as possible. The added edges stay bare, the marked graph and high count are unchanged, and a safe set in the completed graph would have been safe originally. All restrictions below inherit these completed labels.

Write $d,b,h=d-b$ for ordinary, bare and marked degrees, $w=d+b$ and $W=\sum_v w_v$. As each open neighbourhood is safe, $d\le13$. Let $A$ be the union of the positive-degree supports of all edge-minimal noncolourable marked subgraphs. Write $T=|A|$ and let $J$ be the induced marked graph on $A$. For each vertex $v$, let $r_v,a_v$ count bare and marked neighbours in $A$, respectively, and let $t_v$ count bare neighbours among the highs $\mathcal H$. The previous critical minimum degree gives $a_v\ge8$ on $A$, so all active vertices are low. There are $35-T$ inactive lows $I$. Put $O=I\cup\mathcal H$.

Define
$$
 e=2|E(J)|-8T,\qquad D=\sum_{v\in A}(5-b_v),\qquad
 R=\{x\in A:b_x=5\},\qquad P=|R|.
$$
If $m$ is the number of marked edges across $A,O$, the degree sum gives
$$
 D-e=m+\sum_{v\in A}(13-d_v).
$$

The inherited bounds give $24\le T\le35$, $2e>T$ and even $e\ge14$. The following reductions precede the final selection argument.

1. **Upper32.md** proves $e+m<104$ and excludes every even $e$ from 22 through 102. For a deletion leaving a nonempty active support, the excess drops by at least $8,14,18,22$ when the number of active vertices lost is respectively one, two, three, or at least four. The proof uses unrestricted adjacency to the positions of an eight-link for vertices outside that link. The sharper bounds at lost orders 7, 9, 10 and 11 follow from 56 local inequality checks on light neighbours. At $e=22,24,26$ the recurrence gives a single suitable deletion followed by three exterior selections.
2. At $e\le20$ every minimal obstruction spans $A$. Indeed if one omitted an active vertex its excess of at least 14 and the cut of at least eight to the omitted side would already give $e\ge22$, by the inherited support argument. Thus deletion of any active vertex permits a good colouring of the surviving marked graph.
3. **Boundary.md** proves $P\ge1$ and $m\le D-e\le7$ without assuming the crossing extension. For the last two deficits, **BipWidth.md** uses the nonextendable chord colourings at a vertex $x\in R$. There are 89 up to colour swap on seven link types. Balanced bipartitions give four order-57 comparisons and imply
$$
 W\ge1002+2\sum_{xy\ \mathrm{bare}}w_y+\sum_{xy\ \mathrm{marked}}w_y.
$$

The remaining task is to exclude the following ranges. Each non-five in $A$ contributes between one and five to $D$. Hence
$$
 e\le D\le e+7,\qquad \max(1,T-D)\le P\le T-\lceil D/5\rceil.
$$

| $e$ | Active orders $T$ | Certificates | Columns tested | Largest corrected numerator |
|---:|---:|---:|---:|---:|
| 14 | 24–27 | 15 | 565,697 | −38,290,165,714 |
| 16 | 24–31 | 17 | 637,547 | −37,786,010,183 |
| 18 | 24–35 | 14 | 470,315 | −7,869,726,132 |
| 20 | 24–35 | 4 | 147,915 | −16,385,831,645 |

Each numerator is an upper bound after the integer rounding allowance. Only its sign is used. Rows have different normalisations. Section 5 explains how to replay them.

## 2. Three simultaneous selections in any order

An admissible selection of marked edges meets each triangle in one or two edges. Three selections cover an edge when it occurs in at least one of them. Their surplus is the number of chosen copies minus the number of edges. A proper four-colouring gives surplus zero with full coverage. Label the colours by two bits and assign each edge to the selection indexed by the exclusive-or of the endpoint colours. Every triangle sees the three nonzero differences.

Start on $I$ with the covering triple of **Inactive.md**, of surplus at most $[T=24]$. For $v\in O$ let $j_v=h_v-a_v$ be its exterior marked degree. A high has $j_v\le7$. Insert the highs one by one. If a high has $s$ earlier exterior marked neighbours, their induced graph is triangle-free and all its edges are marked. With a previously chosen chord bit $c$ and two new spoke bits $u,v$, the condition in each selection is $1\le c+u+v\le2$.

For $s\le6$ use the covering extension of Order67Lower32. For $s=7$ use three separate single extensions with at most four spokes each. The bounds on the surplus of the new spokes are

| $s$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $q(s)$ | 0 | 0 | 0 | 0 | 2 | 2 | 3 | 5 |

**Why an arbitrary order works.** If $s=7$ then $h=j=s=7$. That high has no later marked neighbour and no marked crossing. Its newly inserted spokes can never be required as chords by a later insertion or in a mixed triangle. Every chord required for a covering extension has therefore been covered. This also proves the coverage hypothesis of CrossCoverage.md.

Write $z_{vi}$ for the number of newly selected spokes at high $v$ in selection $i$, $p_v=\sum_i z_{vi}-s_v$, and $q_v=q(j_v)$. Write $M$ for the number of exterior marked edges, $M_{HH}$ for the number between highs and $S_i$ for the final selections. Then
$$
 \sum_i |S_i|-M\le[T=24]+\sum_{v\in\mathcal H}p_v,\qquad
 \sum_{v\in\mathcal H}(j_v-s_v)=M_{HH}.
$$
The latter counts each high-high marked edge at its earlier endpoint.

## 3. Two ways to guarantee a saving

The quantity to bound below is $102\sum_{v\in\mathcal H}(q_v-p_v)$. Its coefficient follows in Section 4. In each case use exactly one of the next two bounds, denoted by $S$.

### Uniform random order

Fix a case $T_{\min}\le T\le T_{\max}$ and write $i_0=35-T_{\min}$. For each vertex put
$$
 Z_v=i_0-(b_v-t_v-r_v)-[v\in I].
$$
The subtracted count is the number of bare neighbours in $I$, followed by the possible self-exclusion. Thus $Z_v\ge0$. For an exterior vertex at most $Z_v$ marked neighbours belong to $I$ and at least $(j_v-Z_v)_+$ exterior marked neighbours are high. The latter inequalities are summed in each of the earlier vertex groups in the rows named hinc.

For a high let $\ell$ be its actual number of marked neighbours in $I$. Under a uniform order of the highs, its rank among itself and its $j-\ell$ high marked neighbours is uniform. Consequently $s$ is uniform on $\ell,\ldots,j$. We can bound the insertion surplus by
$$
 q_\ell(s)=
 \begin{cases}
 0 & s=\ell,\ i_0\le6,\\
 4 & s=\ell=7,\\
 q(s)&\text{otherwise}.
 \end{cases}
$$
The second line follows from the seven-position bound of Inactive.md. For the first line choose a proper four-colouring of $I$ such that each connected triangle-free induced subgraph misses a colour. **StartSix.cpp** checks this for the 1, 2, 4, 10, 29 and 120 isomorphism classes of $K_4$-free graphs at orders 1 through 6. The empty graph is immediate. The program adds every possible triangle-free neighbourhood, confirms isomorphisms by bijection, tries proper colourings in order of first use, and tests every connected triangle-free subset meeting all four colours. Such a subset has at least four vertices, hence bitmask at least 15. For each connected component of the new link choose a missing colour for the centre in that component only. The exclusive-or rule then covers every spoke once and is consistent on every triangle, since no chord joins components. The starting colouring works simultaneously for all such insertions.

By linearity of expectation some ordering achieves at least
$$
 S=\sum_{v\in\mathcal H}
 \min_{0\le\ell\le\min(j_v,Z_v)}
 \left\lfloor\frac{102}{j_v-\ell+1}
 \sum_{s=\ell}^{j_v}(q_v-q_\ell(s))\right\rfloor .
$$
No independence between different ranks is needed.

### Put the most expensive highs in the starting graph

At fixed $T=26,27,28$ there is room for respectively one, two or three highs alongside $I$ in a graph of order ten. Choose the $k=T-25$ highs with largest $q_v$. The induced marked graph on this starting set is $K_4$-free and hence four-colourable by the earlier exhaustive check. Its covering triple uses each edge once. Count the chosen highs as inserted first in any order, assigning each edge to its later endpoint. This gives $p_v=0$ at all $k$ of them. Insert all other highs by Section 2.

If $\lambda$ is the $k$th largest value, then $\lambda\in\{0,2,3,5\}$ and
$$
 \#\{v:q_v>\lambda\}\le k\le\#\{v:q_v\ge\lambda\},\qquad
 S=102\left(k\lambda+\sum_{v\in\mathcal H}(q_v-\lambda)_+\right).
$$
This is exactly 102 times the sum of the $k$ largest costs, including ties. The checker splits on the four possible values of $\lambda$. It allows equality on the left as a harmless relaxation. For example at $T=28$ three highs of cost five give a guaranteed saving of 1,530. The case split also covers graphs with fewer such highs.

## 4. From the selections to a necessary inequality

Every $x\in R$ has $b_x=5$, $a_x=h_x=8$ and $d_x=13$. Deleting it costs 36 in total width and removes no marked crossing. For each selection $S_i$ build a pair of comparisons after this deletion. Keep all surviving bare edges in both and use the same $S_i$ in both. In the plain and slack cases take opposite colours of a good colouring on $A\setminus\{x\}$. **CrossCoverage.md** gives crossing choices using at most $3m$ copies in all six comparisons together. It also gives a restriction property used for the slack deduction. Every surviving triangle sees one or two chosen edges in each comparison. Thus each comparison is triangle-free, with independence number at most thirteen.

Let $m_{i1},m_{i2}$ be the edge counts. Counting over the three pairs gives
$$
 2\sum_i(m_{i1}+m_{i2})\le 3(W-36-2M)+4\sum_i|S_i|.
$$
Indeed every surviving active marked edge occurs once per pair, the exterior selections are doubled, and the total crossing cost is at most $3m$.

For the previous edge floors $T_{12}(n)$ on triangle-free graphs with independence number at most twelve, set
$$
 f(k)=2(k^2+T_{12}(65-k))-66k,\qquad
 \theta(0),\ldots,\theta(13)=(0,0,0,0,0,0,0,0,0,0,6,16,30,44).
$$
Deleting each closed neighbourhood and summing gives $\sum_v f(k_v)\le0$ in a comparison with degrees $k_v$. The verified inequality $58k-\theta(k)+f(k)\ge564$ implies $116m'\ge66\cdot564+\sum_v\theta(k_v)$ for its edge count $m'$. In both comparisons at $S_i$ the degree of high $v$ is at least $b_v+z_{vi}-[vx\text{ bare}]$. Since $\theta$ is nondecreasing with maximum increment 14, their penalty sums each reach at least $\sum_{\mathcal H}\theta(b_v+z_{vi})-14t_x$.

Average within each pair and sum over the selections. Using $29\cdot36+66\cdot564-70=29\cdot1336-546$ gives
$$
 87W-58M+116[T=24]+3\cdot546-42(5-t_x)
 +\sum_{v\in\mathcal H}\left(116p_v-\sum_i\theta(b_v+z_{vi})\right)
 \ge87\cdot1336 .
$$

Write $j+q(j)=3u+r$ with $0\le r<3$, and put
$$
 \Phi(b,j)=(3-r)\theta(b+u)+r\theta(b+u+1),
$$
omitting the last term when $r=0$. By convexity this is the least total penalty at $j+q(j)$ spoke copies distributed among the three selections. Increase the three actual counts numerically to that sum. Each can be capped at $j$ since $q(j)\le2j$. Each added unit costs at most 14. As in Order67Lower32, this proves
$$
 116p_v-\sum_i\theta(b_v+z_{vi})
 \le 116q_v-\Phi(b_v,j_v)+14(j_v-s_v)-102(q_v-p_v).
$$

Use Section 3 and average over $x\in R$. The common necessary inequality for the final checks is
$$
\begin{aligned}
 87W-58M+14M_{HH}+116[T=24]+3\cdot546
 &+\sum_{v\in\mathcal H}(116q_v-\Phi(b_v,j_v))\\
 &-S-C\ \ge\ 87\cdot1336. \tag{1}
\end{aligned}
$$

The three variants use the following deductions $C$. In each row $1\le N\le P\le U$.

**Plain.** Take $C=C_0=\sum_{x\in R}(5-t_x)$ since $42/P\ge1$.

**Parity.** Here $e/2$ is odd, so $J-x$ has an odd number $4T+e/2-8$ of edges. Use just the smaller active colour in both comparisons in each pair. This saves at least one edge copy per pair. For $m\le4$ the triangle-free graph of conflicts on the crossing edges is bipartite, so use opposite classes. For $5\le m\le7$ the separate single-selection check bounds the copies in each comparison by $\lceil m/2\rceil$. Thus an additional copy per pair suffices when $D-e\ge5$. Each copy costs 58 in the averaged score, giving
$$
 C=C_0+174-174[D-e\ge5].
$$
This variant uses neither the complementary active colours in CrossCoverage.md nor the slack argument.

**Slack.** Keep opposite active colours. Use the deduction in the last display of **ExteriorSlack.md**, with $K=16$ and the path weight there equal to $t_z$. That note uses $P$ locally for a set of exterior roots. Its argument bounds the unused amount in the closed-neighbourhood inequalities, counting disjoint classes of active and exterior roots. CrossCoverage.md controls the sum over the three pairs and permits the active colours to be chosen afresh on restriction. The deduction already includes the $42/U$ version of the bare-neighbour term.

Add to that deduction
$$
 \frac{18}{N}\sum_{v:b_v=13}(N-r_v)_+.
$$
Indeed $58\cdot13+f(13)-564=50$ exceeds $\theta(13)$ by six. Every such vertex keeps degree thirteen whenever it misses $x$, gaining six in each of the three averaged pairs. It is adjacent to at most $r_v$ members of $R$, giving the displayed lower bound after averaging. This pointwise arithmetic gain is separate from the slack in the closed-neighbourhood bounds. The checker clears denominators by multiplying (1) by $14NU$ in this variant.

## 5. Coverage and integer verification

The package contains 8 upper certificates, 7 boundary certificates and 50 final certificates. The first two groups use the arguments and numerical tables in Upper32.md and Boundary.md. For the last group, a line in Cases.json has the fields

$$
 [e,T_{\min},T_{\max},N,U,\mathrm{variant},\mathrm{level}].
$$

Level $-1$ uses the uniform order. Each other level specifies $\lambda$ in the order-ten construction. The coverage loop goes through the 36 allowed $(e,T)$ pairs and all 5,052 integer $(e,T,D,P)$ rows in Section 1. A row is covered only if a uniform-order case includes it or all four possible levels are present. Overlapping intervals are harmless. These counts describe arithmetic possibilities, with no assumption that any row is realised.

Check33.py uses the profile and contact columns of the included Order67Lower30, with the small-excess constraints in Boundary.py. Each vertex gives $87w_v$, less $29j_v$ on $O$ since $\sum_{v\in O}j_v=2M$. Each high also supplies its $\Phi$ and $q$ terms and its part of the saving in Section 3. Each marked high-high edge gives 14. The cut column supplies the constant and order terms. The remaining vertex and oriented edge contributions for the slack variant are expanded in ExteriorSlack.md. The old weighted inequality is retained independently as previousScore. Different comparisons may establish the two inequalities. The checker never adds the savings of one construction to those of a different construction.

The final system imposes (1) as a constraint and uses objective zero. Each price file gives integers at scale $10^8$. For constraints written as left side at least right side, prices are nonnegative, with unrestricted prices on equalities. Thus adding the priced differences to the objective minus target produces an upper bound on every feasible point. For each column family the verifier adds its largest positive residual coefficient, or zero if none, times the inherited upper bound on the total multiplicity of that family. All columns are checked and no new multiplicity bound is needed. A strictly negative corrected result rules out the case, since feasibility would require a nonnegative result.

All 65 corrected results are strictly negative. The reductions and the coverage check exhaust $H=32$. Together with the previous lower bound this proves the theorem.

### Replay

Extract Order67Lower33.zip and run in its Order67Lower33 directory with Python 3.10 or later, g++ supporting C++17 and assertions enabled.

~~~sh
sha256sum --check SHA256SUMS
python3 -B Check33.py
~~~

Replay.txt records the combined output. The command runs the finite start, selection, link and crossing checks, computes both deletion tables, checks the upper and boundary certificates, verifies coverage and checks prices/01.json through prices/50.json. The optional flag --small checks only coverage and the last 50 certificates. No network access or optimisation software is needed for verification.

The earlier checkpoints are included for independent replay.

~~~sh
python3 -B Order67Lower32/Check32.py
python3 -B Order67Lower32/Order67Excess16/Check16.py
python3 -B Order67Lower32/Order67Excess16/Order67Lower30/Verify.py
~~~

The prior notes Order67Lower32.md, Order67Excess16.md and Order67Lower30.md specify the comparisons and earlier reductions used here. The critical-graph, catalogue completeness and comparison-floor inputs retain the scope given there, including Transfer23.md and Order67LowerOverlap.md. This is a mathematical argument with finite computer checks and integer certificates. It has no end-to-end Lean formalisation.
