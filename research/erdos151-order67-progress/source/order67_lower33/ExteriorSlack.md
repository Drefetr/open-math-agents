# Local slack for three exterior selections at 32 highs

Assume the setup of Order67Lower32.md with 32 highs and 35 lows. Use a completed graph on 67 vertices with no safe fourteen-set. Write A for the active set, O for its complement and \(T=|A|\ge24\). Assume that removing any active vertex leaves a good colouring, and that the marked cut has size \(m\le7\). Let \(r_z,a_z\) count bare and marked neighbours in A, and let \(t_z\) count bare high neighbours. Use \(R=\{x\in A:b_x=5\}\) and an interval \(1\le N\le |R|\le U\). Each x in R has degree thirteen and eight active marked neighbours. The assumption about deletion holds at internal excess 14 through 20 because all minimal obstructions have the entire active support.

The refinement applies separately to each of the three admissible exterior selections. Fix one such selection. After deleting \(x\in R\), use it in both comparisons, opposite colours of a good colouring inside A minus x, and the crossing choices of CrossCoverage.md. The bound of $3m$ crossing copies is used only on the sum of the three pairs, while the restriction property holds within each pair.

For comparison i let \(m_i\) be its number of edges, \(d_{iv}\) its degrees and \(N_i(v)\) its open neighbourhoods. The nonnegative twice-slack in the closed-neighbourhood inequality is
\[
 L_{iv}=2\left(m_i-\sum_{z\in N_i(v)}d_{iz}-T_{12}(65-d_{iv})\right).
\]
Its sum over v is exactly \(-\sum_v f(d_{iv})\). Thus in the argument for (3) of Order67Lower32.md the total right hand side can be increased by the sum over the three selections of
\[
 \frac12\sum_{i,v}L_{iv}.
\]


## Exterior roots

Take \(P=\{y\in O:a_y=0,\ r_y>0\}\). Both comparisons have the same neighbourhood at y. If x and y are nonadjacent, write that neighbourhood as C and put \(p=|C|\). It contains an active vertex because it contains every bare neighbour of y. In the original graph now delete \(C\cup\{y\}\), keeping x. Use the same restricted exterior selection, opposite colours of a fresh good active colouring, and suitable crossings. Both resulting comparisons have independence number at most twelve. In fact their independent sets are safe and extend by y. Every bare neighbour of y was removed. A triangle containing y and two surviving neighbours must have both neighbours exterior, since y has no marked crossings. The edge joining them was selected in the common exterior selection, as both spokes were omitted.

Write \(\Delta_{xz}=2\) on a bare edge, one on a marked edge and zero on a nonedge. The new pair of residual graphs differs from the old comparisons restricted away from \(C\cup\{y\}\) as follows.

* Reinstating x adds exactly \(18-\sum_{z\in C}\Delta_{xz}\) copies of edges within the pair. Other internal active edges still occur once between the two comparisons.
* The crossing cost does not increase, by the restriction property of CrossCoverage.md. The new active colours may be chosen because C meets A and removal of any active vertex leaves a good colouring. Also x has no marked crossings.

Consequently
\[
 L_{1y}+L_{2y}\ge c_y+2\sum_{z\in C}\Delta_{xz},
\quad
 c_y=\min_{b_y\le j\le d_y}4(T_{12}(66-j)-T_{12}(65-j))-36.
\]
The finite differences of the floor are at least eleven, so \(c_y\ge8\). For adjacent x,y use just nonnegative slack.

## Averaging the paths

For each exterior root y in P nonadjacent to x, keep just the bare neighbours of y in the sum over C. Write \(p_z\) for the bare neighbours of z in P counted with multiplicity one, \(r_z^R,a_z^R\) for its bare and marked neighbours in R, \(V_z=4r_z+2a_z\) and \(V_z^R=4r_z^R+2a_z^R\). The sum of retained path charges over x and y is exactly \(\sum_z p_z V_z^R\). No adjacent x,y enters this count because their common neighbour z would contradict bareness of zy.

For any nonnegative integer K, set \(w_z=t_z\) or \(w_z=b_z\), with the choice constant in each recorded vertex group. Then
\[
 J=\sum_z\left[
 w_z V_z^R
 - (w_z-b_z+r_z)_+ V_z
 -(b_z-r_z)(V_z-K)_+
 \right]
 -K\sum_{y\in O\setminus P} b_y
 \le \sum_z p_z V_z^R .
\]
Indeed \(b_z-r_z-p_z\) counts bare exterior incidences going outside P, and each costs at most K plus the positive tail. The first term is obtained from the edge-pair columns in both orientations. Thus the contribution from exterior vertices to the average slack, before the factor one half, is at least
\[
 \frac1N\sum_{y\in P}c_y(N-r_y)_++\frac JU
\]
after paying for crossing choices as above. A negative J can safely be divided by U since the actual path count is nonnegative.

## Active roots

Let Y be the eight marked neighbours of x. For any active v outside the closed ambient neighbourhood of x put \(q=|N_i(v)\cap Y|\). If q is positive, delete \(N_i(v)\), retaining v for the moment. Reinsert x. Retain all surviving bare spokes and extend separately in this comparison at the remaining \(8-q\) marked positions. By the single-selection fact these need at most \(\lceil(8-q)/2\rceil\) selected spokes, for arbitrary retained chord bits. Since v is not adjacent to x, an independent set after removing v still extends by v. Applying the order-one-larger floor gives
\[
 L_{iv}\ge 2(11-5-\lceil(8-q)/2\rceil)\ge 10q/7.
\]
The last inequality also holds at zero by nonnegativity.

Summing q over these active roots and both comparisons counts at least \(\sum_{z\in Y}(a_z-1)-2e(Y)\). No z in Y sees a bare neighbour of x, and each surviving active marked edge occurs once. Every internal degree-eight vertex has two neighbours of internal degree above eight by the prior live-eight lemma, giving \(\sum_{z\in Y}(a_z-1)\ge58\). The link on Y is triangle-free and nonbipartite by criticality. The shortest-odd-cycle estimate from TenPrice.md gives \(e(Y)\le13\). There are also two copies of every active bare edge incident to Y. Its other endpoint is outside the closed neighbourhood of x by bareness. For \(\ell_z=b_z-t_z\), put
\[
 B=\sum_{z\in A}\big[\ell_z a_z^R-(\ell_z-r_z)a_z\big]\le\sum_{z\in A}r_z a_z^R.
\]
Thus the active roots give at least \(320/7+20B/(7U)\) on average per comparison pair, before the factor one half. They are disjoint from the exterior roots.

## Formula

For the slack cases the resulting deduction, including the bare-neighbour term from (3) of Order67Lower32.md, is
\[
 \frac{42}{U}\sum_{x\in R}(5-t_x)
 +\frac32\left(\frac1N\sum_{y\in P} c_y(N-r_y)_+ +\frac JU+\frac{320}7+\frac{20B}{7U}\right).
\]
This averages over x and sums over the three selections. The bound on crossings is used once on the total. Choose $K=16$ and $w_z=t_z$ in the path estimate. The term $(w_z-b_z+r_z)_+$ then vanishes. The code in Check33.py adds the separate pure-degree-thirteen correction described in Order67Lower33.md and multiplies the score and target by $14NU$.
