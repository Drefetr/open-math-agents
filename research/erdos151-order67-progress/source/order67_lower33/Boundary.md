# Bounding the marked boundary at 32 highs

Assume the standing reductions and inputs of Order67Lower32. Complete among existing highs and suppose the marked graph admits no good colouring. In this note $H=32$ and the internal excess is $e\in\{14,16,18,20\}$. Use $A$ for the union of critical supports, $T=|A|$, $J$ for the marked graph induced on $A$, $D=\sum_A(5-b)$ and $R=\{x\in A:b_x=5\}$. Write $P=|R|$, $m$ for the number of marked crossing edges and $q=D-e$. Then
$$
\boxed{P\ge1,\qquad m\le q\le7.}
$$

These bounds precede any assumption that the exterior selections can be extended through the crossing edges. In particular they justify using the crossing extension through seven in subsequent calculations.

## Common inputs

The earlier strict density and order results give $24\le T\le35$ and $T<2e$. Every critical witness uses all of $A$. Otherwise the earlier cut argument would give $e\ge14+8$. Thus deletion of any one active vertex makes the inherited marked graph colourable. With $a,r$ counting marked and bare neighbours in $A$ respectively, the marked crossing degree is $g=h-a$ on $A$ and $g=a$ elsewhere. The identity
$$
q=m+\sum_A(13-d)
$$
bounds each $g$, and each $g+13-d$ on $A$, by the upper endpoint of any tested range of $q$. The **cent** row is $\sum g[g\ge2]\ge m$, since each crossing belongs to a triangle containing a second crossing at one of its endpoints.

Use the existing weighted score and columns from Verify.py under Order67Lower32, with 32 highs and 35 lows. The copy AllHigh32.py only extends the allowed high counts for the summed high-root inequality. Choose the unit variables to count actual ordered distance-two pairs in a donor's marked link. These cover the nonisolated common-neighbour contributions and satisfy the old upper bounds, since distance-two positions cannot become adjacent in a triangle-free completion. A marked donor $y$ to a recipient $x$ contributes at most
$$
h_y-1-p_{xy}\le12-b_y-p_{xy}
$$
units where $p_{xy}$ counts common neighbours. At an active recipient a critical witness contributes at least ten internal link edges by the earlier eight- and nine-link tests and minimum degree two at larger orders. Thus the sum of codegrees on internal marked spokes is at least 20, and on all marked spokes it is at least $20+g$. Summing by active recipient group gives the **rece** and **recv** rows.

## Active deletion and the count of fives

Use the functions $f,F,G$ of Section 3 of Order67Excess16, where $G(w)=F(w-1)-F(w)$ was called $g(w)$ there. In particular $F(w)$ is the minimum paired sum of the two values of $f$ at degree sum $w$, and $G$ is nonincreasing with minimum 38. Write $C$ for the candidate highs of marked degree two or three, $c_y=58+\min(58,G(w_y))$ there and zero elsewhere, and $M_{HH}$ for the number of high-high marked edges. Define
$$
L=-\sum_v (F(w_v)+c_v)+126M_{HH}.
$$

**NoFive.** Suppose $P=0$, which requires $D\ge T$. If $2(D-T)<e$, some active $x$ has $2b_x+a_x\ge17$, by summing over $A$ to get $18T-2D+e>16T$. Since $b_x\le4$ and $b_x+a_x\le13$, this forces $b_x=4$, $a_x=h_x=9$ and $w_x=17$. Removing it leaves all marked neighbours of every high candidate. Apply the same candidate omissions as in Section 3 of Order67Excess16. The nine marked neighbours of $x$ are low, and the four bare neighbours lose two units each. Hence
$$
L\ge 9\cdot58+4\cdot76-F(17)=684.
$$
If $2(D-T)\ge e$, delete any active $x$ and use ordinary comparisons without omissions. The contribution lost at its neighbours is at least $38w_x$, so $-\sum F(w_v)\ge38w_x-F(w_x)\ge-444$ since $w_x\ge8$. Even subtracting $32\cdot116$ for all possible candidates gives $L+5000\ge684$. This proves the **bonus** row used to exclude $P=0$.

For the remaining cases take $x\in R$. As before, each such $x$ has $b=5$, $h=a=8$, $d=13$ and $w=18$. Using the earlier omission proof gives
$$
  -\sum F(w_v)\ge760,\qquad L\ge760+B(x),
$$
where $B(x)=\sum_{y\text{ bare to }x}(F(U_y-2)-F(U_y)-76)$ and $U_y=2b_y$ at pure vertices, $13+b_y$ otherwise. These statements use the order-66 degree floors, independent of the original number of highs. With $q\ge q_0$ we have
$$
1\le P\le 35-\lceil(14+q_0)/5\rceil=N.
$$
Consequently $N(L-760)\ge\sum_{x\in R}B(x)$. These are the **weak** and **donor** rows. The DebtTen price excludes $q\ge10$.

## The two largest remaining deficits

Suppose $8\le q\le9$. With the weighted score imposed as a constraint, the objectives $-1000P$ and $1000W$ prove $-1000P<-4000$ and $1000W<1356000$. Hence $P\ge5$ and $W\le1354$ by evenness. Here $W=\sum_v(d_v+b_v)$.

Use the two-part neighbourhood calculation of BipWidth.md for every $x\in R$, with bare neighbours $B_x$ and marked neighbours $Y_x$. It gives
$$
W\ge1002+2\sum_{y\in B_x}w_y+\sum_{y\in Y_x}w_y.
$$
The following extra gain is available. Take an independent subset of $C$ in the marked graph. For each retained candidate $y$ outside $B_x$, omit one marked edge $yu$ with $u\notin B_x$. This choice exists because the marked neighbours of $y$ contain an edge whereas $B_x$ is independent. Use the spoke recolouring of Section 3 of Order67Excess16. All triangles still see both colours among the retained edges. Distinct candidates have disjoint changed spokes and do not affect each other's fixed link edges. The chords at $x$ are unchanged, since their two endpoints are active. In particular the original nonextendability test at $x$ still applies. Every omitted edge reduces the total width term by two. It misses $B_x$ and can lower the $Y_x$ sum by at most one, only when $a_y>0$. This yields an extra $2-[a_y>0]$ on the right for every such omission.

Fix $1\le n\le P$, $W\le U$, and define
$$
 G_y=(2-[a_y>0])(n-r_y)_+\quad(y\in C).
$$
Over all $x\in R$ each retained candidate earns at least $G_y$. The candidates admit a proper three-colouring of their marked graph. Indeed an induced subgraph of minimum degree three would force marked degree three at every member and would include each full marked neighbourhood. At one vertex $v$ the link is a three-vertex path with centre $z$ and endpoints $u,w$. Both $v,z$ already have all three neighbours among these four vertices. A third marked edge at $u$ cannot form a triangle, since it would need a common neighbour $v$ or $z$. Thus every nonempty induced subgraph has a vertex of degree at most two, giving the colouring by induction.

Taking the heaviest colour class gives gain at least $\sum_C G_y/3$. Alternatively discard one endpoint per candidate-candidate marked edge. Each discarded candidate costs at most $2n$, giving gain at least $\sum_C G_y-2nM_{HH}$. These alternatives are used separately.

Sum the neighbourhood inequalities over $R$ and use
$$
PW\le PU+nW-nU.
$$
To estimate the weighted neighbour sum from below, initially use $U_y$ in both edge-pair orientations. The resulting overcharge is at most $\sum_{h_y>0}(2r_y+a_y)(13-d_y)$. These operations give **Bip** without an extra gain, **Boost** with the colour-class gain and **More** with the endpoint-discard gain. The width branches cover $W\le1348$, $W=1350$ and $1352\le W\le1354$. The first two use $n=5$ and the third uses the weaker $n=1$.

## Replay

Use the bundled Order67Lower32 subdirectory. Run the finite link calculation from BipWidth.md and then run `python3 -B Boundary.py`. Both steps are included in `python3 -B Check33.py`. The prices are checked with exact integers by the earlier verifier, including the rounding correction. These are conditional certificates with the same earlier comparison, census and graph-theoretic inputs. No new end-to-end formalisation is asserted.

| Price | Tested range or objective | Corrected upper numerator at scale $10^8$ |
|---|---|---:|
| NoFive | $P=0$ | −72,822,333,086 |
| DebtTen | $q\ge10$ | −79,375,330,770 |
| FiveCount | $-1000P+4000$ | −55,088,456,228 |
| WidthCap | $1000W-1356000$ | −116,901,593,177 |
| LowWidth | $W\le1348$ | −324,693,582 |
| MidWidth | $W=1350$ | −14,233,877,357 |
| HighWidth | $1352\le W\le1354$ | −8,074,568,016 |
