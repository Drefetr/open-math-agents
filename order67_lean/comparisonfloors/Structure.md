# Two comparison improvements without either catalogue

These graph arguments use Theorem 2 and Table 5 through the scalar recurrence in Order67LowerFloors.py. They do not use Table 15, either overlap search, or either list of representatives. Run `python3 -B order67_lean/comparisonfloors/Structure.py` to check the arithmetic and short finite cases. These proofs have not been formalised in Lean.

Write $D(x)=\sum_{y\sim x} d_y$ and $w(x,y)=|N(x)\cap N(y)|$. At independence cap $s$, deleting the closed neighbourhood of $x$ leaves $m-D(x)$ edges, at cap $s-1$. Put
$$
 \gamma_x=m-D(x)-T_{s-1}(n-1-d_x)\ge0.
$$
The sum of $\gamma_x+d_x^2+T_{s-1}(n-1-d_x)-a d_x-c$ is $(n-2a)m-nc$. Until the last two sections use the original scalar floors.

## Cap eleven at order 48

We prove **at least 180 edges**. The scalar bound gives 179. For equality, the degree reduction in [Catalogue.md](Catalogue.md) leaves degrees seven and eight. Here is the remaining case.

Write $A$ for the 26 sevens and $B$ for the 22 eights. A seven has $D\le51$ so has $2-\gamma_x$ neighbours in $B$. An eight has $D\le62$ so has $6-\gamma_x$ neighbours in $B$. With $a=4,c=149$, the degree charges vanish at seven and eight, and total slack is eight. Call eights with zero slack tight and the rest loose. Let $T,L$ be the respective sets, $\ell=|L|$, and $q=\sum_{v\in B}\gamma_v$. Since the internal degree sum on $A$ is $5\cdot26+8-q$, $q$ is even.

For every tight $x$, deleting its closed neighbourhood leaves 39 vertices with 117 edges at cap ten. This forces degree six everywhere in the remainder. Indeed $a=2,c=105$ gives zero budget, only degrees five and six have zero charge, and the mean degree is six. In particular, for every nonadjacent $y\ne x$,
$$
 w(x,y)=d_y-6.
$$

**The possibilities at a tight eight.** Each tight $x$ sees six eights and two sevens. Its 15 nonneighbours in $B\setminus\{x\}$ require 30 two-step walks from $x$. Counting by first hop gives
$$
 30=6\cdot5+2\cdot1-\sum_{u\sim x}\gamma_u,
$$
since no such walk returns to a neighbour in a triangle-free graph. Thus at most two of its neighbours in $B$ are loose.

Any pair of its six neighbours in $B$, at least one of which is tight, has exactly one further common neighbour $y$. This follows from the codegree rule at the tight member of the pair. Since $w(x,y)\ge2$, this $y$ is an eight and $w(x,y)=2$. Different pairs require different vertices. If there is just one loose neighbour, all 15 pairs are required. That loose neighbour would need five further neighbours in $B$ besides $x$, impossible. Two types remain.

* Type 0 has six tight neighbours in $B$. The 15 pairs exhaust the 15 nonneighbours, using all 30 walks inside $B$. Its two seven-neighbours each have slack one.
* Type 1 has four tight and two loose neighbours in $B$. The 14 required pairs use all walks through those six neighbours into the rest of $B$, since both loose neighbours have slack one. The last nonneighbour $f(x)\in B$ shares both seven-neighbours of $x$, each of which has slack zero. Call it the mate of $x$. All other nonadjacent eights share two eight-neighbours with $x$.

A tight mate is necessarily type 1 with mate $x$. A loose mate of slack one has only three seven-neighbours, so cannot be mate to two distinct tight eights. Indeed, the two pairs of shared sevens would be disjoint since each seven sees at most two eights.

**Counting loose vertices.** Let $t_0,t_1$ be the type counts. Distinct type 0 vertices use disjoint pairs of slack-one sevens. Every loose eight adjacent to a tight one has slack one. Hence
$$
 t_0+t_1=22-\ell,\qquad 2t_0\le8-q,\qquad 2t_1\le5\ell,\qquad \ell\le q.
$$
If $\ell<q$, the last incidence bound improves to $2t_1\le5(\ell-1)$. The only triples $(q,\ell,t_0)$ are $(6,6,1),(8,7,0),(8,8,0)$. For $(8,7,0)$ the 30 incidences from tight to loose use all five internal $B$-neighbours of each of six loose vertices. The remaining slack-two loose vertex needs four neighbours in $B$ but has none available.

In the other two cases every loose vertex has slack one. Put $h_v=|N(v)\cap L|$ for loose $v$. For type 1 vertex $x$, let $r_x$ count adjacent type 0 vertices and put $i_x=[f(x)\in L]$. Count length-two walks from $x$ to loose vertices entirely inside $B$, using the codegrees of type 1. This gives
$$
 2(4-r_x)+\sum_{v\in L\cap N(x)} h_v=2(\ell-2-i_x).
$$
For $(6,6,1)$ every loose vertex uses all five neighbours on tight vertices, so $h_v=0$. Thus $i_x=r_x$. Exactly six of the 15 type 1 vertices see the unique type 0 vertex. The other nine must pair among themselves, impossible.

For $(8,8,0)$ the 14 tight vertices give 28 incidences into $L$, so $\sum h_v=40-28=12$. Summing the last display, with $k=\sum i_x\le8$, gives
$$
 56-2k=\sum h_v(5-h_v),\qquad \sum h_v^2=4+2k\le20.
$$
For integral $h$, $h^2\ge3h-2$. Thus equality holds, $k=8$, and four loose vertices have $h=1$ and four have $h=2$. Every loose vertex is a mate. Each tight vertex with loose mate sees two loose vertices with $h=1$, by the walk equation.

Now let $y=f(x)$ be any loose mate. It sees the two sevens shared with $x$ and a third seven $u$. This $u$ has exactly two eight-neighbours since $q=8$. Its other eight-neighbour $z$ is loose. Otherwise the tight $z$ would have mate $y$, impossible since $y$ is already paired with $x$. Since $w(x,u)=1$, their common neighbour must be $z$. Indeed $y$ misses $x$, and neither of the two seven-neighbours of $x$ can meet $u$ by triangle-freeness at $y$. So $h_z=1$. Interchanging $y,z$ is valid since each is a loose mate and $u$ must be the third seven for each. Hence $h_y=1$ as well. This contradicts the four vertices with $h=2$.

## A walk identity for two closed neighbourhoods

Let $A$ be a fixed degree class. For distinct nonadjacent $x,y\in A$, let $L(x,y)$ be the number of three-step walks from $x$ to $y$ plus the sum of degrees of their common neighbours. Removing both closed neighbourhoods leaves
$$
 m-D(x)-D(y)+L(x,y)
$$
edges. The degrees in the correction count edges incident to a common neighbour, and three-step walks count edges between the two disjoint sides. The common neighbours are independent and have no edges to either side. The remaining order is $n-2-d_x-d_y+w(x,y)$ and the independence cap drops by two.

Write $a_u=|N(u)\cap A|$, $w=w(x,y)$, and let $b$ count the common neighbours outside $A$. Define $S_x$ as the sum over distinct nonadjacent $y\in A$ of
$$
 L(x,y)+(w-b)(w-1).
$$
The second term counts four-cycles from $x$ via a first hop in $A$ with opposite vertex $y$. If $P_x$ counts all four-cycles from $x$ with first hop in $A$, counting both directions where applicable, those with opposite vertex outside $A$ also contribute to $P_x$. Consequently
$$
 S_x\le \sum_{u\sim x}\left(\sum_{z\sim u}a_z+d_u a_u\right)
 -D(x)-\sum_{u\sim x,\,u\in A}(d_x+d_u-1).
$$
Indeed the first sum counts the two terms in $L$ over every endpoint in $A$. At endpoint $x$ this gives $D(x)$. At adjacent endpoints the walks with immediate return give $d_x+d_u-1$ and all other walks give exactly $P_x$ by reversing each walk and appending its starting edge.

## Cap eleven at order 49

We prove **at least 192 edges**. The scalar floor gives 191. At equality $(a,c)=(5,152)$ gives budget one. Only degrees seven, eight, nine fit, at charges zero, zero, one. A nine would be unique and tight, requiring $D=74>9\cdot8$. Thus there are 10 sevens $A$, 39 eights, and a single vertex of slack one. Every tight seven sees three sevens and four eights, every tight eight sees one seven and seven eights. The exceptional vertex must be an eight $v$, since a single slack seven would make the internal degree sum of $A$ odd. Thus $v$ sees two sevens and six eights.

For a seven $x$, write $e=[x\sim v]$, $k=w(x,v)$. The walk upper bound gives
$$
 S_x\le3(9+4+21)+(4-e)(3+7+8)+e(6+6+16)+k-53-3\cdot13
 =82+10e+k.
$$
The $k$ term accounts for extra seven-neighbour counts when $z=v$. For each of six nonadjacent sevens $y$, at most one common neighbour is an eight, so $b\le1$. The finite check for $0\le w\le7$ gives
$$
 L(x,y)+(w-b)(w-1)\ge T_9(33+w)-85+(w-b)(w-1)\ge5+9w.
$$
Since $\sum w=3\cdot2+e$, this gives $S_x\ge84+9e$. Thus $e+k\ge2$ for every seven. But summing over all ten gives only $2+2\cdot3+6\cdot1=14$, impossible.

## A shorter independent argument at cap twelve and order 57

For this paragraph use the elementary $T_{11}(47)\ge168$ in Order67LowerFloors.md, with no improvements at 48 or 49. The scalar floor at 57 is 247. At equality $(a,c)=(6,195)$ gives zero budget. Only degrees eight and nine are possible. There are 19 eights $A$ and 38 nines. A tight eight has $D=68$, seeing four vertices of each class. A tight nine has $D=79$, seeing two eights and seven nines.

For any eight $x$, the walk upper bound is $4(16+8+32)+4(8+14+18)-68-4\cdot15=256$. For each of 14 nonadjacent eights $y$,
$$
 2L(x,y)+2(w-b)(w-1)\ge 2(T_{10}(39+w)-111)+2(w-b)(w-1)\ge12+22w-b
$$
by checking $0\le w\le8, 0\le b\le\min(4,w)$. Since $\sum w=16$ and $\sum b=4$, the lower bound on $2S_x$ is 516, exceeding 512. Hence **at least 248 edges** are needed.

## Effect on the decision

With the elementary improvements and the new 48 and 49 bounds, the scalar recurrence gives 248, 261, 276, 290 for cap twelve at orders 57 through 60. Compared with variant 000 this adds one at each of 57, 59 and 60. The order-66 pointwise minimum reaches 560. The required 564 still fails. With both catalogue arguments the improvement at order 49 raises the cap-twelve floors at 59 and 60 by one apiece, with no change in the cap-thirteen scalar floors. Existing price replays retain their original weaker inputs.

## A separate check of the baseline without any published Ramsey input

The following application of the walk bound needs only the unconditional Init-only rows. In Lean, `via39` propagates the remaining premise T₁₀(39) ≥ 113 to T₁₂(55) ≥ 216, T₁₂(56) ≥ 227 and T₁₃(67) ≥ 325. This paragraph proves the premise on paper. It is weaker than the 119 needed in the historical price chain.

Suppose a cap-ten graph at order 39 has 112 edges, the lower boundary from `validCore10`. The line (4,89) with `core9` gives budget one. The degree charges from zero through ten are 39, 26, 15, 8, 3, 0, 0, 2, 6, 12, 22. Hence there are ten fives A and 29 sixes. Exactly one vertex has slack one in the neighbour-sum bound. A tight five has D = 28 so sees two fives and three sixes. If the slack were on a five, the degree sum inside A would be 21. Thus the exceptional vertex z is a six with D = 34, seeing two fives and four sixes. Other sixes see one five and five sixes.

For x in A let e indicate adjacency to z and let k count common neighbours of x and z. Use the walk upper bound above, discarding the nonnegative four-cycle correction on the left. The sum of L(x,y) over the seven nonadjacent fives y is at most
$$
 2(4+3+10)+3(2+5+6)-28-2\cdot9+7e+k=27+7e+k .
$$
The terms 7e and k correct for z as a first or second hop. The two-neighbourhood lower bound gives L(x,y) ≥ T₈(27+w)−56 ≥ 2+7w for w from zero to five. Here `validCore8` gives 58, 65, 72, 80, 89, 98. The sum of w is 2+e, so the lower bound is 28+7e. Every x in A therefore has k ≥ 1, yet the sum over A is only 2·2+4 = 8 by counting from z. This proves the claim.
