# Edge bounds for the triangle-free comparisons

Let \(T_s(n)\) be a lower bound on the number of edges of any triangle-free graph on \(n\) vertices with independence number at most \(s\). The index in the literature is \(s+1\). We use the second column of Table 9, page 19 of [Goedgebeur and Radziszowski, Electronic Journal of Combinatorics 20 (2013), #P30](https://doi.org/10.37236/2824), together with its predecessors. The replay independently derives all 28 finite entries of Table 9 from the same paper's Theorem 2 and Table 5. It uses no unpublished entries from the comments column. The enumeration underlying Table 5 is an external published result.

Three short refinements give the following lower bounds.

| \(n\) | 57 | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 | 66 | 67 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| \(T_{13}(n)\) from Table 9 | 208 | 219 | 230 | 242 | 255 | 268 | 281 | 295 | 308 | 321 | 334 |
| With the refinements | 208 | 219 | 231 | 243 | 256 | 268 | 281 | 295 | 308 | 322 | 335 |

## Local and summed inequalities

Write \(m\) for the edge count, \(d_x\) for degree, and \(D_x=\sum_{y\in N(x)}d_y\). Every neighbourhood is independent, so \(d_x\le s\). Removing \(x\) and its neighbours leaves exactly \(m-D_x\) edges, and the independence number drops by at least one. Thus

\[
 D_x\le m-T_{s-1}(n-1-d_x).
\]

For integers \(a,c\), set \(C(d)=d^2+T_{s-1}(n-1-d)-ad-c\). Since \(\sum_x D_x=\sum_x d_x^2\),

\[
 \sum_x C(d_x)\le(n-2a)m-nc.
\]

For each \(a\) with \(0\le2a<n\), the largest \(c\) giving nonnegative charges for every possible degree yields \(m\ge\lceil nc/(n-2a)\rceil\). The replay excludes degrees requiring an impossible residual order. An edge bound above \(ns/2\) excludes the entire order and all larger orders by restriction.

## Raising \(T_{11}(47)\) from 167 to 168

Suppose \(m=167\). The choice \((a,c)=(7,117)\) gives budget 12 with \(C(d)\ge5(7-d)_+\). Therefore \(\sum_x(7-d_x)_+\le2\). If \(d=d_x<7\), the deficit outside \(x\) is at most \(2-(7-d)\), giving \(D_x\ge 6d+5>167-T_{10}(46-d)\). Thus the minimum degree is seven.

There are five units of excess above seven. Each seven has \(D_x\le50\), so it can see at most one eight and no vertex of larger degree. A vertex of degree at least nine could have neighbours only among the at most five vertices above seven, impossible. There are 42 sevens and five eights. Each eight has \(D_x\le58\), so it sees at most two eights.

Call a seven tight when it sees an eight. Removing a tight seven \(x\) and its neighbours leaves 39 vertices, 117 edges and independence number at most ten. This residual graph is 6-regular. Indeed, at \((s,n,m)=(10,39,117)\), \((a,c)=(2,105)\) gives zero budget and only degrees five and six have charge zero. The mean is six.

Let \(z\) be the eight adjacent to \(x\). Each of the four other eights loses two neighbours in the deletion. The resulting eight incidences into \(N(x)\) can use \(z\) at most twice and the six remaining neighbours of \(x\) at most once each. Equality forces \(z\) to see exactly two eights and all six sevens in \(N(x)\) to be tight. Every eight sees a tight seven. Thus there are exactly \(5\cdot6=30\) tight sevens. The other 12 sevens form a 7-regular component or union of components, impossible because the neighbourhoods at the ends of any edge are disjoint.

Propagation with \((s,n,a,c)=(12,56,6,184)\) gives \(T_{12}(56)\ge235\). This refinement alone yields \(T_{13}(66)\ge322\) and \(T_{13}(67)\ge335\).

## Raising \(T_{12}(51)\) from 177 to 178

At \(m=177\), \((a,c)=(3,156)\) gives budget nine and \(C(d)\ge3(d-7)_+\). Hence \(\sum_x(7-d_x)_+\le6\). If \(d=d_x<6\), then \(D_x\ge6d+1>177-T_{11}(50-d)\). The number of sixes is positive and at most six. Each six has \(D_x\le39\), so it needs at least three sixes as neighbours. The sixes induce a triangle-free graph of minimum degree three on at most six vertices. Looking at the disjoint neighbourhoods of the ends of one edge proves that this graph is \(K_{3,3}\). Each six has \(D_x=39\).

Deleting the closed neighbourhood of one six leaves 44 vertices with 138 edges at independence cap eleven. Each of the two other sixes on its side loses at least three neighbours. But \((a,c)=(5,106)\) gives budget 28 in this residual graph and each degree at most three costs at least 16, a contradiction.

## Raising \(T_{12}(58)\) from 260 to 261

At \(m=260\), \((a,c)=(5,215)\) gives budget ten and \(C(d)\ge2(d-9)_+\). Hence \(\sum_x(9-d_x)_+\le7\). If \(d=d_x<8\), then \(D_x\ge8d+2>260-T_{11}(57-d)\). There are at least two and at most seven eights. Each eight has \(D_x\le69\) and must see at least three eights. By disjoint neighbourhoods along an edge, some eight \(x\) sees exactly three eights, so \(D_x=69\).

The residual graph at \(x\) has 49 vertices with 191 edges at independence cap eleven. Here \((a,c)=(5,152)\) gives budget one and all degrees below seven cost more than one. So every residual eight loses at most one neighbour. Yet the three eight neighbours of \(x\) each need at least two further eights, all outside the closed neighbourhood by triangle-freeness. These six incidences cannot fit among at most three residual eights.

## Degree penalties

With \(s=13\), put \(f_n(p)=2(p^2+T_{12}(n-1-p))-np\). The summed inequality gives \(\sum_x f_n(d_x)\le0\). For \(57\le n\le67\) the values on degrees zero through thirteen decrease strictly and are convex. Put \(g_n(w)=f_n(\lfloor w/2\rfloor)+f_n(\lceil w/2\rceil)\), and let \(\lambda_n\) be the smallest adjacent drop of \(f_n\). Then

\[
 f_n(p)+f_n(q)\ge g_n(w)+\lambda_n(w-p-q),\qquad p+q\le w\le26.
\]

For the two plain comparisons of a good edge colouring, the degrees sum to the surviving ordinary plus surviving bare degree. The inequality also applies if marked edges are discarded from these comparisons. Any construction that duplicates marked edges must justify the degree condition separately.

Run `python3 -B Order67LowerFloors.py` for all the finite degree checks and the resulting arrays. The graph arguments here are mathematical proofs using published results. The script verifies the arithmetic only.
