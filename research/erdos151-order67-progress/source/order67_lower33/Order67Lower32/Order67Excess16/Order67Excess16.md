# Erdős 151 · Eliminating internal excess 16 at 31 highs

18 December 2026 · Order 67 · Computer-assisted proof

**Result.** Under the reductions and comparison inputs in Order67Lower30, a 31-high counterexample in the noncolourable branch cannot have internal marked excess 16. Two certificates cover every marked boundary, including the empty one.

| Active order $T$ | New argument | Columns | Corrected upper numerator at scale $10^8$ |
|---|---|---:|---:|
| 24–25 | Degree losses after deleting an active vertex | 39,195 | −25,055,251,748 |
| 26–31 | One exterior selection shared by both comparisons | 39,199 | −4,240,538,023 |

**What remains.** The lower bound for this branch is still $H\ge31$. At equality the earlier reductions now leave just $e=14$, with $24\le T\le27$ and $4T+7$ internal marked edges. The internal marked graph must itself be edge-minimal noncolourable. The bounds $14\le D\le20$, at most six marked crossings, at most eleven internal bare edges and even $1330\le W\le1364$ still apply. Section 5 adds a restriction on the marked graph outside the active set. It must require **at least five vertex colours**. These are necessary conditions only. The separate good-colouring branch of the stronger safe-set question is unchanged.

## 1. Hypotheses and the common deletion

Work in the same $K_4$-free graph on 67 vertices with no safe fourteen-set. An edge is bare if it lies in no triangle and marked otherwise. A safe set contains neither a bare edge nor a triangle. A good colouring assigns two colours to the marked edges with no monochromatic triangle. Assume there is no such colouring. Apply the previous completion among the original highs, those vertices of bare degree at least six. It preserves the high count, the marked graph and the absence of a safe fourteen-set. Keep the edge labels of this completed graph on all restrictions.

Write $d,b,h=d-b$ for ordinary, bare and marked degree, $w=d+b$ and $W=\sum_v w_v$. Every open neighbourhood is safe, so $d\le13$. Let $\mathcal H$ be the 31 highs, $A$ the union of supports of minimal noncolourable marked subgraphs, $I$ the remaining lows and $O=I\cup\mathcal H$. Write $T=|A|$, $a_v$ for the number of marked neighbours in $A$, $J$ for the marked graph induced on $A$, and $m$ for the number of marked edges joining $A$ to $O$.

Assume $e=2|E(J)|-8T=16$. Use the earlier conclusions
$$
24\le T\le31,\quad |I|=36-T,\quad a_v\ge8\ (v\in A),\quad
D=\sum_{v\in A}(5-b_v)=16+m+\sum_{v\in A}(13-d_v)\le19.
$$
In particular $m\le3$ and every active vertex has degree at least ten. All minimal obstructions have support $A$, so removing any one active vertex allows a good colouring of the inherited marked edges.

Let $R=\{x\in A:b_x=5\}$. Each member has $d_x=13$, $h_x=a_x=8$ and $w_x=18$. Each vertex of $A\setminus R$ contributes between one and five to $D$. Hence
$$
5\le T-D\le |R|\le T-\lceil D/5\rceil\le T-4.
$$
Choose $x\in R$. Its deletion loses ten units of width at the five bare neighbours and eight at the eight marked neighbours, as well as its own eighteen. The total cost is 36.

## 2. The two comparisons on 66 vertices

In each comparison retain all surviving bare edges and a set of marked edges meeting each surviving triangle in **one or two** edges. This makes the comparison triangle-free and makes every independent set safe in the original graph. Its independence number is therefore at most thirteen. A good colouring gives such a pair by taking opposite colours. Other pairs can omit an edge from both comparisons or use one in both.

Let $T_{12}(n)$ be the prior lower bound on the number of edges of a triangle-free graph of order $n$ with independence number at most twelve. Define
$$
f(i)=2\big(i^2+T_{12}(65-i)\big)-66i,\qquad 0\le i\le13.
$$
Each comparison satisfies $\sum_v f(i_v)\le0$ for its own degrees $i_v$. Indeed, deleting the closed neighbourhood of a vertex of degree $i$ leaves independence number at most twelve. Because the open neighbourhood is independent, the number of deleted edges is the sum of degrees of its members. Sum the resulting edge bounds over all roots and use the degree sum formula.

The computations use the propagated floors from Order67Small29. In order of increasing degree the values of $f$ are
$$
730,\ 636,\ 544,\ 458,\ 374,\ 298,\ 226,\ 158,\ 100,\ 42,\ -10,\ -58,\ -102,\ -140.
$$

## 3. Small supports, $T=24,25$

Start with the two opposite colours after deleting $x$. For $0\le u\le26$ put
$$
F(u)=\min_{\substack{i+j=u\\0\le i,j\le13}}\big(f(i)+f(j)\big),\qquad
g(u)=F(u-1)-F(u)\quad(u\ge1).
$$
The sum of $F$ at the final paired degree sums is nonpositive. Direct evaluation gives $F(18)=84$ and $g$ nonincreasing, with $g(18)=58$ and $g(26)=38$. A unit lost from an original paired degree $w$ raises $F$ by at least $g(w)$, including after earlier losses.

At a bare neighbour $y$ of $x$, let $U_y=2b_y$ if $d_y=b_y$ and $U_y=13+b_y$ otherwise. It bounds $w_y$ from above. Losing two units raises $F$ there by at least $F(U_y-2)-F(U_y)\ge76$. Define the nonnegative remainder
$$
B(x)=\sum_{y\text{ bare to }x}\big[F(U_y-2)-F(U_y)-76\big].
$$
Every marked neighbour of $x$ is low and has $w_y\le18$. Counting removal of $x$ as well, the total increase over $\sum_v F(w_v)$ is at least
$$
8\cdot58+5\cdot76-84+B(x)=760+B(x).
$$

### Omitting additional edges

Take the highs of marked degree two or three as candidates. Their marked neighbours all survive deletion of $x$. Give each candidate $y$ the charge $c_y=58+\min(58,g(w_y))$, setting $c_y=0$ elsewhere. Let $M_{HH}$ count all high–high marked edges. Discard one endpoint of each marked edge within the candidate list, taking the union of the discarded vertices. At most $116M_{HH}$ charge is lost. The remaining candidates are independent in the marked graph.

At each retained candidate omit a single incident marked edge from both comparisons, preferring a low endpoint. Any incident choice works. The actual marked link is triangle-free and has no isolated position. On two positions it is one edge, and on three it is a path. Keep the link edges fixed.

* With two positions, colour the surviving spoke opposite the link edge.
* If the middle spoke of a path is omitted, colour each outer spoke opposite its incident link edge.
* If an outer spoke is omitted, colour the middle spoke opposite that end's link edge and colour the other outer spoke opposite its own link edge.

Each triangle still sees both colours. No triangle contains two retained candidates, so one change cannot alter a fixed link edge used by another. The candidate endpoint contributes at least $\min(58,g(w_y))$ to the increase in $F$. A low opposite endpoint contributes at least 58. If there is no low choice, the opposite endpoint contributes at least 38. Such a candidate has at least two high marked neighbours, and the corresponding sets of edges are disjoint between retained candidates. The possible shortage is at most $20 M_{HH}/2$.

Consequently the same left side bounds $B(x)$ for each $x\in R$,
$$
-\sum_v F(w_v)-\sum_v c_v+126M_{HH}-760\ \ge\ B(x)\ge0.
$$
Since $1\le |R|\le21$ here, multiply the left side by 21 to bound $\sum_{x\in R}B(x)$. This is the single additional inequality named **donor1** in Check16.py. The recorded bare edge pairs supply both orientations of the sum on the right. The previous weighted score is still required. The first certificate gives a contradiction.

## 4. Larger supports, $26\le T\le31$

Here $|I|\le10$. The key is to four-colour just the inactive lows and then insert the highs. This construction needs no chromatic hypothesis about the entire exterior.

### One selection can serve both comparisons

Call a set $S$ of exterior marked edges admissible if it meets each triangle inside $O$ in one or two edges. Let $M$ count all exterior marked edges. Use the **same** $S$ in both comparisons. Relative to one copy of each exterior edge the width saving is
$$
G=2M-4|S|.
$$

Inside $A\setminus\{x\}$ use opposite colours of a good colouring. For the marked crossings, join two in a conflict graph if they occur in a common triangle. This graph is triangle-free. Three pairwise incident edges in a bipartite crossing graph share a vertex. Three conflicts would make their other endpoints a triangle and give a $K_4$. With at most three vertices the conflict graph is bipartite. Assign its two classes to opposite comparisons. Every mixed triangle uses two crossings, exactly one in each comparison. Keeping all remaining bare edges in both graphs completes the construction.

Write $m_1,m_2$ for the comparison edge counts. We have $2(m_1+m_2)=W-36-G$. Let $\theta(i)$ be zero through nine and take the values $6,16,30,44$ at degrees ten through thirteen. Direct evaluation gives
$$
58i-\theta(i)+f(i)\ge564\qquad(0\le i\le13).
$$
In either comparison the degrees dominate the surviving bare degrees. Deleting $x$ reduces the sum of bare-degree penalties by at most $5\cdot14=70$. Since the sum of $f$ is nonpositive, $116m_j\ge66\cdot564+\sum_v\theta(b_v)-70$. Average the two inequalities to obtain
$$
29(W-G)-\sum_v\theta(b_v)\ge38198=29\cdot1336-546.                 \tag{1}
$$

### Constructing the selection

Write $M_{II},M_{HH}$ for the numbers of marked edges within $I,\mathcal H$ respectively. Define $\gamma$ by the table. Every high has $h\le7$ and a marked degree of one is impossible.

| $h$ | 0 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $\gamma(h)$ | 0 | $4/3$ | 2 | 0 | 2 | 0 | −2 |

We claim that some admissible $S$ satisfies
$$
G\ge \frac{2M_{II}}3+\sum_{v\in\mathcal H}\big(\gamma(h_v)-2a_v\big)-2M_{HH}.       \tag{2}
$$
The two small graph facts used in the construction are checked in Section 6.

First, properly four-colour the marked graph on $I$. Choose uniformly one of the three ways of partitioning the four colours into pairs. Select an edge if its endpoint colours are paired. Each triangle has three distinct colours, so it receives exactly one selected edge. Each edge is selected with probability $1/3$. Thus the expected contribution to $G$ is $2M_{II}/3$.

Insert highs one at a time. At insertion of $v$, let $q$ count its marked neighbours in $A$ or among later highs. Its $s=h-q$ earlier exterior marked neighbours form a triangle-free link, with every edge of the link already given a selection bit. Each such edge is marked because it forms a triangle with $v$. Selecting $j$ spokes adds $2s-4j$ to $G$. The target contribution is $\gamma(h)-2q$. Summing $q$ gives $\sum_{\mathcal H} a_v+M_{HH}$. It is enough to meet the targets in expectation, allowing a surplus at one vertex to cover a shortfall elsewhere.

**First insert the highs whose full marked links are five-cycles.** Take a rooted spanning tree in each component of the marked graph on these highs and insert children before parents. Each nonroot has $q\ge1$.

* If $q=1$, the remaining link is a four-vertex path. Select the spokes to either bipartition side, meeting the target with two spokes regardless of the existing edge bits.
* If $q\ge2$, the induced link on at most three positions is bipartite. At most one spoke suffices. This beats the target by at least four since the surplus equals $8-4j$.
* Only the root can have $q=0$. If a cycle edge is already selected, delete that edge from the cycle temporarily and select spokes to the second and fourth vertices of the resulting path. The deleted edge has neither endpoint selected, and every other edge has one. If no cycle edge is selected, three spokes covering the cycle suffice, with a shortfall of four.

Any vertex of this component with $q\ge2$ covers the possible shortfall. Otherwise, in a nonsingleton component, take a child of the root. Its only missing position was the root. Their two common neighbours are the endpoints of the child's four-vertex path, and either bipartition side selects one endpoint. This supplies a selected link edge at the root. For a singleton with $q=0$, all five neighbours lie in $I$. If no cycle edge were selected, the two colour pairs would alternate around an odd cycle. Both cases exclude the shortfall.

**Next insert highs of marked degree two.** None is marked-adjacent to a first-stage high. Their shared edge would have exactly one common neighbour at one end and two at the other. If $q\ge1$, select no spoke, gaining a surplus of $8/3$. If $q=0$ with both neighbours in $I$, the unique link edge is already selected with probability $1/3$. Select no spoke in that event and one otherwise. The expected contribution is $4/3$. Any remaining $q=0$ vertex has an earlier high neighbour of marked degree two. It needs at most one spoke, so charge its shortfall of at most $4/3$ to one such earlier neighbour. Each earlier neighbour charged in this way has $q\ge1$ and can receive at most two charges.

**Finally insert every other high in any order.** At marked degree three the full link is bipartite. At degree five the only nonbipartite possibility was the five-cycle. For these degrees choose a smaller bipartition side of the remaining link, using at most one or two spokes respectively. For $h=4,6,7$ the finite extension check gives at most $\lceil s/2\rceil$, hence at most two, three or four spokes respectively. These meet $\gamma(h)-2q$. Degree zero incurs no cost.

Every exterior triangle is dealt with at its last vertex. The expectation bound provides a choice satisfying (2).

### The certificate

Triple (1) and substitute the lower bound (2). Each high contributes a score adjustment $174a_v-87\gamma(h_v)$, each marked $I$–$I$ edge contributes $-58$, and each marked high–high edge contributes $174$. The code stores $3\gamma$ as GAIN3. The comparison starts from the full width. The previous weighted score is retained separately as the **legacy** constraint. The arguments may use different comparison graphs and their savings are never added together. The code omits active profiles of degree below ten by the debt identity.

All cut losses here are 546. The second certificate proves this new score strictly below its required value. Together the two ranges exclude $e=16$.

## 5. A consequence at excess 14

Use the earlier $H=31,e=14$ conclusions, which give $24\le T\le27$, $14\le D\le20$ and $m\le6$. The common support still allows deletion of an $x$ of bare degree five with all its marked neighbours active. The exterior has an admissible selection by restriction of a good colouring after deletion.

In fact **every** admissible exterior selection satisfies
$$
3|S|-M\ \ge\
\begin{cases}
8,&m\le4\text{ or }m=6,\\
6,&m=5 .
\end{cases}                                                     \tag{3}
$$

For $m\le4$ the conflict graph is still bipartite. For $m=5$ or $6$, use it as an abstract triangle-free link. Its positions are the crossing edges. On each conflict prescribe the selected bit of the third edge of the corresponding triangle in the comparison being built. The third edge is unique. The finite extension check supplies at most $\lceil m/2\rceil$ selected crossings per comparison meeting every mixed triangle in one or two edges. This works separately for both comparisons, so the combined cost is at most $m$ edge copies for $m=6$ and at most $m+1$ for $m=5$.

Put $r=3|S|-M$ and $\delta=[m=5]$. Then $G=2M/3-4r/3$ and at most $2\delta$ units of extra width are needed for the crossings. The argument of (1) gives
$$
Z=87(W-2M/3)-3\sum_v\theta(b_v)+3\cdot546-87\cdot1336
\ \ge\ -116r-174\delta.
$$
Here $2M=\sum_{v\in O}(h_v-a_v)$. The **Exterior14** certificate, keeping the earlier weighted score, bounds $Z+174$ above by $-662.81617905$ after rounding. It checks all 39,215 columns, including the cut rows at $D=20$. Hence $116r+174\delta\ge836.81617905$. Integrality gives (3).

A proper four-colouring of the exterior marked graph would give $3|S|\le M$ by the same pairing argument applied on all of $O$. This is impossible. A smallest induced subgraph needing five or more colours has minimum marked degree at least four and, by Section 6, at least eleven vertices. Since $|I|=36-T$, it contains at least $\max(0,T-25)$ highs. Excess 14 remains open.

## 6. Finite checks and reproducibility

### Small graph facts

ExteriorSmall.cpp grows all triangle-free graphs through order seven by adding a vertex with each independent neighbourhood. For $K_4$-free graphs through order eight it uses each triangle-free neighbourhood instead. Removing the last vertex proves coverage inductively. A sorting key narrows the isomorphism search. A representative is discarded only after a permutation is found preserving adjacency on every pair.

* **Four-colourability through order ten.** A smallest $K_4$-free exception has minimum degree at least four. Remove two adjacent vertices. The remaining graph has order at most eight and minimum degree at least two. Try every pair of triangle-free neighbourhoods in it of size at least three with independent intersection and restoring minimum degree four. Swapping the two new vertices does not change the test. For each pair the checker finds a proper four-colouring of the base allowing distinct colours for the two new vertices. The colour classes are generated in order of first use. At base order eight there are 6,431 representatives and 2,236,526 eligible adjacent extensions.
* **Extension through order seven.** For every triangle-free representative and every choice of bits on its edges, try subsets of positions. For each edge the sum of its bit and its two position bits must be one or two. The largest minimum subset sizes at orders one through seven are $0,1,1,2,3,3,4$. At order seven the check covers 107 representatives and 26,027 assignments. Order zero is immediate.

### Integer prices

Check16.py imports the prior column model from the included Order67Lower30 directory. Its prior notes define the graph-to-column map, contact floors, incidence equalities, deletion bounds, and summed high-root inequality. Each of the three checks uses the indicated bounds on $T,D$ and matches all retained cut rows. The model's necessary score minus target must be nonnegative. A price vector adds multiples of constraints oriented as nonnegative left side minus right side, with unrestricted prices on equalities and nonnegative prices on inequalities. The verifier uses integers at scale $10^8$ and bounds each family's positive residual coefficient by its maximum times the prior upper bound on total mass. No new column family is used.

| Certificate | Raw numerator | Rounding allowance | Corrected upper numerator |
|---|---:|---:|---:|
| Small | −25,056,172,408 | 920,660 | −25,055,251,748 |
| Large | −4,240,585,060 | 47,037 | −4,240,538,023 |
| Exterior14 | −66,281,639,501 | 21,596 | −66,281,617,905 |

Run from the extracted Order67Excess16 directory with Python 3.10 or later, g++ supporting C++17 and assertions enabled.

~~~sh
sha256sum --check SHA256SUMS
python3 -B Check16.py
~~~

Replay.txt records the output. The replay uses no optimiser or network access. The optional --fit flag fits replacement prices with SciPy, then checks them by the same integer procedure. The prior numerical checkpoint has its own replay under Order67Lower30.

The proof inherits the prior contact, critical-link, comparison and order-exclusion inputs, including the catalogue completeness assumptions detailed in Order67Lower30.md, Transfer23.md and Order67LowerOverlap.md. The new graph arguments are given here with exhaustive finite checks and arithmetic certificates. An end-to-end Lean formalisation remains open.
