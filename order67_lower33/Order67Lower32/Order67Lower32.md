# Erdős 151 · A lower bound of 32 highs at order 67

18 December 2026 · Computer-assisted proof

**Theorem.** Assume the project reductions, comparison bounds and catalogue inputs specified in Order67Lower30. In a $K_4$-free graph on 67 vertices with no safe fourteen-set, if the marked graph admits no good colouring then the number $H$ of high vertices satisfies
$$
\boxed{H\ge32}.
$$

At 31 highs the four remaining excess-14 cases are excluded. There are two ways to verify this step. The first price vector covers just those four cases. The second covers both remaining excesses at once, giving a shorter route from Order67Lower30 to the theorem.

| Internal excess | Active orders | Internal marked edge counts | Result |
|---:|---:|---|---|
| 14 | 24, 25, 26, 27 | 103, 107, 111, 115 | All excluded |
| 16 | 24 through 31 | $4T+8$ | All excluded again in the joint proof |

For the Erdős comparison, a good colouring already gives a triangle-free comparison on the original vertices by retaining all bare edges and one colour. Its independent sets are safe. The theorem therefore applies to the counterexample branch of that comparison. The stronger safe-set question with both colouring branches allowed still has the previous lower bound of 30. No existence at 32 is claimed.

## 1. Setup

An edge is bare if it lies in no triangle and marked otherwise. A high vertex has bare degree at least six. A safe set contains no bare edge and no triangle. A good colouring is a red/blue colouring of the marked edges without a monochromatic triangle.

Use the earlier lower bound $H\ge31$ and suppose $H=31$. Complete only among existing highs as in Order67Lower30, by adding edges between nonadjacent highs with no common neighbour. These edges are bare and preserve the original high count and marked graph. All restrictions inherit the labels from the completed graph.

Write $d,b,h=d-b$ for ordinary, bare and marked degree. Set $w=d+b$ and $W=\sum_v w_v$. Every neighbourhood is safe, so $d\le13$. Let $\mathcal H$ be the highs and let $A$ be the union of supports of edge-minimal noncolourable marked subgraphs, ignoring isolated vertices. Write $I$ for the other lows, $O=I\cup\mathcal H$ for the exterior, and $T=|A|$. For each vertex let $a_v$ be the number of marked neighbours in $A$ and $t_v$ the number of high bare neighbours. Let $J$ be the marked graph induced on $A$.

The previous reduction gives $a_v\ge8$ on $A$, so $A$ consists of lows and $|I|=36-T$. It also gives the following complete list for $e=2|E(J)|-8T$ and $D=\sum_{v\in A}(5-b_v)$.

| $e$ | $T$ | $D$ | Maximum number of marked crossings |
|---:|---:|---:|---:|
| 14 | 24–27 | 14–20 | 6 |
| 16 | 24–31 | 16–19 | 3 |

Here $m$, the number of marked edges between $A$ and $O$, satisfies
$$
D-e=m+\sum_{v\in A}(13-d_v).
$$
Every minimal obstruction has support $A$. Thus deleting any $x\in A$ gives a good colouring of the surviving marked graph. In particular we may choose
$$
x\in R=\{v\in A:b_v=5\},
$$
since $D<T$. Then $h_x=a_x=8$ and $d_x=13$. The deletion costs 36 units of width, counting both endpoints of five bare and eight marked edges. It removes no marked crossing.

## 2. Three selections of exterior edges

An admissible selection of marked edges meets each triangle in one or two edges. A triple of selections **covers** an edge if at least one selection contains it. Its surplus on a set of edges is the total number of selected copies there minus the number of edges. Start by covering the marked graph on $I$. The construction must preserve coverage only until the final insertion stage.

### Extending at one vertex

Suppose we insert a vertex adjacent by marked edges to $s$ earlier vertices. These $s$ positions induce a triangle-free link by $K_4$-freeness. Every edge between them is marked, since the newly inserted vertex witnesses a triangle. Call the new edges spokes. For each selection a link edge already has a bit $a$ indicating membership. If $u,v$ are the bits chosen for its two spokes, the exact local requirement is
$$
1\le a+u+v\le2.
$$

For $s\le6$ and three sets of link bits covering every link edge, we can satisfy these requirements in all three selections, cover every spoke and use at most $s+q(s)$ spoke copies. The bounds are as follows.

| $s$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $q(s)$ | 0 | 0 | 0 | 0 | 2 | 2 | 3 | 5 |

At seven the entry is a separate bound **without** a coverage requirement on the new spokes. For arbitrary earlier bits a single selection extends on a triangle-free link of order $s\le7$ with at most $\lceil s/2\rceil$ spokes. Applying this separately three times costs at most $3\lceil s/2\rceil-s\le5$ in surplus. The single-selection fact is checked in the prior ExteriorSmall.cpp. Section 6 describes the new covering-triple check.

### Starting on the inactive lows

A proper vertex colouring with four colours gives three covering selections of surplus zero. Use the three partitions of the colours into pairs. In each selection take precisely the edges whose endpoint colours are paired. Each triangle sees three distinct colours and exactly one selected edge. Each edge occurs exactly once over the three selections.

All $K_4$-free graphs through order ten are four-colourable by the earlier finite check. Two further checks in Section 6 show that a $K_4$-free graph of order eleven and minimum degree at least six, or of order twelve and minimum degree at least seven, is four-colourable. In the remaining cases delete a vertex of degree at most five at order eleven or at most six at order twelve. Construct the triple on the smaller graph and reinsert the vertex. The successive surpluses are at most two and three. Thus the starting surplus on $I$ is at most
$$
B(T)=
\begin{cases}
5 & T=24,\\
2 & T=25,\\
0 & T\ge26.
\end{cases}
$$

### Inserting the highs

For $v\in O$ put $j_v=h_v-a_v$, its exterior marked degree. Each high has $j_v\le7$. Insert all highs with $j_v\le6$ first. On the $s_v$ earlier marked neighbours of each high use the covering extension. Every edge needed by the next such insertion is therefore covered. Insert all highs with $j_v=7$ last, applying the single-selection extension separately to each of the three selections. This order avoids any assumption that arbitrary triples extend with coverage at order seven.

Let $z_{vi}$ be the number of new spokes at $v$ chosen in selection $i$, for $i=1,2,3$. Put
$$
p_v=\sum_{i=1}^3 z_{vi}-s_v,\qquad q_v=q(j_v).
$$
Then $p_v\le q_v$ by monotonicity through six and the separate bound of five in the last stage. Let $M$ count exterior marked edges, $M_{HH}$ the marked edges between highs, and $S_i$ the final three exterior selections. We have
$$
\sum_i |S_i|-M\le B(T)+\sum_{v\in\mathcal H} p_v,\qquad
\sum_{v\in\mathcal H}(j_v-s_v)=M_{HH}.                       \tag{1}
$$
Each edge between highs is missing just at the earlier endpoint's insertion. All triangles have been dealt with when their last vertex is inserted.

## 3. Comparing on 66 vertices

For each $S_i$ form two comparison graphs after deleting $x$. Keep every surviving bare edge in both. On $A\setminus\{x\}$ take the two opposite colours of a good colouring. On $O$ take $S_i$ in both comparisons.

For the crossings, form the graph whose vertices are the $m$ marked crossing edges. Two conflict if they occur together in a triangle. Three pairwise incident edges of a bipartite graph have a common endpoint. If the three pairs conflict then the other endpoints span a triangle, giving a $K_4$. Thus the conflict graph is triangle-free.

For $m\le4$ it is bipartite. Assign opposite classes to the two comparisons. Every mixed triangle contains exactly two crossing edges and one of them is selected in each comparison. For $m=5,6$ take the conflict graph as an abstract link. A conflict prescribes the bit of the unique third edge of the corresponding triangle in each comparison. Apply the single-selection check in Section 2 separately, using at most $\lceil m/2\rceil$ crossings per comparison. At most one extra edge copy is needed across the pair, and only if $m=5$. Use the safe upper allowance $\delta=[D\ge e+5]$.

Every triangle in the surviving graph now has one or two selected edges in each comparison. Hence both graphs are triangle-free and any independent set in either one is safe in the original graph. Each has independence number at most thirteen. For their edge counts $m_{i1},m_{i2}$ we obtain
$$
2(m_{i1}+m_{i2})\le W-36-2M+4|S_i|+2\delta.                   \tag{2}
$$

### Keeping the degree contribution

Let $T_{12}(n)$ denote the earlier edge floor at order $n$ for triangle-free graphs with independence number at most twelve. Define
$$
f(k)=2\big(k^2+T_{12}(65-k)\big)-66k .
$$
In either comparison, deleting a closed neighbourhood at degree $k$ leaves independence number at most twelve. The number of edges removed is the sum of the open neighbours' degrees, since they are independent. Summing the edge bounds over the roots gives $\sum_v f(k_v)\le0$.

Let $\theta$ be zero through degree nine, followed by $6,16,30,44$. The checked order-66 arithmetic gives
$$
58k-\theta(k)+f(k)\ge564,\qquad 0\le k\le13.
$$
Thus a comparison with $m'$ edges satisfies $116m'\ge66\cdot564+\sum_v\theta(k_v)$.

Here the two comparisons built from $S_i$ both keep the same marked spokes at a high vertex. Their degree there is at least $b_v+z_{vi}-[vx\text{ bare}]$. We can ignore all low penalties since $\theta\ge0$. Writing
$$
P_i=\sum_{v\in\mathcal H}\theta(b_v+z_{vi}),
$$
we get a lower bound $P_i-14t_x$ on the penalty sum in **each** comparison. Only the $t_x$ high bare neighbours of $x$ can lose a unit of this degree bound, and $\theta$ has maximum increment 14.

Average the two edge inequalities and use (2). Since $66\cdot564+29\cdot36-70=29\cdot1336-546$, we obtain
$$
29(W-2M+4|S_i|)+58\delta-P_i+546-14(5-t_x)\ \ge\ 29\cdot1336.
$$
Summing over $i$ and using (1) gives
$$
87W-58M+116B(T)+174\delta+3\cdot546-42(5-t_x)
 +\sum_{v\in\mathcal H}\left(116p_v-\sum_i\theta(b_v+z_{vi})\right)
 \ \ge\ 87\cdot1336.                                         \tag{3}
$$

## 4. The new score

For a high of bare degree $b$ and exterior marked degree $j$ put $j+q(j)=3u+r$, $0\le r<3$. Define
$$
\Phi(b,j)=(3-r)\theta(b+u)+r\theta(b+u+1),
$$
omitting the last term when $r=0$. This is the minimum total penalty when $j+q(j)$ incidences are distributed over three selections, by discrete convexity of $\theta$.

At insertion, the actual three spoke counts total $s_v+p_v$. The shortfall from $j_v+q_v$ is $j_v-s_v+q_v-p_v$. We can increase the three counts, each at most $j_v$, to the target total since $q_v\le2j_v$. This is only a numerical comparison. Each added unit raises the penalty by at most 14. Consequently
$$
\begin{aligned}
116p_v-\sum_i\theta(b_v+z_{vi})
 &\le116q_v-\Phi(b_v,j_v)+14(j_v-s_v)-102(q_v-p_v)\\
 &\le116q_v-\Phi(b_v,j_v)+14(j_v-s_v).
\end{aligned}                                                \tag{4}
$$
The coefficient 102 explains why this works. Reducing the total number of chosen spokes by one lowers the edge term by 116 while the possible reduction in the penalty is at most 14.

For the four excess-14 cases alone we may discard the nonpositive term $-42(5-t_x)$ from (3). For the joint proof note that (3) holds for every $x\in R$ with all other terms independent of $x$. Take a vertex maximizing $5-t_x$. Since $|R|\le31<42$,
$$
42(5-t_x)\ \ge\ C=\sum_{v\in R}(5-t_v).
$$
Set $C=0$ for the first certificate and use the displayed sum for the joint certificate. Equations (1), (3) and (4) now imply the necessary inequality
$$
\begin{aligned}
&87W-58M+14M_{HH}+116B(T)+174\delta+3\cdot546-C\\
&\qquad+\sum_{v\in\mathcal H}\big(116q_v-\Phi(b_v,j_v)\big)\ \ge\ 87\cdot1336 .
\end{aligned}                                                \tag{5}
$$
This argument uses no assumption that $O$ has a proper four-colouring. The earlier five-colour restriction prompted the construction. The only vertex colouring needed is on a smaller starting graph.

## 5. Certificate and conclusion

Check32.py uses the existing profile and contact system at $H=31$, restricting its cut columns to the table in Section 1. Each cut row has the prior weighted loss 546. It requires the old weighted score as a separate constraint called previousScore, and uses the left side of (5) as the new objective. The two necessary inequalities can be obtained from different comparisons. Their savings are never combined into a single comparison.

The vertex columns supply $87w_v$, less $29j_v$ for exterior vertices because $\sum_{v\in O}j_v=2M$. The high columns add $116q_v-\Phi(b_v,j_v)$. In the joint run every active vertex with $b=5$ contributes the further term $-(5-t_v)$. A marked edge between highs contributes 14. The unique cut column supplies $3\cdot546+116B(T)+174\delta$. There are 28 possible $(e,T,D)$ rows for the first check and 60 for the joint check.

The verifier multiplies by $10^8$ and uses integral prices. Equality prices may have either sign. Inequality prices are nonnegative with every constraint written as left side at least right side. Adding the corresponding multiples of the constraint differences to the objective minus target gives an upper bound for its value on feasible points. For each family the verifier charges the largest positive residual coefficient times the prior bound on its total multiplicity. All columns are checked. There are no new families or new multiplicity bounds.

| Certificate | Columns | Prices | Raw upper numerator | Rounding allowance | Corrected upper numerator |
|---|---:|---:|---:|---:|---:|
| Prices14.json | 39,215 | 1,068 | −19,761,627,702 | 88,917 | **−19,761,538,785** |
| Prices32.json | 39,247 | 1,054 | −1,197,990,551 | 76,323 | **−1,197,914,228** |

Both corrected bounds are strictly negative. The first excludes all four orders at $e=14$ with a margin of more than 197 score units. The second excludes all twelve pairs $(e,T)$ at once. Since a graph would require a nonnegative gap in (5), neither remaining excess is possible. This contradicts $H=31$ and proves the stated lower bound.

## 6. Exhaustive checks and replay

### Covering triples on small links

Triple.cpp grows triangle-free graphs by adjoining a vertex with each possible independent neighbourhood. For $K_4$-free graphs it instead uses each triangle-free neighbourhood. Deleting the last vertex proves coverage by induction. The sorting key only filters the isomorphism search. Representatives are merged only after an explicit adjacency-preserving bijection is found.

For each triangle-free link on one through six vertices, enumerate three subsets of its edges whose union covers all edges. Ordering the three masks loses no case since the selection indices can be permuted. For a link with $l$ edges the code checks the count against $(7^l+3\cdot3^l+2)/6$. This follows by counting the nonempty subsets of three labels fixed by the identity, a transposition or a three-cycle and averaging over permutations.

For each chord mask, test all spoke subsets against the one-or-two condition. For a required subset $U$, the cost table stores the minimum size of a legal spoke set containing $U$. It is formed by taking minima over supersets one bit at a time. Try every legal first and second spoke set. The third must contain the uncovered positions. The least resulting sum of the three sizes is compared with $s+q(s)$.

| Link order | Representatives | Sorted mask triples | Maximum allowed surplus |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 0 |
| 2 | 2 | 4 | 0 |
| 3 | 3 | 17 | 0 |
| 4 | 7 | 613 | 2 |
| 5 | 14 | 27,826 | 2 |
| 6 | 38 | 9,386,528 | 3 |

Order zero is immediate. The separate single-selection test runs through order seven. At order seven it checks 107 representatives and 26,027 assignments with a worst minimum of four spokes.

### Starting graphs of order eleven and twelve

For an order-$n$ graph of minimum degree $d\ge n-5$ take a vertex of minimum degree. By the $K_4$-free Turán bound, $d\le\lfloor2n/3\rfloor$. Its neighbourhood $X$ is triangle-free and the other $n-1-d$ vertices $Y$ induce a $K_4$-free graph of order at most four. Choose representatives on the two parts independently. Enumerate all neighbourhoods from $Y$ into $X$, inserting vertices of $Y$ in order. At each insertion require its earlier neighbourhood to be triangle-free. Prune a branch only if minimum degree $d$ becomes impossible or the graph would contain a $K_4$. A proper four-colouring is found for every completion by trying the colour classes in order of first use.

| Order | Minimum degree | Completions checked |
|---:|---:|---:|
| 11 | 6 | 10,790 |
| 11 | 7 | 1 |
| 12 | 7 | 835 |
| 12 | 8 | 1 |

The counts refer to tested completions and may include isomorphic graphs. The order-ten starting result and the single-selection check are replayed by the included ExteriorSmall.cpp.

### Running the checks

Extract Order67Lower32.zip and run from the Order67Lower32 directory with Python 3.10 or later, g++ supporting C++17, and assertions enabled.

~~~sh
sha256sum --check SHA256SUMS
python3 -B Check32.py
~~~

Replay.txt records the output. This runs both small-graph programs, verifies the local arithmetic including (4), regenerates the profile columns and checks both integer certificates. No network access or optimiser is required. The optional --fit flag uses SciPy to generate replacement prices and then verifies them. The fit deliberately bypasses the earlier optional convex-hull shortcut because the crossing allowance is a step in $D$.

The earlier numerical checkpoints can also be replayed from the same directory.

~~~sh
python3 -B Order67Excess16/Check16.py
python3 -B Order67Excess16/Order67Lower30/Verify.py
~~~

The joint proof uses the Order67Lower30 reduction and the small finite facts above. It does not assume the earlier exclusion of excess 16. The separate excess-14 certificate and the original excess-16 certificate provide the other route.

### Scope

The proof inherits the earlier order exclusions, critical-graph lemmas, contact and comparison bounds, and catalogue completeness inputs described in Order67Lower30.md, Transfer23.md and Order67LowerOverlap.md in the package. The new argument consists of the mathematical reductions above with exhaustive finite checks and integer certificates. It has no end-to-end Lean formalisation.
