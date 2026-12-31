# Disjoint paths and a parity obstruction with fixed owners

The [one-selection path theorem](CoherentPaths.md) can be made integral with all physical capacities at a cost of at most the number of available intermediate entries. Allowing the starting counts to move gives the full count after the initial deletion bill, with an exact formula for the fewest shifted units. This works in either [class-load branch](ClassLoads.md). The remaining loss is genuine for fixed ownership, even with freedom to change the local path lists. A triangle-free family exhibits a linear gap in the number of intermediate labels. Moving ownership between selections repairs the entire family.

## 1. The direct matching bound

Use the notation of CoherentPaths. The host has maximum order at cap $C$ and we have paid $k$ initial deletions. There are $b=\sum_i h_i$ requested units. For each active selection $S$ keep any local list of exactly
$$
                  r_S=\sum_{i\text{ present}}h_i-(C-|S|)
$$
paths. Each assigned base point has a fixed owner across selections. A direct path goes from its source label through one assigned point to an ordinary terminal. Let $U$ be any set of physical intermediate entries, and discard paths using one of them.

Match the remaining paths as in the distinct-first-point network, with capacities $h_i$ at labels and one each at first points and ordinary terminals. If the matching has size $f$, then
$$
                           f\ge b-k-|U|.                             \tag{1}
$$
Indeed a minimum cut gives a payment of $f$ hitting the remaining paths. Pay all tokens at labels cut off from the source, charge each cut first point once to its owner and pay the terminal vertices of cut terminal arcs. No high-capacity arc crosses. Paying $U$ as well hits every original path. The internal payment theorem gives order at least $|G|-k+b-f-|U|$ at the same cap. In particular if (1) fails this is a profitable recovery without maximum-order assumptions.

With $U$ all intermediate entries that occur, every surviving path is direct. Thus we get at least $b-k-|U|$ paths with distinct physical base points and outside entrants. Each has a single witness. On the expanding layer of [ExchangeFlow](ExchangeFlow.md#3-application-to-the-expanding-layer) at $k=0$, all but one participating class can have request $s-r$ and size $r$, for bounded $r$ and $s=\Theta(\log C/\log\log C)$. Hence the loss is at most $r\lceil b/(s-r)\rceil$ even at sublinear budgets, with all witnesses of deficit below $b$. Only the expanding-layer application uses the external independence preprint.

### Full count with variable starts

Keep only the **last step** of each original path. It consists of a label $i$, an assigned point $t$ of $i$, and an ordinary terminal $y$, all certified together in one local network. A label of request zero may now supply a step. Let $m_i$ be the maximum over the lists of the number of paths ending through $i$ that did not start there (zero for empty data). Then $m_i\le w_i$ by the distinct intermediate entries. Write $D(c)$ for the maximum number of these steps with distinct points and terminals and starting counts bounded by $c_i$.

At maximum order, for $a=\max(0,b-k)$,
$$
 D(h+m)\ge a,\qquad
 \min_{\text{size }a,\ c=h+m}\sum_i (n_i-h_i)_+
       =(a-D(h))_+\le\sum_i m_i,                                  \tag{2}
$$
where $n_i$ counts chosen steps starting at $i$. Thus the expanding layer at zero initial cost has $b$ distinct direct contacts with total absolute count discrepancy at most $2\sum_i m_i=O(C/g)$. These are certificates from the original active selections. Changing the requests and recomputing activity would be a different assertion.

**Proof.** Send flow through labels of capacity $h_i+m_i$, then their owned points of capacity one, then ordinary terminals of capacity one. Use capacity $b+1$ on recorded point-to-terminal arcs. A point determines its owner, so every unit identifies an actual step. If the value $f$ is below $a$, a minimum cut pays for whole labels, individual owned points and terminals. A paid label costs $h_i+m_i$ and hits at most that many last steps in each local list. Subtract that amount from its proposed size $w_i+h_i$. Charge other cut points to their owners and delete the cut terminals as in the internal payment theorem. This pays all required paths simultaneously and gives order at least $|G|-k+b-f>|G|$. This also describes a recovery whenever the test fails on a general input.

First maximize flow with capacities $h$. If it gives fewer than $a$ steps, raise capacities to $h+m$ and augment to $a$. Simple augmenting paths never revisit the source, so no initial label count decreases, though the contacts may change. At most $a-D(h)$ units are shifted. Conversely dropping the excess units leaves a flow under $h$, proving equality. If $D(h)\ge a$ simply truncate. The last bound follows from the increased capacities.

There is a useful interpretation when $k=0$. A minimum cut under $h$ with source-side labels $B$ must gain at least $b-D(h)$ from the increases **outside** $B$, since only those source arcs cross. This holds for every minimum cut simultaneously. In Section 3 both units must shift, attaining the bound.

## 2. Where integrality can fail

Take $k=0$. Consider the packing matrix with one column per available whole path. Its rows are the starting labels (capacity $h_i$), the assigned points, intermediate entries and terminals (unit capacities). Require paths to be simple. Include at least one full local list for every active selection. The maximum packing has size at most $b$. The minimum **integer** cover, priced by these row capacities, has cost exactly $b$. All starting labels suffice, and a cheaper cover contradicts the payment theorem. Buying a label row means buying all its starting tokens.

If no integral packing of size $b$ exists, the incidence matrix contains a square submatrix with
$$
          |\det|=2,\quad\text{all row and column sums even},
          \quad\text{total number of ones }2\bmod4.                 \tag{3}
$$
Indeed solve the fractional packing and its dual cover. If the value is $b$, an optimal packing vertex is nonintegral. If it is smaller, an optimal cover vertex is nonintegral (cover variables can be capped at one). Apply the [minimal minor proof](VariableCopies.md#3-when-fractional-gain-fails-to-round) to the tight constraints, transposing if needed. This is necessary, not sufficient.

Every such minor uses an indirect path. On direct columns alone, each column has its starting label, first point and terminal. In a square submatrix subtract from each retained label row the retained point rows owned by it. This leaves at most one positive entry per column among label and point rows, and at most one among terminals. Negate terminal rows. A column of weight at most one permits determinant expansion, and if every column has weight two the rows sum to zero. Equivalently the transformed matrix is a submatrix of a directed incidence matrix with a possible missing row. Its determinant is zero or a unit.

## 3. A graph forcing the obstruction for every fixed allocation

Here is one component. Write $\bar i=1-i$ and use bits $i,j$. The base has six main points $a_{ij},c_j$. The labels are two sources $A_i$ with request one and two intermediate labels $L_j$ with request zero, all singletons. Ordinary vertices are $Y_0,Y_1$ and the eight points $F_{ij},H_{ij}$. The following are all contacts to the six points:
$$
\begin{array}{c|l}
 A_i & a_{i0},a_{i1}\\
 L_j & a_{0j},a_{1j},c_j\\
 Y_s & c_0,c_1\\
 F_{ij} & a_{\bar i j}\\
 H_{ij} & c_{\bar j}.
\end{array}
$$
Call these fourteen vertices outside the six points the main choices. Add edges $A_0A_1$ and $L_0L_1$. Define the four patterns
$$
           D_{ij}=\{A_i,L_j,Y_{i\oplus j},F_{ij},H_{ij}\}.
$$

For every pair of main choices occurring together in no pattern, except the two edges just added, add two internally disjoint three-edge paths between them with private internal points. Orient each pair so its first member is not a label. This is possible since the only incompatible label pairs already have edges. On each path put the internal point nearest the first member into the base $T$. Include all six main base points in $T$. The graph is triangle-free since the two edges between labels have disjoint base neighbourhoods at their ends, and the new paths join nonadjacent ends. No label gains a base neighbour from this construction.

**Rank and active selections.** For any choice $D$ of main choices avoiding the two direct edges, its best extension has size
$$
            |T|+|D|-|N_6(D)|-2u(D),
$$
where $N_6$ denotes neighbours among the six points and $u$ counts incompatible pairs present. Each three-edge path supplies one internal point unless both ends are selected. Removing one member of an incompatible pair strictly improves the displayed score, so a maximum has no such pair.

A compatible choice containing a filler $F$ or $H$ is contained in its unique pattern. Within a pattern the five choices match to five distinct base points by
$$
 A_i\mapsto a_{i\bar j},\quad L_j\mapsto a_{ij},\quad
 Y_{i\oplus j}\mapsto c_j,\quad F_{ij}\mapsto a_{\bar i j},\quad
 H_{ij}\mapsto c_{\bar j}.
$$
Thus the score is at most $|T|$. For equality with $A_i$ present its other neighbour forces $L_j$, whose neighbours force $F_{ij}$ and $Y_{i\oplus j}$, and the latter forces $H_{ij}$. Without fillers a compatible choice takes at most one source, one intermediate label and one $Y$. Every nonempty such choice has more neighbours than choices, directly from the table. Hence the cap is $|T|$, and precisely the four full patterns, with their permissible internal completions, are active. Each has deficit zero and one requested unit.

**The forced paths.** With fixed ownership the two points of each $A_i$ are compulsory. Both sources occur with each $L_j$ in some active selection, so $L_j$ must own $c_j$. In $D_{ij}$ the only non-self exit from the source points is via $a_{ij}$ to $L_j$. At $c_j$ the only non-self exit is $Y_{i\oplus j}$. All these contacts are bare. Thus every local choice gives the path
$$
                   A_i,\ a_{ij},\ L_j,\ c_j,\ Y_{i\oplus j}.
$$
Two paths starting at different sources share $L_j$ if their second indices agree and share the terminal otherwise. The integral packing number is one. Half a unit on each of the four paths packs two units fractionally. Any three distinct paths have pairwise shared rows of three different kinds (source, intermediate, terminal), giving the three by three determinant-two minor. The integral cover costs two.

The pooled network can send both units by changing selections at an intermediate label. For example use the prefixes for $(0,0),(1,1)$ and the suffixes for $(0,0),(0,1)$ respectively. The second path changes witnesses.

**Moving ownership repairs the packing.** In $D_{ij}$ give $L_j$ the point $a_{\bar i j}$ instead of $c_j$. Its owner in the fixed assignment was the absent source. The new path ends at $F_{ij}$. Use $(0,0)$ and $(1,1)$ to pack both requests, with all physical resources distinct.

## 4. An unbounded gap with freedom to choose the lists

Take $p$ copies and join every pair of sources in distinct copies by two private three-edge paths. Keep the union of the original bases, omitting **both** internal vertices of each new path from the base. This is a safe base as required by CoherentPaths, and is no longer maximum for $p>1$. No label gains an assigned neighbour.

The cap is the sum of the component caps plus the number of new paths, attained without sources. A selection with sources in $l$ components has deficit at least $2\binom l2$ since at most one source per component is possible. Thus activity requires exactly one source and zero deficit. All four patterns in every copy still occur with the other copies taking their bases. Even if other components have intermediate labels present, no path can reach them from the active component, since no new internal point is assigned and the old assigned points have no new neighbours.

Consequently for every fixed ownership and every permitted list the integral packing number is $p$ against $2p$ requests. The fractional packing, integral cover and pooled flow have value $2p$. Moving ownership gives $2p$ disjoint paths. These are below-order controls. They show that local rerouting with fixed owners alone cannot supply the missing theorem. They do not rule out fully disjoint routing with adaptive owners in a first failure.

[Checks](path_parity.py) verify the rank by elimination of the independent path interiors, all fixed allocations, the two routing values, the determinant and the adaptive repair. The comparison remains open.
