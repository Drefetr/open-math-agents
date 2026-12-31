# Variable copies, packing actual maxima, and an integral obstruction

The full exchange price in [ExchangeFamilies](ExchangeFamilies.md) can miss a profitable recovery. Let each label take its own number of extra copies. At zero preliminary cost there are two possible barriers to this test in a maximum-order graph.

* Actual maxima pack the labels with unit capacities on the paying outsiders. This forces disjoint contact assignments from one common family of witnesses.
* Fractional recovery succeeds. Then some tight selections at a single fractional optimum have a square incidence submatrix of determinant $\pm2$, even row and column sums, and a total of $2\bmod 4$ ones.

The second possibility occurs for a family of triangle-free controls. The statements apply to the sufficient test keeping the current conflicts. Deletion can additionally strip triangle supports, which the test does not credit.

## 1. A joint program

Let $G$ be four-clique-free of safe cap $C$. Pay $k$ preliminary deletions and call the remainder $H$, recomputing all witnesses. Take disjoint sets $I,O$ of vertices in $H$ eligible for copying and deletion respectively. For $i\in I$ use an integer ceiling $u_i\ge1$. Maximize
$$
       \sum_{i\in I} h_i-\sum_{y\in O}z_y,\quad
       0\le h_i\le u_i,\quad 0\le z_y\le1
$$
subject to the following for the inclusion-maximal safe sets $S$ of $H$:
$$
          h(S\cap I)-z(S\cap O)\le d_S=C-|S|.                      \tag{1}
$$
For integer variables give $i$ exactly $h_i$ extra independent copies on its full neighbourhood, with complete adjacency between fibres over edges. Delete the vertices of $O$ with $z_y=1$. All weights $1+h_i,1-z_y,1$ are nonnegative, so the rows suffice for every safe set. Projection preserves safety before deletion, and any safe set after deletion was safe before it. Thus an integer objective greater than $k$ gives order gain. If $H$ is triangle-free the test is exact for this construction, since every old independent set still lifts after removing its deleted members.

In the exchange setting with $T$ a maximum of size $C$, take $O=V(H)-(T\cup I)$ and drop labels of cost $m_i=1$ from copying, keeping them protected. Then $u_i=m_i-1$ is forced by (1) on the single exchange $(T-D_i)\cup\{i\}$. With variable copies, checking only the original minimal positive pairs after charging a portion of their score can miss larger positive pairs. Equation (1) keeps the full deficit range.

**A strict gain over the full choice.** Take any triangle-free graph $F$ on $m$ vertices with $\alpha(F)\le m-2$. Attach a distinct leaf to each vertex, and a centre $i$ to all leaves. The leaves form $T$, $C=m$, $O=V(F)$. Off the centre the pendant matching bounds independence by $m$. Through the centre the largest size is $1+\alpha(F)$. Full copying uses $m-1$ extras and has to delete all $m$ outsiders. Taking $m-1-\alpha(F)$ extras already gains order without deleting anything.

## 2. The fractional barrier and its witnesses

For nonnegative row masses $\lambda_S$ let $l_v=\sum_{S\ni v}\lambda_S$. The fractional optimum is
$$
 \min_{\lambda\ge0}\left[
     \sum_S d_S\lambda_S+\sum_{i\in I}u_i(1-l_i)_+
                                  +\sum_{y\in O}(l_y-1)_+\right].   \tag{2}
$$
This is finite linear programming duality, minimizing out the nonnegative multipliers of the box upper bounds. Consequently when $k=0$, fractional gain is impossible exactly when masses on actual $C$-sets give $l_i\ge1$ for every label and $l_y\le1$ for every ordinary outsider. A single maximum containing all labels suffices, but the criterion permits different witnesses. For general $k$ a value at most $k$ in (2) blocks fractional descent.

**Disjoint assignments at zero cost.** Use the maximum base and private neighbourhood hypotheses of Section 1. In a packing from (2) every label $i$ can be assigned $m_i-1$ ordinary outsiders, all distinct globally. Each assignment $i,y$ has a witnessing positive-mass maximum $S$ containing both and a point $t\in(T-S)\cap N_H(i)$ adjacent to $y$ in a forbidden clique. Witnesses for different assignments need not be identical.

To prove this, in each positive-mass $S$ write $A=S\cap I$, $E=S\cap O$, $R_i=(T-S)\cap N_H(i)$ for $i\in A$. The $R_i$ are disjoint and $|R_i|\ge m_i$. For each $i$ take every conflict in $(T\cup S)-A$ meeting $R_i$, and project it to any one of its points in $E$. If some cost-one labels were protected, first put them back in the original label list for this argument, so $A$ includes those present and they have zero demand. Each projection exists by safety of $T$. Denote the projected list by $P_i$.

For $B\subseteq A$, remove $B$ and $\bigcup_{i\in B}P_i$ from $S$, and restore all $R_i$ for $i\in B$. No remaining label sees a restored point. Every other new conflict was projected to a removed point. Maximal cardinality gives
$$
              \left|\bigcup_{i\in B}P_i\right|
                   \ge\sum_{i\in B}(|R_i|-1).
$$
Hall supplies an assignment within this maximum for all requested units. Multiply by $\lambda_S$ and sum. Outsider load is at most one, and each requested unit receives at least one. Therefore the union of the witnessed assignment edges satisfies Hall, giving the claimed global assignment. The argument works for every simultaneous choice of the projections. It makes no claim that an arbitrary union of maxima is safe.

## 3. When fractional gain fails to round

Assume the fractional value exceeds $k$ and the integer value does not. Fix an optimal extreme point. Keep only its nonintegral coordinates and the tight rows of (1). The resulting incidence matrix, ignoring the column signs, contains a square submatrix $B$ with
$$
     |\det B|=2,\qquad B\mathbf1,\ B^t\mathbf1\equiv0\pmod2,\qquad
                         \mathbf1^t B\mathbf1\equiv2\pmod4.          \tag{3}
$$

Indeed tight rows span the remaining coordinates, since otherwise there is a small feasible perturbation in both directions. A nonsingular square basis has integer right side after the integral variables are removed. Its determinant cannot be a unit. Take a smallest square minor of absolute determinant greater than one, and remove column signs. Its proper minors have absolute value at most one. Choose a nonsingular minor of order two less (the empty determinant is one). Pivoting on it leaves a two by two Schur complement whose entries are ratios of next-larger minors to that unit determinant. Thus the original determinant has magnitude at most two.

There is a nonzero right kernel vector modulo two. Its support is full, since any proper subset of columns is independent over the reals and so has a full-column-rank unit minor. The same holds on the left. This proves both even sums. Replace the last column by the sum of all columns and divide it by two. The new determinant is odd. If the total number of ones in the original matrix were divisible by four, every new column sum would be even, a contradiction. This proves (3).

Hence with no submatrix of this form on the tight fractional coordinates, an improving extreme point is already integral. An arbitrary incidence cycle alone does not certify a rounding failure.

## 4. A gap with private contacts and the original cap

Take two labels $i_0,i_1$. The independent base $T$ consists of two private neighbours per label and three points $t_1,t_2,t_3$. Add ordinary vertices $e_r$ adjacent to $t_r$. For each $a=0,1$ and two-subset $P$ of $\{1,2,3\}$ add a vertex $f_{a,P}$ adjacent to

* both private neighbours of $i_a$ and the opposite label $i_{1-a}$,
* $t_r$ for $r\in P$ and $e_r$ for $r\notin P$.

There are no other edges. The graph is triangle-free. The cap is seven. Here are the details. With no selected $f$, the three matched pairs $e_r,t_r$ contribute at most three and each selected label loses one net point. With some $f$ selected let $u,v$ be the union and intersection sizes of their index pairs. The matched pairs contribute at most $3-u+v$. If all selected $f$ have type $a$, the opposite label is forbidden, the two private neighbours of type $a$ are lost and at most one label can return. For one, two or three distinct pairs, the number of selected $f$ minus $u-v$ is respectively $1,0,0$. Equality at seven therefore requires one $f_{a,P}$, its label and both $e_r$ for $r\in P$. With both types selected both labels and all private points are excluded. For one, two or three distinct index pairs the number of $f$ minus $u-v$ is at most $2,2,3$, precluding equality.

Thus each label has price two on the base and an extra-copy ceiling of one. The two extras together with $z_{e_r}=1/2$ give fractional gain $1/2$. The maxima through one label pay one, and a selection with both labels starts at deficit at least two. Conversely each of the six displayed maxima requires
$$
                   h_a\le z_{f_{a,P}}+\sum_{r\in P}z_{e_r}.
$$
Summing and using $h_0+h_1\le2$ bounds the gain by $1/2$ (each deletion occurs at most four times). Any integer value is therefore at most zero. The three rows for one type on the $e$ columns realize (3).

Disjoint unions give an additive gap of half a unit per component. Maxima combine independently, and violating the cap on one component cannot be offset elsewhere since the protected base in every other component remains. These are below-order controls for the specified choices of labels and payments. They do not establish either barrier at first-failure order.

[Checks](variable_copies.py) verify the examples, optimal values and contact assignments. The remaining question is whether an actual maximum-order failure forces a profitable choice of labels and payments, possibly using additional losses of support.
