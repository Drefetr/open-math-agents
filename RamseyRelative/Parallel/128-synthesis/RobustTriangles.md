# Many simultaneous triangles after common deletions

**Result.** At Ramsey order the square-root alternative of [OppositeEndpoints](OppositeEndpoints.md) forces a growing packing of triangles in almost every selected witness, even after excluding a common linear budget of tips and opposite pairs. The fraction of exceptions can be chosen arbitrarily small **before** choosing the labels. Section 3 gives a family showing why a large [rectangle of simultaneous contacts](PersistentOmissions.md) alone is insufficient. It realizes the rectangle in actual maxima with all incident label erasures and growing private blocker counts. It fails the new packing test.

## 1. The finite estimate

Use the notation and hypotheses of [the two passes](OppositeEndpoints.md#1-a-finite-inequality-for-any-list). In particular $T$ is a maximum, $I$ the independent labels outside it, $S=W-\{x\}$ the maximum through the label, $Y$ the union of extras outside $T\cup I$, $q=|Y|$, and $H$ the shared label incidences on $T$. Fix any $Q\subseteq T$ and any collection $F$ of unordered vertex pairs. Write $b=|Q|+|F|$.

For each record $S$ let $\nu(S)$ be the maximum number of vertex-disjoint original triangles $tyw$ with
$$
 t\in T-(S\cup Q),\qquad y\in S\cap Y,\qquad
 w\in S\cap(T\cup Y),\qquad \{y,w\}\notin F.
$$
For any ordered sublist with omission union $D$ we have
$$
 |D|\le 4(|I|+q)+3H+3e_G(I,Y)+12b+12\sum_{S\text{ in sublist}}\nu(S). \tag{1}
$$

Indeed, at each restoration step pack an inclusion-maximal family of vertex-disjoint conflicts. All are triangles and deleting their vertices destroys every conflict. The [two packing passes](PersistentOmissions.md#simultaneous-charges) bound $|D|$ by the first three terms plus $9P_1+3P_2$. Here $P_j$ counts triangles with opposite pairs of types $Y,Y$ or $Y,T$ in pass $j$. In each pass the tips are distinct across the list, as are the opposite pairs. Thus each pass loses at most $b$ packed triangles to the exclusions. All others are counted stepwise by $\nu$. This proves (1), even with the larger original $Y$ for a sublist.

## 2. Robustness at Ramsey order

Use the [edge-essential Ramsey-order hypotheses](OppositeEndpoints.md) with any fixed number of prescribed maxima and a fixed positive candidate fraction. Fix $0<\epsilon<1$. There are positive constants $\beta,\lambda$ and a choice of $\Theta(C/\log C)$ labels as there with the following property. For each point of $N(I)$ outside the prescribed maxima, take one incident label and one erasure witness arbitrarily. For each prescribed $T$ with $q=O(\sqrt C)$, **for every** $Q,F$ with $b\le\beta C$, all but at most an $\epsilon$ fraction of these records satisfy
$$
                         \nu(S)\ge\lambda\log\log C. \tag{2}
$$
The exceptional records can depend on the exclusions. The points $x$ indexing the records are distinct. Only one witness per point is used. The conclusion also holds for $q=o(C/\log C)$.

Here are the parameter details. The sampling argument of [OppositeEndpoints](OppositeEndpoints.md#2-choosing-labels-with-many-opposite-endpoints-and-few-shared-contacts) supplies at least $A\theta n/3$ indexing points, where $\theta$ is a sufficiently small fixed constant. Take $\eta=\epsilon A\theta/6$ in [point sampling](PatternSampling.md#2-a-bare-or-triangle-alternative-in-one-prescribed-maximum). As in [the short sublist argument](PersistentOmissions.md#short-sublist-with-a-linear-bill), its common deletion fraction can be taken as $\xi=c_0\epsilon\theta$ for a fixed $c_0>0$. Choose $\theta$ small enough to require $H\le\xi C/12$ on each prescribed maximum. The probability of failure of this last condition is at most $12h\theta^2/\xi$ for $h$ maxima, while the neighbourhood event has fixed positive probability. We retain $\max_v d_I(v)\le\lceil\log C\rceil$.

Suppose more than an $\epsilon$ fraction have $\nu(S)<\xi k/48$, where $k=\Omega(\log\log C)$ is the insertion threshold from point sampling. Use **only** these records. While their accumulated omissions $D'$ have size below $\xi C$, some indexing point among them needs at least $k$ additional deletions to enter $T-D'$, since there are more than $\eta n$ such points. Its record must supply those new omissions by safety of the opposite maximum $W-\{i\}$. Append it. This gives $|D|\ge\xi C$ in at most $C/k$ steps. In (1), $4(|I|+q)+3e_G(I,Y)=o(C)$ and $3H\le\xi C/4$. Taking $\beta=\xi/48$, the exclusions and sum terms each cost at most $\xi C/4$. This contradicts (1) and proves (2).

At $q\le K\sqrt C$ one may also exclude any sufficiently small fixed multiple of $\sqrt C$ extras from the triangles. Indeed per pass an extra $y$ occurs in at most $q+|K_y|\le3q$ opposite pairs of the two counted types, using its first-appearance omissions on the chosen sublist. Reduce $\beta$ and spend the saved budget on these losses. In particular no small set of extras can supply all the simultaneous packings.

## 3. A control with an array in actual erasure maxima

The following construction is below Ramsey order. It tests the whole rectangle conclusion, including first omissions. All indices below start at zero. A safe set avoids original triangles and bare edges.

### A selector and a square panel

Use the [slot construction](FirstOmissions.md#3-a-quadratic-control-with-actual-erasures) on $d\ge2$ ports $u_i$. The $2d-3$ slots are bare edges $L_iR_i$ for $0\le i<d-1$ and $P_iQ_i$ for $0<i<d-1$. Add $u_iL_i,R_i u_{i+1}$ for the first range and $R_{i-1}P_i,Q_iL_i$ for the second. Between consecutive chosen ports a slot must be empty, since switching from $R$ to $L$ empties the intervening auxiliary slot. Thus the selector supplies at most $2d-2$ points, at most $2d-3$ without ports. Any one port $i$ permits filling every slot with $L$ before $i$, $R$ thereafter, $P$ through $i$, and $Q$ afterwards.

A panel has two selectors of width $d$. On the first add bare paths $u_i-b_i-a_i$, and call $a_i$ the rows. The second selector's ports are columns $c_j$. Add every edge $a_i c_j$ with a separate tip $t_{ij}$ adjacent to both. Put
$$
                        B(d)=d^2+5d-5.
$$
A default state takes row zero, all other $b_i$, port zero of the first selector, no column, all slots filled compatibly and all tips. Its size is $B(d)$. One may take all rows instead, dropping the other $b_i$. To activate cell $(i,j)$ use just row $i$ and all other $b$ points, first port $i$, column $j$, fill the slots and omit precisely $t_{ij}$. This again gives $B(d)$ points.

In any safe selection the non-tip count exceeds its default bill by at most one, only with a column and some row. Indeed if no row is taken, either a first port excludes a $b$ or the first selector loses one. Thus a positive gain requires an omitted tip at a selected cell.

### Connections

Choose $m\ge2$, $1\le g\le m$, $k\ge1$. Take a main panel of width $m$, and $2k+1$ auxiliary panels of width $d=\max(2,\lceil\sqrt{mg}\rceil)$, named $Z,A_1,\ldots,A_k,B_1,\ldots,B_k$. Assign the $mg$ labels $l=(i,r)$, $0\le i<m,0\le r<g$, to distinct auxiliary cells, identically in each panel. Denote their tips by $z_l,p_{lh},s_{lh}$ respectively. Use $a_i,c_j,t_{ij}$ for main points. Add precisely the following connections.

* Each label sees $z_l$ and all its $p_{lh}$. Join $z_l$ also to $a_i$ and every $c_j$ with $j\bmod g=r$.
* Add independent points $x_{ij}$, each seeing $t_{ij}$, its label $l=(i,j\bmod g)$ and all $s_{lh}$ for this label.
* Add a selector of width $k+1$. Its port zero sees all $Z$ columns, and its port $h>0$ sees all $A_h$ columns. Add a bare edge with one end seeing all $Z$ columns and the other all main columns.

The graph is four-clique-free. The triangles are exactly panel triangles and the triangles $a_i c_j z_l$ for the specified residue. This follows by inspecting the new neighbourhoods: at $z_l$ the auxiliary pair and main star have no edges between them, and all contacts of labels, $x$ points and switch vertices are bare.

Take default panels, switch port zero with all slots filled, and the end of the extra edge forbidding $Z$ columns. This safe base $T$ has size
$$
                   C_0=B(m)+(2k+1)B(d)+2k+1.
$$

### Upper bound on the cap

Each selected $x$ pays for itself by its missing main tip, and each selected label by its missing $z_l$. These payments are disjoint. Each $A_h$ or $B_h$ panel with a positive non-tip gain pays it by one missing tip of its own. Only the main panel and $Z$ can still have unpaid gains.

If the main panel gains, take a selected cell $(i,j)$. Both $t_{ij}$ and the corresponding $z_l$ are absent. At most one was spent on $x_{ij}$ and $l$, which are adjacent. If only the main panel gains, the other omission suffices. If both panels gain, the extra bare edge loses its entire point because both column sets are used. This pays the second gain.

If only $Z$ gains, it has an omitted tip. If that tip is already spent on a label, some label is selected. Either the switch loses a point by using no port, or a positive switch port $h$ excludes every $A_h$ column. Then the selected label's missing $p_{lh}$ is unspent. Thus every gain is covered and the safe rank is $C_0$.

### Every incident erasure and the common array

To realize a witness on an edge $lv$, construct a maximum $S$ through $l$ as follows. Use no other labels or $x$ points. Omit $z_l$ and every $p_{lh}$. Use defaults unless changed below, activating the indicated panels at the label's cell. Always fill the switch slots compatibly.

* For $v=z_l$, use all main rows and activate all $A$ panels. Omit $z_l$ from the default $Z$ state.
* For $v=p_{lh}$, activate $Z$ and every other $A$ panel. Omit $p_{lh}$ from the default $A_h$ state. Use switch port $h$ and the extra edge end forbidding main columns.
* For $v=x_{ij}$, activate main cell $(i,j)$ and every $A,B$ panel. Omit $z_l$ from the default $Z$ state.

Each $S$ has size $C_0$ and $S+v$ has exactly one conflict, the bare edge $lv$. Erasing it changes no supports. This proves the assertion for every incident edge. Labels have $k+1$ private bare blockers on $T$, and every $x$ also has $k+1$ bare blockers there.

Start with the first type of record and then take the $x$ records in any order. The first maximum contains all rows and all main tips. Every subsequent cell is the first joint occurrence of its row and column and the first omission of its distinct tip. No two different cells are activated at the same time. Restricting to rows other than zero puts both rows and columns outside $T$. This realizes even a linear-in-$m$ square array of the type in [PersistentOmissions](PersistentOmissions.md).

### Which hypothesis separates it?

Let $g$ have order $m/\log m$ and $k$ have order $\log\log m$. Then $C_0\sim m^2$, there are $\Theta(C_0/\log C_0)$ labels and $\Theta(C_0)$ independent $x$ points. Across **all** records the extras number $\Theta(m)$: the columns alone give the lower bound and only $O(m+kd)$ non-tip alternatives can enter. But putting all base points other than main tips in $Q$ costs $o(C_0)$ and leaves at most one missing tip per record. Thus $\nu(S)\le1$ even with $F$ empty. It is the persistence under common deletions that fails.

The total order is only $\Theta(C_0)$. In particular these labels cannot reach a positive fraction of a Ramsey-order graph at their degrees. The construction makes no assertion about other erasures or maximum-order extremality. [Checks](robust_triangles.py) verify the selector bounds at small widths, exact conflicts, base and record sizes, all specified erasures and the array. The general argument is on paper. Ruling out the robust packings at Ramsey order remains open.
