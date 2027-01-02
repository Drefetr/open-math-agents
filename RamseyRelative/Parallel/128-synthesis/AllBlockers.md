# Pricing every blocker of the same pivots

The matching in [LatePivots](LatePivots.md) tested alternative tips of already chosen edges. Instead let **both endpoints change**. We get an exact flow test and a different consequence of its failure. A small common payment now removes every blocker for a large independent pool on large parts of many near-maxima. This forces a simultaneous rank drop inside the old selections. The deletion also leaves room for fresh near-maxima.

## 1. A finite flow and its cut

Let $G$ be four-clique-free at safe cap $C$. Safety excludes bare edges and triangles. Take a set $A$ of $a$ candidate labels and disjoint sets $T_1,\ldots,T_R$ intrinsically safe in $G-A$. Use all $aR$ requests $(x,i)$ with $x\in A$. A request can use

* a bare neighbour of $x$ in $T_i$, with bareness in $G$, or
* an edge $uv$ of $T_i$ tipped by $x$ in $G$, together with **any** other original tip $z$ of $uv$.

Forbid using $(x,z)$ twice and allow at most $K$ requests in total at tip $z$. At this stage tips may be other candidate labels or points of other selections. They cannot lie in their own selection. We temporarily allow endpoint collisions.

The maximum number $F$ of served requests equals
$$
 \min_{D,(Z_x)}\left\{K|D|+\sum_{x\in A}|Z_x|+
                 \sum_{x\in A}|E_x(D,Z_x)|\right\}.                 \tag{1}
$$
Here $E_x$ consists of indices where there is a bare option or an extra tip outside $D\cup Z_x$. Thus off this exceptional list **every** original blocker is triangular and all its tips except $x$ lie in $D\cup Z_x$.

Indeed give each request a unit source arc, with an infinite arc to the sink for a bare option. For each possible extra tip draw an infinite arc to node $(x,z)$, a unit arc from that node to $z$, then a capacity $K$ arc from $z$ to the sink shared across all labels. Use $aR+1$ for infinity. Integral flow gives actual records by choosing an edge realizing each used option. In a minimum cut take source-side tip nodes as $D$ and cut unit pair arcs as the private lists. Every request counted by $E_x$ must be on the sink side. Conversely deleting the arcs priced in (1) disconnects the network. This proves equality. No choice of labels using the same tip is presumed compatible in the final graph.

## 2. One experiment at Ramsey order

Use a least failure of order $n>M(C)$, with $M(k)$ the maximum triangle-free order at independence at most $k$. Put $B_j=n-M(C-j)$ and $l=\log C$. Take the candidate set from [LatePivots §4](LatePivots.md#4-paying-for-the-candidates), inside any fixed positive-density region. Choose constants so that
$$
 a\le M(j)/8,\qquad R=\lfloor M(j)/(8C)\rfloor,\qquad K=C .
$$
Every subset of $A$ of size at least $a/4$ has an independent $16j$-set. Also $a/C=o(j)$. By smaller-cap comparison we can take $R$ disjoint selections of size $C-j+1$ in $G-A$, searching after deleting all previous selections since $a+RC<B_j$. In fact **any** such family works. The orders of magnitude are

| Input | $a$ | $j$ | $R$ | $a/C$ |
|---|---:|---:|---:|---:|
| Greedy independence | $n/l^2$ | $C/l$ | $C/l^3$ | $C/l^3$ |
| [Davies et al. input of LinearFrequencies](LinearFrequencies.md#1-the-theorem) | $n$ | $C$ | $C/l$ | $C/l$ |

Both use classical Ramsey growth as in LatePivots. The second line depends on the cited preprint input. We do not use the stall estimate of that paper. This is why capacity $C$ suffices.

Fix any constant $0<\epsilon\le 1/1024$.

### Large flow

If $F\ge\epsilon aR$, there is an independent opening $W\subseteq A$ of size $16j$, with $\Theta_\epsilon(a/C)$ active pivots and $\Theta_\epsilon(R)$ retained selections. Each active pivot has records in a positive fraction of retained selections and vice versa. **All exterior supports are pairwise disjoint**, including between different uses of one pivot. Every assigned tip avoids $W$ and every retained selection. Each retained selection is intrinsically safe in $G-W$.

Here are details of the rounding. A point is a blocker endpoint at most $C$ times since it lies in at most one selection and each such label is a neighbour. It is an extra tip at most $C$ times. Retain rounds independently with probability $1/2$ and drop records with tips in other retained rounds. Fix an outcome keeping at least $F/4$ records. Now records at the same label cannot collide, by the unit pair capacities.

Sample labels with probability $p=1/(1000C)$. Drop a record if its label is absent, has a sampled neighbour, its tip is sampled, or a different sampled label has a remaining record meeting its support. Conditional on its label, at most $C+1+6C$ other labels are forbidden. Hence the expected count is at least $0.98pF/4$. Outcomes with more than $4pa$ sampled labels contribute $o(paR)$ by the binomial tail bound on the sample size weighted by that size, since $pa$ grows. Keep at least $\epsilon paR/8$ records with at most $4pa$ sampled labels. Repeatedly drop labels of degree below $\epsilon R/100$ and rounds of degree below $\epsilon pa/100$. Fewer than $\epsilon paR/16$ records are lost. This proves the density claim. The active labels and their neighbours and all assigned tips together occupy at most $4pa(C+1+R)<a/4$ for large $C$. Extend the active independent labels to $W$ using the quarter-set property on the remainder. Restore all other vertices outside $W$.

In the second line of the table this gives $\Omega_\epsilon(C^2/l^2)$ fully disjoint records, conditional on the flow test.

### Small flow

Suppose $F<\epsilon aR$. Use one minimizing cut. Since $\sum_x(|Z_x|+|E_x|)<\epsilon aR$, at least half the labels have $|Z_x|+|E_x|\le2\epsilon R$. Choose an independent $W$ of size $16j$ among these. Pay
$$
 Y=W\cup D\cup\bigcup_{x\in W} Z_x,\qquad
 |Y|\le16j+\epsilon aR/C+32\epsilon jR.                           \tag{2}
$$
Since $a/C=o(j)$ and $R$ grows, this costs at most $34\epsilon jR$ for large $C$. Put $H=G-Y$.

For at least half the rounds simultaneously we have
$$
 |T_i\cap Y|\le j,\qquad
 W_i=\{x\in W:i\notin E_x\},\qquad |W_i|\ge 15j .                \tag{3}
$$
Indeed the total of the two bad counts $|T_i\cap Y|+|W-W_i|$ is at most $66\epsilon jR$ by disjointness and (2). Also **each** pivot is nonexceptional on all but $2\epsilon R$ of the original indices.

Every intrinsically safe subset of $T_i-Y$ in $H$ admits **all** of $W_i$ simultaneously in $G$. There are no original bare contacts to these pivots on $T_i$. Any pair completing a triangle at such a pivot has lost every tip in $H$, and independence excludes two-pivot conflicts. In particular, writing $s_H$ for safety with witnesses in $H$,
$$
       s_H(T_i-Y)\le C-|W_i|\le C-15j.                          \tag{4}
$$
This is a bound on every surviving subset with the entire remaining graph available for support.

There is a localized matching version. In $T_i-Y$ take just those opposite edges of triangles at $W_i$ that were blockers. Every one is now bare. Any vertex cover of these edges leaves an originally safe subset admitting $W_i$ in $G$, so the cover costs at least
$$
         |T_i-Y|+|W_i|-C\ge13j+1 .
$$
The endpoints of a maximal matching give a cover, hence at least $(13j+1)/2$ disjoint edges are lost per good round. These matchings are disjoint across rounds. Each edge originally had a tip outside $A$ by intrinsic safety in $G-A$. Consequently a single further set $Y-A$ of at most $34\epsilon jR$ points kills support on at least $13jR/4$ disjoint edges of $G-A$. The ratio can be made arbitrarily large by fixing a smaller $\epsilon$.

## 3. A common list for every future selection

There is a stronger alternative when the rounds can be chosen adaptively. Either we obtain the large-flow conclusion, or **every** remaining intrinsic near-maximum must reuse a positive fraction of the candidate labels with previously used partners. The list of partners is fixed before the near-maximum is specified.

Use the second line of the table, taking $\epsilon$ sufficiently small that $4\epsilon n<M(j)/8$. For the elementary line the same proof uses capacity $K=\lceil Cl^2\rceil$ and $4\epsilon nC/K<M(j)/8$, changing the active size in this adaptive conclusion to order $a/K$. In both cases use sampling probability $1/(1000K)$ in §2. The physical load is at most $2K$.

Start with $A$ excluded from search. At each successful step choose any intrinsic selection of size $C-j+1$ in the current search graph permitting at least $\epsilon a$ assignments with remaining capacities. Commit exactly $\lceil\epsilon a\rceil$ of these, delete the selection from search, and remove from search every tip whose total count reaches $K$. Extra tips for assignment are still taken from the original graph, subject to capacities. If $R$ rounds succeed they realize the large-flow conclusion. Between successes allow the following stalls.

Write $Z_x$ for the extra tips already used by $x$, $D$ for tips used at least $K/2$ times in committed records. Exclude $D$ permanently from search but allow its members to serve as extra tips until full. Throughout,
$$
 |D|\le 4\epsilon aR/K,\quad |Z_x|\le R,\quad
 \sum_x|Z_x|\le 2\epsilon aR .
$$
For a current intrinsic selection $T$ of size $C-j+1$ say a label repeats if some edge in $T$ is tipped by it and one of its previous partners in $Z_x$, allowing the partner **anywhere in the original graph**.

**Stall rule.** If $T$ admits fewer than $\epsilon a$ assignments and fewer than $a/4$ repeating labels, make a maximal tentative assignment. At least $3a/4$ labels are blocked by the quarter-set property. Discard assigned labels, repeating labels, $D$, and all newly filled tips outside $D$ (the latter set $D_T$ has size at most $2\epsilon a/K$). At least $a/4$ blocked labels remain for large $C$. Each has no bare option. Pick one opposite edge per such label. Its search tips are nonempty and all in $D_T$ by maximality and absence of repeats. **The edges are distinct** since a second remaining label tipping one could itself be used as a fresh partner. Cancel tentative assignments and delete the search vertices of $D_T$. Each charged edge becomes bare and cannot be charged again.

There are at most $2nC/a$ stalls costing at most $4\epsilon nC/K$. With $A$, the committed rounds and $D$, the total bill is below $M(j)/2$ for large $C$. Perform any available success or stall until $R$ successes or neither move applies. This is a finite existence argument without an efficient search assumption.

At early termination, **every** intrinsic selection of size at least $C-j+1$ in the final remainder has at least $a/4$ repeating labels, by taking a subset of the required size. At least $a/8$ have $|Z_x|\le16\epsilon R$. Each such $x$ has an actual partner $z$ tipping an edge in an earlier committed selection and an edge in the new one. The edges are disjoint, both tips see all four endpoints, and $xz$ is absent. The partners need not be live tips in the final remainder. The conclusion persists under any further induced deletion for all qualifying selections, and the unused price guarantees their existence after any further $M(j)/4$ deletions. There are no empty-list or empty-remainder exceptions.

For example, take another $R$ disjoint qualifying selections by successive deletion, possible since $RC\le M(j)/8$. They give at least $aR/8$ incidences at short-list labels. At least $a/16$ such labels each have at least $R/16$ incidences. For each, some single previous partner tips edges in at least $1/(256\epsilon)$ of these different new selections. These edges form a matching for that pair of tips. No disjointness across labels is asserted.

## 4. Where the return stops

Returning to the fixed-family small-flow case of §2, the payment in (2) is below $M(j)/4$. Even after deleting all old selections as well, there is room for $R$ disjoint fresh intrinsic selections of size $C-j+1$ by smaller-cap comparison, since $|Y|+2RC<B_j$. We can keep $A$ deleted too. Every fresh selection blocks all but at most $j-1$ of the same $16j$ pivots in the original graph. None of the old nonexceptional pairs can be used in an intrinsic selection in $H$, even if the old selections are restored.

The bound (4) is regional. For example, an intrinsic selection in $H$ that uses points from several good rounds may contain a pair from different rounds completing a triangle at a returned pivot. The flow has no arc for that pair. A global cap drop would require controlling these mixed pairs and the unexamined exterior. The small-flow alternative has not been excluded at first-failure order.

The [checks](all_blockers.py) compare (1) with direct assignments on small graphs and test both the return and the failure of unrestricted mixing.
