# Two copies of a triangle-free graph with five distinguished vertices

## 1. The construction lemma

Let $a\ge4$ be an integer and $H$ a finite simple triangle-free graph with $\alpha(H)\le a$. Write strings of digits for sets. Suppose the following hold.

* There are five distinct independent vertices $L=\{\ell_1,\ldots,\ell_5\}$. Every independent $a$-set contains at least four of them or has **exactly** the trace $Y=245$ on them.
* There is an independent set $T$ of $a-4$ vertices outside $L$ anticomplete to $\ell_1,\ldots,\ell_4$. Adjacency to $\ell_5$ is allowed.

Then
$$
                  M(2a-1)\ \ge\ 2|H|+a+1.                    \tag{1}
$$
Here $|H|$ counts vertices and $M(q)$ is the largest triangle-free order at independence at most $q$. The second hypothesis follows from the first when $|H|\ge M(a-1)+2$. Indeed $H-\ell_5$ has an independent $a$-set, whose trace must be $1234$. Take its other vertices.

We use ordinary matched pairs on $T$. The extra five vertices interact with the two copies of $L$ so that the sum of the two independence budgets decreases by one. The proof below handles arbitrary independent sets, including sets outside $L$ which do not extend to maxima.

## 2. Edges and triangles

Take two copies of $H$ and denote their five distinguished vertices by $A_i,B_i$. Use $A_D=\{A_i:i\in D\}$ and similarly $B_D$. All neighbourhoods in the following instructions are taken in the **original copies**, before any new edges.

1. Match the two copies of each $t\in T$. Add one vertex $g_t$ adjacent to the union of the two open neighbourhoods of $t$.
2. Between the two five-sets add every edge **except** the three rectangles
   $$
   A_{12}\times B_{34},\qquad A_{34}\times B_{12},\qquad
   \{A_5\}\times\{B_5\}.
   $$
3. For $i=1,2,3$ add a vertex $d_i$ with old neighbours $N(A_i)\cup N(B_i)$.
4. Add two adjacent vertices $e,f$. Give $e$ the old neighbours $A_{12}\cup B_{34}$ and $f$ the old neighbours $A_{34}\cup B_{12}$. Include also $ed_1$ and $fd_2$. There are no other edges beyond those specified and the two original copies.

Each old vertex has at most one neighbour in the other copy or has all its neighbours there in the independent five-set. Hence there is no triangle of old vertices. Each $g_t$ sees independent neighbourhoods avoiding the other matched labels and $t$ itself. Among the ten distinguished vertices it can see only $A_5,B_5$, whose pair was omitted. Each $d_i$ sees independent old neighbourhoods containing neither distinguished vertices nor matched labels. Each of $e,f$ has an independent old neighbourhood by the omitted rectangles. The new vertices induce the path $d_1,e,f,d_2$ and isolates. The two old neighbourhoods on each path edge are disjoint. This rules out every triangle.

The order is $2|H|+(a-4)+3+2=2|H|+a+1$.

## 3. Reduction to the fifteen vertices

Take an independent set of the output. For each selected $g_t$ choose an unused copy of $t$, available because the matched pair was joined. **Now forget the matching edges on the copies of $T$**, keeping all edges between the five-sets. Substitute the chosen vertices for the selected $g_t$. This preserves size and gives an independent set in the graph with the matching edges forgotten. The original neighbours were excluded by $g_t$, all replacements are mutually compatible by independence of $T$, and no remaining new vertex sees a replacement.

Write $X_A,X_B$ for the selected old vertices outside the two five-sets after substitution. Let $R,S\subseteq\{1,2,3,4,5\}$ be the indices available on the respective sides, meaning $A_i$ has no neighbour in $X_A$ or, on the second side, $B_i$ has no neighbour in $X_B$. These tests are within the original copies. In particular **all** of $A_R$ can join $X_A$ there, and all of $B_S$ can join $X_B$ there. Define
$$
 \epsilon(D)=\mathbf{1}_{\,|D|\ge4\ \mathrm{or}\ D=Y},
 \qquad b(D)=|D|-\epsilon(D).
$$
The trace hypothesis gives
$$
 |X_A|\le a-1-b(R),\qquad |X_B|\le a-1-b(S).                 \tag{2}
$$
In fact a set with trace $D$ has size at most $a-1+\epsilon(D)$.

Let $h$ count the selected vertices among the ten $A_i,B_i$, let $m$ count the selected $d_i$, and let $j$ count the selected $e,f$. A selected $d_i$ requires $i\in R\cap S\cap123$. We will show
$$
                       h+m+j\le b(R)+b(S)+1.                 \tag{3}
$$
Adding (2) proves the independence bound $2a-1$ and hence (1).

## 4. Proof of the local inequality

For any $D$, at most $b(D)$ of its elements belong to any fixed subset of $1234$ of size at most three. This follows from $5\in Y$ and the definition at size four or more. In particular $m\le\min(b(R),b(S))$.

**At most one side contributes distinguished vertices.** Say all are on the left, allowing $h=0$. Then $h\le |R|$. For $j=1$ we have $h\le b(R)$ because either of $12,34$ meets $Y$ and every four-set. Use $m\le b(S)$ to get (3). The right side works the same way.

**Both sides contribute and $j=0$.** All selected distinguished vertices lie in one of the three omitted rectangles. Indeed the sets of permitted opposite labels for the three left groups are disjoint. Assign each selected $d_i$ to an available copy of index $i$ outside that rectangle. At least one copy lies outside, and different indices give distinct copies. Thus $h+m\le |R|+|S|$, enough unless both $\epsilon$ values are one. If both sets have size at least four, $h+m\le4+3=7$ suffices. If either set equals $Y$, then $m\le1$ and $h+m\le4+1=5$ suffices.

**Both sides contribute and $j=1$.** For the rectangle consisting of $A_5,B_5$, count $A_5$ and all $m$ vertices against $b(R)$. This works because $m\le2$ by the edge to the chosen site, $|R|\ge1+m$, and $m\le1$ when $R=Y$. Count $B_5$ against $b(S)$.

For a larger rectangle use the following assignments. The last column lists all assignments that can be needed, applied only when the indicated vertex is selected.

| Site | Possible distinguished vertices | Assignments |
|---|---|---|
| $e$ | $A_{34}, B_{12}$ | $d_2\mapsto A_2$, $d_3\mapsto B_3$ |
| $f$ | $A_{12}, B_{34}$ | $d_1\mapsto B_1$, $d_3\mapsto A_3$ |

The assigned vertices are available, distinct and outside the indicated rectangle. Each side now uses at most three specified indices from $1234$, so $h+m\le b(R)+b(S)$. This finishes (3).

The argument uses only one $H$. In particular it needs neither a transferable signing on a second block nor simultaneous realization of traces produced by different signings.
