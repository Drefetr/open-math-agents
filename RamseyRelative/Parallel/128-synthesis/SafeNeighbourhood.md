# Paying for a return from a common safe neighbourhood

**Result.** Every independent pool of size $p$ in one first failure forces a transversal bound on paths and triangles at its neighbourhood. No paired rows, bipartite links or preliminary smaller-cap opening are assumed. Write $M(j)=R(3,j+1)-1$, $\Delta_j(C)=M(C)-M(C-j)$ and
$$
 g(b)=\max(0,M(b)-2b),\qquad M(0)=0.
$$
The price for the obstruction list below is at least
$$
 \boxed{\displaystyle
  1+\max_{1\le a\le p}
     \left(\Delta_a(C)-a+g(p-a)-\lfloor aC/p\rfloor\right).}       \tag{1}
$$
The term with $a=p$ is a neighbourhood deletion. At the other end one cheap return permits using the full remaining pool with **marked** contacts, even if every link contains many odd cycles. The saving comes from paying the return out of a single safe set of size at most $C$. Section 3 gives the stronger simultaneous version.

## 1. The obstruction list

Use the [first-failure hypotheses](StructuralGuide.md) in $G$, of order $M(C)+1$ and safe rank $C$. Fix any independent $I$ of size $1\le p\le C$. On $N_G(I)$ list the following sets, with bare and marked status always taken in $G$.

* Each singleton with two or more neighbours in $I$.
* Both ends together of every original bare edge inside the neighbourhood.
* Both ends together of every neighbourhood edge with an endpoint bare-adjacent to a label in $I$.
* The three vertices of each triangle inside the neighbourhood.

For any transversal $X$ put $J_i=N_G(i)-X$ and $J=\bigcup_i J_i$. The rows are disjoint. The union is safe in $G$, so
$$
                          \sum_i |J_i|=|J|\le C.                         \tag{2}
$$
Every original bare neighbour of a label still present is isolated in $G[J]$. Conversely these three properties force $X$ to hit the list. Each obstruction uses at least two labels. For instance a triangle cannot lie in one link by four-clique exclusion. The triangle test can involve three different labels.

## 2. One smaller-cap output

Take any nonempty $A\subseteq I$, $a=|A|$, $B=I-A$, $b=p-a$. For $i\in A$ delete all remaining original bare neighbours and a minimum vertex cover of $G[J_i]$. Write
$$
       r_i=|J_i|-\alpha(G[J_i-L_i]),\qquad
       L_i=\{v\in J_i:iv\text{ bare in }G\}.
$$
This is exactly the stated cost because $L_i$ consists of isolates. Write $Y$ for the union of these deletions. Every originally safe selection outside $I\cup X\cup Y$ can take $A$ in $G$. Independence excludes conflicts using two labels.

Remove $I,X,Y$. On the remaining exterior $P$ keep every original edge. For $b>0$ take one triangle-free graph $Q$ of order $M(b)$ and independence number $b$, with a maximum independent set labelled by $B$. Install only the $M(b)-b$ nonlabels as sites with their induced edges. Give a site $v$ the union of the rows $J_i$ of its label neighbours in $Q$. All these rows survive since $Y$ only uses rows of $A$.

Each site row is triangle-free. Adjacent sites see disjoint rows by triangle-freeness of $Q$ and disjointness in (2). Thus site edges are bare and there is no four-clique. An edge of $P$ receiving a new tip was marked in $G$ by safety of $J$. Hence every output-safe exterior part $T$ was safe in $G$, even if an old tip disappeared and a new one took its place. This is why using the intrinsic rank of $G[P]$ alone would be inadequate.

Let $D$ be the labels adjacent in $Q$ to a selected set $S$ of sites. Then $S$ is independent and $|D|\ge |S|$, since the unseen labels can join $S$ in $Q$. For each $i\in D$ a selected site covers the whole row $J_i$. Its contacts to original bare neighbours are bare by isolation in the union and disjointness across site edges. The two ends of any edge in $J_i$ cannot both be selected because they form a triangle with that site. Thus $T$ takes back all of $D$ together with $A$ in $G$. The output rank is at most $C-a$.

For $b=0$ omit the sites. Alternatively keeping all of $B$ unchanged instead of replacing it always works, because $A$ can still be returned. The better order is therefore
$$
                 M(C)+1-|X|-\sum_{i\in A}r_i-a+g(b).
$$
By smaller-cap comparison this is at most $M(C-a)$. Consequently, with the $r_i$ sorted increasingly,
$$
             |X|+\sum_{j=1}^a r_{(j)}
                \ge \Delta_a(C)+1-a+g(p-a) \quad(1\le a\le p).      \tag{3}
$$
The cheapest $a$ cost at most $\lfloor aC/p\rfloor$ by (2), proving (1). One can subtract $\sum_i\alpha(G[J_i-L_i])$ from $C$ inside this floor. In particular each nonempty marked part saves at least one unit in the sum before averaging.

## 3. Charging a common deletion exactly

There is no need to decide which labels will return before cleaning the neighbourhood. For fixed $A$ append to the section 1 list all original bare neighbours of $A$ as singleton requirements and every link edge at $A$ as a pair. Let $\tau_A$ be the transversal number of this enlarged list. Then
$$
             \tau_A=\min_{X\text{ hits section 1}}
                        \left(|X|+\sum_{i\in A}r_i(X)\right).
$$
One direction uses $X\cup Y$ above. In the other take an optimal transversal itself as $X$, leaving all the indicated costs zero. Thus the best excess over the smaller order within this construction is exactly
$$
        \max_{\varnothing\ne A\subseteq I}
                   \left[1+\Delta_{|A|}(C)-|A|+g(p-|A|)-\tau_A\right].
$$
An improvement is to keep the extra requirements for $A$ but impose section 1 **only on $B$**. After any such common deletion the return of $A$ is unconditional and only $B$ needs the site construction. The same order proof works without (2) for the entire pool. This relaxation can reduce the cost for fixed $A$. The averaging argument uses the common list first so that $A$ may be chosen last.

For an additional interpretation of (1), take a maximal disjoint family from the original list. Its union hits the list, so if the right side of (1) is $D>0$ there are at least $\lceil D/3\rceil$ obstructions disjoint on their exterior vertices. Labels can recur. A pairwise distance-four pool has empty list. More generally an empty list forces
$$
                C\ge p\big(\Delta_1(C)+g(p-1)\big).
$$
This restricts even pools with no bipartite links. It also applies when many marked edges run between rows.

## 4. A restriction inside every smaller-cap remainder

Let $H$ be **any** four-clique-free graph of intrinsic rank at most $k<C$, with $\ell=M(k)-|H|$. For example $H$ may be the remainder after a return, with no requirement on adjacency to the vertices returned. Recompute all statuses in $H$. Partition an independent set in $H$ into groups $B_j$ and take the union of their section 1 lists, each computed separately in $H$. Then
$$
          \ell+\tau\left(\bigcup_j\mathcal L_H(B_j)\right)
                          \ \ge\ \sum_j g(|B_j|).                        \tag{4}
$$
Indeed delete one common transversal. Install the section 2 construction separately for every group, without returning any labels and without site edges between groups. All old edges receiving tips were marked in $H$. Even when different groups have overlapping rows their sites cannot spoil a bare site contact in another group, since that would require a site edge between groups. The decoded labels coexist by independence. This proves (4) directly by order at cap $k$. It also works for the relaxed version of section 3 by taking a partition of $B$ and appending the requirements for $A$ in $G$.

In particular a pool of size $b$ at mutual distance at least four in $H$ forces $\ell\ge M(b)-2b$. At zero slack, **every nonadjacent pair with no common neighbour has a path of length three** on which some edge is bare or the two internal vertices belong to a triangle in the union of the two neighbourhoods. Indeed apply (4) to the pair, using $g(2)=1$. A triangle straddling the neighbourhoods supplies such a path by a crossing edge. In a graph with all edges marked the triangle must use a neighbourhood edge of one label and a tip adjacent to the other. This strengthens plain diameter three without assuming anything about the chromatic number of either link.

There is a simultaneous path version. Fix any matching of $m$ pairs on an independent set. For each pair list every common neighbour as a singleton, the internal vertices of every three-edge path with a bare edge as a pair, and every triangle inside the union of the two neighbourhoods as a triple. The union has transversal number at least $m-\ell$. These lists have the same hitting test as section 1, since after deleting the common neighbours any remaining edge within one link is marked and neither endpoint is bare-adjacent to its label if incident to such an edge. Project each record arbitrarily to one of its exterior vertices. In the bipartite graph joining pairs to their projected points, every subfamily of $r$ pairs has at least $r-\ell$ neighbours by (4). Hall therefore gives distinct representatives to all but at most $\ell$ pairs in **every** projection.

## 5. Control with no inexpensive doubled rows

For each of $p$ disjoint modules take $p$ disjoint pentagons as a base and $3p$ independent tips adjacent to every base vertex. Choose one tip per module as the pool. Every edge is marked and the graph is four-clique-free. A safe selection in a module takes either just base vertices or tips with an independent base selection. Its rank is $5p$, giving $C=5p^2$ and equality in (2). The list is empty and each $r_i=3p$. In particular (3) charges exactly $3pa$ for these prescribed covers.

At threshold one, doubling any $j>0$ selected labels by [independent rows](GroupedRequests.md) requires at least $pj$ extra deletions outside the pool. In each such module either delete all other tips or hit every pentagon, since a remaining tip makes each intact cycle edge selectable and an odd cycle has no independent vertex cover. Even one group of size $j$ recovers at most $M(j)\le j(j+3)/2$ sites by the ordinary degree recurrence $M(j)\le M(j-1)+j+1$. This bounds a partition too by superadditivity. For $p>1$ this falls short of $(p+1)j$.

Yet section 2 with $a=1$ produces an output of rank at most $C-1$ of at least the input order for all sufficiently large $p$, since $M(p-1)-2(p-1)\ge 3p+1$ eventually. Indeed the [unbounded ratio construction](ReturnSlots.md#2-a-recovery-theorem) and disjoint union imply $M(n)/n\to\infty$. There is no need for the input to be a first failure for the construction. These disconnected controls are below Ramsey order and separate only the indicated mechanisms on the given pool. Pure deletions, higher thresholds and other pools are unrestricted.

[Checks](safe_neighbourhood.py) test the marked output, the common deletion identity and the control calculation. This is a symbolic paper proof. It leaves open whether a pool violating the price must exist in a first failure.
