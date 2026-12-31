# Conditional depth and common neighbours after a common opening

Here the deletion is one common set of $k$ points. At the greedy opening of [ForestPrices](ForestPrices.md), write $a_X$ for $C$ minus the largest size of an intrinsically safe set through $X$ in the remainder $H$, with value infinity if there is no such set. Use subscripts $x$ and $xy$ for one and two points. For distinct $x,y$ put $t_{xy}=|N_H(x)\cap N_H(y)|$.

**Pair theorem.** For every pair in this one remainder,
$$
       a_x+a_y\ge k\quad\Longrightarrow\quad
       \boxed{\ a_{xy}\le\min(k-1,t_{xy}-1)\ }.                     \tag{1}
$$
In particular the pair is never bare. Except in the equality case characterized in Section 4 the contact price is at least $a_{xy}+2$. There is no hypothesis of a vertex at the deficit ceiling. At the ceiling the active-record bound in [MarkedDepth](MarkedDepth.md) can be stronger.

The proof pays the mark cost of complete bipartite interactions of arbitrary sizes between copies. The simultaneous version below works with any number of matched requests. The limiting obstruction is an actual safe set whose deficit is below a sum of scores, with a discount for taking both ends of a pair with few common neighbours.

## 1. A list with variable losses

Let $G$ have maximum order $n=L(C)>M(C)$ and then minimum marks at the least failing cap. Safety excludes triangles and bare edges in the graph being used. After $k\ge1$ greedy deletions of a vertex of largest current marked degree, let $g_x$ be the marked degrees in $H$, $D$ their maximum and $\ell=m(G)-m(H)$ the loss of edges in triangles. We use only $\ell\ge kD$ and $\ell>0$, by monotonicity and the presence of a triangle in $G$.

On a support $A\subseteq V(H)$ distribute $k$ requests with positive multiplicities $h_x$ summing to $k$. Start with complete independent blow-ups, indexing extra copies of $x$ by $1,\ldots,h_x$. Copy $i$ can drop contacts to an arbitrary set $L_{xi}$ of at most $i$ old neighbours outside $A$. Keep all edges among copies for now. This graph is four-clique-free.

One may also add edges between copies of nonadjacent labels provided each new edge is bare in the final graph. No new triangle arises. If the added mark count over $H$ is less than $\ell$, there is a safe selection of size $C+1$ by minimality. Write $U$ for its old part and $B$ for the labels with selected copies. For each $x\in B$ let $j_x$ be the number selected and $l_x,p_x$ the least and greatest selected indices.

There is a safe set $T$ of $H$ through $B$ with
$$
                 C-|T|\le \sum_{x\in B}p_x-1 .                    \tag{2}
$$
Indeed $U$ is safe since no old bare edge acquires a tip. For each $x\in B-U$ use its least selected copy to represent $x$. Remove from $U$ the union of their loss lists, then insert the missing labels. Every projected triangle would have been present on the representatives, and every bare edge would have been retained without a tip. Hence the result is safe. Each missing label costs at most $l_x-1$ net points and $j_x+l_x-1\le p_x$. Using $|U|=C+1-\sum j_x$ gives (2). In particular a large withdrawal budget is legitimate even though the ordinary single-copy exchange allows only one loss.

## 2. A simultaneous score

Choose a matching $P$ on $A$ of requested pairs, each having all common neighbours outside $A$. For a pair $xy$ order its $t=t_{xy}$ common neighbours arbitrarily. Copy $i$ at $x$ drops the first $\min(i,t)$ and copy $j$ at $y$ the last $\min(j,t)$. If $xy$ is absent, add all cross-copy edges with $i+j\ge t$. If present, keep all cross-copy edges.

Whenever $i+j\ge t$ that contact is bare. Indeed no old common point survives on both rows, no copy can be a common tip by the condition on $A$, and two added edges incident at a copy have their other ends in a single independent fibre. This also proves that adding all the indicated edges simultaneously is legal. Consequently if both labels occur in $B$ then
$$
                             p_x+p_y\le t-1.                         \tag{3}
$$

For each unmatched label use losses of up to $i$ marked neighbours outside $A$ at index $i$, as many as available. Define
$$
\begin{aligned}
 L &=\sum_{x,i}|L_{xi}\cap N_{\rm marked,H}(x)|,\\
 E &=\sum_{xy\in P,\ xy\ {\rm marked}}
             |\{(i,j):1\le i\le h_x,\ 1\le j\le h_y,\ i+j<t_{xy}\}|\\
   &\quad+\sum_{xy\ {\rm marked\ in}\ H,\ x,y\in A,\ xy\notin P} h_xh_y .
\end{aligned}
$$
The added marks are at most $\sum h_xg_x-L+E$. Old-to-copy edges can only be marked over marked edges, and the first sum in $E$ accounts for all possible marks between paired fibres. Thus use the test whenever
$$
               E< \ell-kD+\sum_x h_x(D-g_x)+L .                    \tag{4}
$$

**Conclusion.** There is a nonempty $B\subseteq A$ with
$$
 a_B < \sum_{x\in B}h_x -
        \sum_{xy\in P:\ x,y\in B}(h_x+h_y-t_{xy}+1)_+ ,            \tag{5}
$$
and every pair represented twice has $t_{xy}\ge3$. This follows by (2) and (3) on a single selection. The condition counts labels, so the latter statement means both distinct ends occur. Equivalently one may test each safe $T$ by maximizing the right side over $B\subseteq A\cap T$. On a fully available pair the contribution is
$\max(h_x,h_y,\min(h_x+h_y,t_{xy}-1))$.
This maximum also allows choosing just one end. A deficit at least the resulting score for every $T$ gives strict mark descent.

## 3. When the mark bill is automatic

Suppose $P$ contains every marked edge between labels. For a marked pair, charge each counted $(i,j)$ to $i$ on the first side if $i\ge j$ and otherwise to $j$ on the second. Each index pays at most its loss count, since a charged index is below $t$ and has at most that many partners of smaller or equal index. Index one on the second side pays nothing but loses one marked contact. Thus $E<L$ if there is any marked pair.

More generally (4) is automatic under this matching hypothesis if there is any unmatched label of positive marked degree, since all its marked neighbours are exterior. If all degrees on the support vanish, $\ell>0$ suffices. For a paired nonedge with positive marked degrees it is possible that none of the common contacts is marked. In this case, if there is remaining capacity at any index, one may fill it with additional exterior marked losses. This preserves (3). Without a strict saving use (4) explicitly.

**Proof of (1).** Each $a_x\le k-1$ by [MarkedDepth](MarkedDepth.md), or by a one-label test above. Thus the hypothesis requires $k\ge2$. Choose $h_x+h_y=k$ with $1\le h_i\le a_i$. Use the single pair. For an edge the preceding argument applies, including a bare edge whose endpoints have other marked contacts (use the spare capacity at $t=0$). For a nonedge with a common contact marked at one end, place that point first in the loss order at that end, giving $L>0$. For a nonedge with no saving, if $t\ge1$ and all common contacts are bare, dropping them may use up the entire budget.

For the remaining nonedge case, (4) can fail only when $\ell=kD$, $g_x=g_y=D>0$. At the last index on side $x$ replace the prefix length by $\min(h_x-1,t)$ and also drop one marked contact there. This saves a mark. Add the cross edges whenever the actual prefix and suffix lengths sum to at least $t$. Both labels must occur by (2) since a singleton would violate $h_i\le a_i$. Now $p_x+p_y\le t$, giving (1). The case $t=0$ allows all cross edges and is impossible. In every case where (3) applies directly we obtain $a_{xy}\le t-2$.

## 4. What equality requires

Suppose $a_x+a_y\ge k$ and $a_{xy}=t-1$. We have just seen that the vertices are nonadjacent, every common contact is bare at both ends, and $\ell=kD$ with $g_x=g_y=D>0$. Also $t>\max(a_x,a_y)$ by definition.

Take any allowable split $h_x+h_y=k$ as above. Choose **any** $h_x$ common points as the first $h_x$ in the ordering, and **any** marked neighbour $z$ of $x$. This time retain the full prefix loss at the last index and additionally withdraw $z$ there. This deliberately exceeds the list budget by one. The mark saving is strict. Use the original cross rule $i+j\ge t$.

If both labels occur, their greatest indices sum to at most $t-1$. Their dropped common lists are disjoint. No common point occurs in $U$, since it has a retained bare contact to at least one selected copy. Thus restoring absent labels costs at most the one deletion of $z$, paid by insertion of $x$ if needed. This yields a selection through both of size at least $|U|\ge C+1-(t-1)$, impossible.

Only the last copy of $x$ can occur. Indeed a selection using only the other side fails (2), and one using any earlier $x$ copy can represent $x$ by the least index as before. Therefore $U$ is a safe $C$-set. It misses $x$ and must contain all $h_x$ prescribed common points and $z$. Otherwise insertion after at most $h_x$ deletions contradicts $a_x\ge h_x$. Even with all losses we get $a_x\le h_x$, hence equality. After removing just the common points, $z$ must participate in a triangle blocking insertion of $x$, since $xz$ is marked and withdrawing $z$ suffices.

Reverse the roles to get $a_y=h_y$. Thus the only possible exception to $t\ge a_{xy}+2$ requires
$$
     a_x+a_y=k,\qquad
     \max(a_x,a_y)<t\le k .
$$
For either endpoint **every** subset of the common neighbourhood of size its deficit and **every** marked neighbour of that endpoint have the joint maximum witness just proved. Different choices need not have the same witness.

## 5. A two-sided Ramsey price

For every pair in (1) put $a=a_{xy}$ and $B_j=n-M(C-j)$. Let $P_x$ consist of the bare neighbours of $x$ together with a vertex cover of its triangle link, chosen to avoid $y$. Define $P_y$ symmetrically. If $xy$ is an edge these covers necessarily include all common neighbours. The choices can be optimized jointly. Then
$$
 B_{a+2}\le k+2+|P_x\cup P_y|.
$$
Indeed clear both endpoints and the union. An intrinsically safe set of the remainder can take both endpoints back in $H$. The link covers block all triangles including those using both endpoints. Thus its size is at most $C-a-2$, and smaller-cap comparison applies. Taking the whole neighbourhoods minus the other endpoint yields
$$
 a+1\le t_{xy}\le k+2+\deg_H(x)+\deg_H(y)
                    -2\,\mathbf{1}_{xy\in E(H)}-B_{a+2}.
$$
The lower endpoint increases by one outside Section 4. Also **each** common neighbour $w$ has $\deg_H(w)\le C-a$, since $N_H(w)$ itself is safe through the pair. These constraints use the original remainder even if the added copies have withdrawn many contacts.

The argument gives no reason that a greedy opening must have two deficits summing to $k$. For smaller individual deficits (5) retains the simultaneous test but can be defeated by a cheap selection across several pairs. This is a symbolic paper result. [Checks](paired_depth.py) test the projected selections, strict charge and exceptional withdrawal argument.
