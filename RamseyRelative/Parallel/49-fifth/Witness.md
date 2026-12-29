# A single crossing on both sides of one host

This paper construction tests the [joint criterion](README.md) with actual **nonextendible** independent sets of rank $C-2$.

## Statement

There is a noncolourable $K_4$-free host of exact safe cap $C\ge8$ with one bare neighbour $b$ at $r$, signable off $r$. In **every** such signing and on **each** orientation there is a specified three-point cover as in the question. Even after link completion the following hold on that orientation, with its own $T$.

* $\alpha(T)=C-1$. The cross graph between $R_b,R_z$ is one edge and isolates.
* No choices of component flips and an independent fifth row in the domain
  $$
  \mathcal D=V(T)\cap\left(V(G_0)\cup\bigcup_{s\in\{r,b\}\cup A}N_G(s)\right)
  $$
  succeed. Here $G_0$ is the whole pre-marker graph below, including sender interiors. The domain contains every contact of the five deleted labels, of either colour or bare.
* For $R_b\cup R_z$ two actual near demands suffice and are inclusion-minimal. For $\mathcal D$ six near demands suffice. Allowing points outside $\mathcal D$, one three-point row works for all flips.

The order is below the Ramsey obstruction. No assumption about minimum marked size is used.

## 1. The two orientations

Use two colour names relative to a reference edge. Give $r$ eight marked neighbours $x,y,z,t,a,d,e,f$ with precisely these link edges.

| Colour | Edges |
|---|---|
| red | $xy,za,zd,xe,tf$ |
| blue | $xt,xa,yd,ze,zf$ |

The link is triangle-free. No spoke assignment works. If the spokes to $x,z$ are both red, those to $y,d$ are forced blue, violating $yd$. Blue and red respectively force opposite requirements at $a$, red and blue at $e$, and two blue spokes force both $t,f$ red, violating $tf$.

For each colour $c$ make a separate copy of the following additions. Use $p=f$ for red and $p=d$ for blue, so $zp$ has the other colour. Take five fresh points $h,k,w,v,u$ in this copy.

* At $z$ put the rim $p,k,w,v,u,p$ with successive colours $c,\bar c,c,\bar c,c$. The spokes from $z$ to $k,u$ have colour $c$ and those to $w,v$ have colour $\bar c$.
* Give $h$ edges of colour $c$ to $k,w$.
* Use a **single** new $b$ for both copies, adjacent to both $h$'s and to $r$.

There are no other initial edges. The three edges at $b$ are bare. Off $r$ the only initial triangles are the five at $z$ per rim and $hkw$ per copy. They are split. There is no $K_4$ since the rims are chordless, $h$ misses $z$, the root link is triangle-free and there are no further common neighbours connecting the pieces.

Force all prescribed colours relative to one fresh disjoint reference edge by a separate distant positive or negative sender per prescribed edge, as in [Forced §1](../../DegreeThree/Forced.md) and [31 §2](https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/README.md). No sender touches $r,b$. Signal distance at least four and otherwise private interiors ensure every triangle involving an interior vertex belongs to its sender and no $K_4$ is introduced. The colours extend independently off $r$ and are forced up to common inversion. Remove unused sender edges in no triangle. Call this graph $G_0$.

In red use $A=\{x,y,z\}$, in blue $A=\{x,t,z\}$. The table gives the covers and sole internal retained edges $xy,xt$. No omitted root rim edge can be addable. Switching just that edge would give a good signing off $r$ violating its sender. In particular completion changes nothing. Each omitted $zp$ also has the displayed blocker $k$.

In orientation $c$ the copy of colour $c$ supplies the sole crossing $hk$. Indeed $R_b$ consists of both $h$'s. In this copy $hk,hw$ are retained but only $zk$ of $zk,zw$ is retained. In the other copy neither $h$-edge to its rim is retained. No sender interior sees both $h$ and $z$, since $hz$ is not a signal and neither is a reference endpoint.

## 2. Making the pairs actual demands

Let $Q=V(G_0)-\{r,b,z\}$, $m=|Q|$. Give each $s\in Q$ a private marker $m_s$ adjacent to it, except that $x$ gets two such markers $x_1,x_2$ instead. Introduce $e_1,e_2$ and add just these edges among the auxiliary points so far.
$$
 x_1m_y,\quad x_2m_t,\quad x_1e_1,\quad e_1e_2,\quad e_2x_2 .
$$
Thus $x,x_1,e_1,e_2,x_2$ form a pentagon.

Use $\ell=6$ target pairs, three per copy,
$$
                         hp,\qquad kw,\qquad vu .
$$
Use the binary tree of 31 §2 with these **pairs** as leaf indices. Take a full binary tree with six leaves in the listed order, red first, splitting off the first remaining leaf at each step. Introduce one vertex per leaf, adjacent to the two markers of its target. At each internal node introduce an adjacent pair. One sees all leaves below its left child, the other all below its right child. Add no further edges. Every new edge since $G_0$ is bare. The two markers at any leaf are nonadjacent, no leaf sees both members of an internal pair, and the marker edges create no triangle. Thus the previous signing and crossing properties persist.

Set $C=m+\ell+2$. Among the tree vertices at most $\ell$ can be taken safely, and equality needs a leaf. Indeed $j>0$ selected leaves branch at $j-1$ nodes where neither member of the pair is available. Without leaves the bound is $\ell-1$. Outside the tree and $\{r,b,z\}$ there are at most $m+1$ selections by the $m-1$ ordinary marker pairs and the pentagon bound two.

Only equality in both bounds can threaten $C$ since $rb$ is bare. Any selected leaf then forces both its target points, as their markers are unavailable. With $h,p$, the point $b$ is prohibited and $r,z$ cannot both join because of $rzp$. With $k,w$ or $v,u$, the point $z$ is prohibited by a triangle and $r,b$ cannot both join. This proves the upper bound.

## 3. Six near demands and the escape

Take red. For blue interchange $y,t$ and the indices $1,2$ throughout the argument, using that copy's target pairs. Delete $r,b,x,y,z$ in the notation after relabelling.

For any one of the three target pairs of the chosen copy take both endpoints, its leaf and one point from every internal pair chosen to miss this leaf. Include the markers of all $s\in Q$ except the two endpoints and $x,y,t$. Complete the set in either of two ways.
$$
                \{m_y,m_t,e_1\}\qquad\text{or}\qquad
                \{x_1,m_t,e_2\}.
$$
These sets are independent in $T$. The only possible old edge within a target is omitted, tree choices avoid conflicts, and the displayed triples are independent. Their total size is
$$
                 2+\ell+(m-5)+3=m+\ell=C-2 .
$$
The first set misses $U_x$, the second $U_y$. Neither target endpoint sees $x$ or $y$ in the host. For $p=f$ the additional old link contact is $t$, with the corresponding statement for $d$ after relabelling.

All six are maximal in $T$. Ordinary pairs are occupied at one end, target markers see their leaf, and each other leaf sees the selected member at the first branching from the chosen path. The remaining special graph contains the bare path
$$
                     t,m_t,x_2,e_2,e_1,x_1,m_y .
$$
Both displayed triples dominate the path. None of these demands can be obtained by taking subsets of tops.

To attain $C-1$ in $T$, use target $kw$ and replace the triple by $\{t,x_2,m_y,e_1\}$. The point $t$ sees neither $k$ nor $w$. This gives an independent set of the claimed size. Any independent set of $T$ can take $r$ safely by the cover property, proving both $\alpha(T)=C-1$ and $S(G)=C$.

In fact every top uses four points of the path by the bound $\ell+(m-3)$ elsewhere. The path has just one independent four-set, its odd positions. Thus the independent row $\{t,m_y\}$ hits every top **twice** and hence every near extendible to a top. It misses each of the second kind of displayed nears. Testing just tops and their subsets would incorrectly accept this row.

In the pool the $hp$ demand traces only at $h$ and $kw$ only at $k$, with $hk$ retained. Either demand alone admits a choice and together they are impossible. For the larger domain, outside $G_0$ the only candidates present in the two alternative sets for a given target are $m_y$ in the first and $x_1$ in the second. These are adjacent. Thus an independent row in $\mathcal D$ must hit **each target pair itself**. Choosing $h$ precludes both $k,w$, so the row must take $p$. This excludes $k,u$, forcing both $w,v$, which are adjacent. These near demands are unchanged by every flip.

Finally $\{t,e_2,m_y\}$ is independent in $T$. Removing it leaves just two disjoint edges on the displayed path. Every independent set avoiding it has size at most
$$
                    \ell+(m-3)+2=C-3
$$
by the other ordinary pairs and the tree bound. Thus this fifth row works for every flip. The host order is $2m+3\ell+4=2C+\ell$, below $M(C)+1$ since $M(C)\ge4C-4$ here. Disjoint bare edges give larger exact caps, adding one endpoint per edge to each trace and increasing the escape bound by the same amount. Even allowing all extra endpoints in the domain, choose the endpoint off the proposed row independently on each edge.
