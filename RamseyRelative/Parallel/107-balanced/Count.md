# Missing pairs across all exposures

This is an independent route to excluding maximum degree nine under the old residual. The [new balanced construction](README.md) bypasses the degree analysis altogether.

## 1. The exact loss at a vertex

Work in an actual triangle-free graph $P$ with diameter two. For each edge $vz$ let its two witness lists be $N(v)-z$ and $N(z)-v$. A witness's outer row consists of its neighbours outside $N(v)\cup N(z)$. Assume that no three witnesses from the **union** have pairwise disjoint outer rows.

At $v$ of degree $d\ge4$ put $L=N(v)$ and for $x\notin N[v]$ let $K_x=L\cap N(x)$, $k_x=|K_x|\ge1$. Keep the cliques with their multiplicities. Write $H$ for their union on $L$, and $H_z$ for the graph supplied by just the cliques **missing** $z$, on $L-z$. This is exactly the same-side intersection graph at $vz$. Indeed any common outer contact avoids $v,z$, and every such contact belongs to one of the retained cliques.

The missing labels of a pair $a,b$ belonging to at least one clique are precisely

$$
  L\setminus\bigcup_{x:\,a,b\in K_x}(L\setminus K_x)
   = \bigcap_{x:\,a,b\in K_x} K_x.
$$

**Mixed triple lemma.** This intersection is exactly $\{a,b\}$. If $z$ were a third label in the intersection, pick one such $x$ and expose $vz$. The opposite witness $x$ is adjacent to both $a,b$. Its outer row is disjoint from both of theirs by triangle freedom. The triple forces $a,b$ to share an outer contact, giving a clique containing $a,b$ and missing $z$, a contradiction. Hence $H_z=H-z$ for every $z$. In particular any pair in a clique of size at least three is covered at least twice. This uses both ends of the **same edge**.

Put $c_z(a,b)=|\{x:a,b\in K_x,\ z\notin K_x\}|$ and $E=\sum_x(k_x-1)$. The union count with its exact overcount is

$$
\begin{aligned}
 \sum_x(d-k_x)\binom{k_x}{2}
 &=\sum_z e(H_z)+
    \sum_z\sum_{\{a,b\}\subset L-z}(c_z(a,b)-1)_+\\
 &\ge d\left\lfloor (d-2)^2/4\right\rfloor .
\end{aligned}
$$

Each complement is triangle-free, so the last step is Mantel on $d-1$ points. As $k(d-k)\le\lfloor d^2/4\rfloor$,

$$
 E\ge\left\lceil
 \frac{2d\lfloor(d-2)^2/4\rfloor}{\lfloor d^2/4\rfloor}
 \right\rceil,\qquad
 m=1+\sum_{a\in L} d_P(a)-E\le1+dD-E,
$$

where $m=|P|$ and $D$ is maximum degree. The identity counts the two-step walks out of $v$. At $d=D=9$ this gives $E\ge11$ and **$m\le71$**.

## 2. Keeping large cliques

Since any triple of $L$ survives some exposure, $\alpha(H)\le2$. For $d=9$, $e(H)\ge16$ by Mantel. We prove **$E\ge16$** with only the hypotheses of §1.

If every $k_x\le4$, put one unit on the pair of a two-set, and half a unit on each pair of a three- or four-set. The total from $x$ is at most $k_x-1$, strictly less for three. Every covered pair receives at least one unit by the mixed triple lemma. This gives the bound.

Otherwise fix a clique $K=K_x$ of size $k\ge5$. For $y\ne x$ put $j_y=|K_y\cap K|$. For every $z\in K$ all pairs of $K-z$ occur in cliques missing $z$. Thus

$$
 \sum_{y\ne x}(k-j_y)\binom{j_y}2\ge k\binom{k-1}2,\qquad
 \sum_{y\ne x}(j_y-1)_+\ge
 \left\lceil k(k-1)(k-2)/\lfloor k^2/4\rfloor\right\rceil.
$$

On $L-K$ the projected cliques must leave at most two connected components because three components would supply an independent triple. Joining a clique of size $b$ reduces the count by at most $(b-1)_+$. The inside and outside charges together cost at most $k_y-1$ for each $y$, with a unit lost whenever it meets both parts. Including $x$ gives

$$
 E\ge k-1+
 \left\lceil k(k-1)(k-2)/\lfloor k^2/4\rfloor\right\rceil+(7-k)_+ .
$$

The five bounds in order are $16,20,24,28,34$. Equality at 16 would require $k=5$ with no crossing clique. Then the other four labels form a clique in $H$ since two nonadjacent ones and a point of $K$ would be independent. Joining them costs at least three, one more than budgeted.

**Equality at 16.** Only the small-clique case remains. Mantel equality gives $H=K_4\sqcup K_5$. Every pair of $H$ receives exactly one unit, so there are no three-sets. For a pair in a four-set its only other covering set must also be a four-set. Both lie in a component of size at most five, so they share a third label, contrary to the mixed triple lemma. Thus all covered pairs have unique two-sets.

In the Ramsey residual this equality is impossible. Use the pinned results [91 §5](https://github.com/Drefetr/open-math-agents/blob/3778ff131de1949b36fceb777a18c68e78fb1c91/RamseyRelative/Parallel/91-redirect/README.md) and its §4 spare-anchor test. Expose any $vz$. The two surviving cliques each have at least three labels. For any pair in one, two labels in the other give a four-cycle in the **disjointness** graph, since all four cross intersections are empty. By 91 (7) the pair's common row meets every exterior top. Its single point must therefore occur in every top. Take the three pairs from a triple of the first clique. Their three points are distinct since the covering sets have size two. These give three singleton transversals in any one top and leave a spare anchor, contradicting 91 (5). This gives **$E\ge17$**, hence $m\le65$ if $D=9$.

## 3. The remaining rank

Here assume the old residual of [94 §6](../94-synthesis/Bridge.md), in particular $p\ge12$, $m=M(p)$, $M(p+1)=m+4$ and $M(2p+1)=2m+p+5$. By [92 §3](https://github.com/Drefetr/open-math-agents/blob/82742033da2a8bb0d360d04cbb9acf8998986f48/RamseyRelative/Parallel/92-equality/README.md) and [its witness lemma](https://github.com/Drefetr/open-math-agents/blob/82742033da2a8bb0d360d04cbb9acf8998986f48/RamseyRelative/Parallel/92-equality/Witnesses.md) every extremizer is critical and has the properties of §1. Assume $D=9$.

The [66-point graph](kolodyazhny66.g6) proves $M(13)\ge66$. It is the graph6 data of [M. Kolodyazhny, 2016, graph 3-14-66-1](https://www.ramseygraphs.org/graph/3-14-66-1). Both controls below verify it from scratch. Thus $p\ge13$ contradicts $m\le65$. At $p=12$ we have $m\ge62$.

Expose an edge at a degree-nine vertex. [91, Four](https://github.com/Drefetr/open-math-agents/blob/3778ff131de1949b36fceb777a18c68e78fb1c91/RamseyRelative/Parallel/91-redirect/Four.md) supplies at least five different whole anchor sets there. The following contradiction works for **each** such set $I$ separately, even if we use only the existence from criticality. Write $r_y=|N(y)\cap I|$ for the $n=m-13\ge49$ remaining points outside the ends and the eleven anchors.

* Every $r_y\ge1$. An exterior point without a contact enlarges the top of the exterior. A witness without a contact could be inserted along with its opposite endpoint.
* At most two have $r_y=1$. At a top two such outsiders cannot have the same contact, since both could replace it. Nonadjacent swaps with distinct contacts are excluded by [65 §3](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md). Apply this to $I$ with either endpoint. Its mate is already a swap, so no point outside the witness lists can have a single contact and each independent list supplies at most one. This is the path restriction of [90 §5](https://github.com/Drefetr/open-math-agents/blob/466cef0b94e3c23aabb1f82e6fe34ed23cc8412e/RamseyRelative/Parallel/90-path/README.md). No assumption on which pentagon completes such a path is required.
* We have $\sum r_y\le99$, while all 55 pairs of $I$ must be covered by diameter two.

Let $t\le2$ count the singles and $s=\sum(r_y-2)_+\le99-2n+t$. Thus $n\le50$. The pair count is at most $n-t+s(s+3)/2$, by concentrating the excess. For $n=50$ it is at most 50, and for $n=49,t\le1$ at most 53. For $n=49,t=2$ only $s=3$ all at one point can work, since splitting $2+1$ adds only $5+2$ to 47. This gives one five-contact point, 46 doubles and two singles, yielding 56 pairs with multiplicity.

At the five-contact point apply §1 to those five neighbours. Every triple has a pair with a second common neighbour, so at least four of the ten pairs repeat by Mantel. These repeats are counted among the same $n$ points, as neither endpoint sees $I$ and $I$ is independent. At most 52 distinct pairs are covered. This excludes $D=9$ without the new construction.

**Control scope.** [check.py](check.py) checks the projected arithmetic and counts the 69,092 independent thirteen-sets of the 66-point graph, checking that none can be continued in the enumeration. Its greedy cliques bound every remaining prefix. [audit66.cpp](audit66.cpp) decodes separately, checking triangles as edges are inserted, and counts *every* independent set by increasing indices without a clique bound. Both get 420 edges, independence 13 and the same top count. This positive witness is used only in this note. No finite Ramsey upper bound enters.
