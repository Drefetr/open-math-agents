# Simultaneous replacements close fourteen

**Theorem.** In the setting of [Four demands](FourDemands.md), every choice of the four supported edges satisfies
$$
s+2r\ge15.
$$
For placement B the stronger conclusion is
$$
\boxed{g+b+h\ge4,\qquad s+2r\ge16.}
$$
Here $r$ counts repeated top memberships and $s$ counts single contacts outside the chosen eight ends in the union of the four tops. The proof works for symbolic $C$. It uses neither sharpness nor a restriction on supported exits.

[Fourteen §§1–3](Fourteen.md) excludes placement A and both eleven-edge links at fourteen. The degree identity excludes twelve-edge links there. We give a uniform proof for B, superseding the remaining cases in §§4–5 of that note.

## 1. A replacement from ownership alone

Keep the same four intrinsic tops $T_0,T_1,T_2,T_3$ of $G-v$ without an independent transversal. In placement B their matching edges are $01,23,45,67$. The square is $0274$, the paths are $0167,2354$, and their internal pairs are $16,35$. Write $K$ for all eight ends and $U$ for the union of the tops. Exterior points exclude $K$ and $v$. Here $D_p$ denotes the **ordinary** exterior points in $U$ of exact contact type $p$ of size two. Common neighbours and marks used for returning vertices are always evaluated in $G$.

Start with $N_G(a)$ for an internal point $a$. Remove $v$ and possibly some exterior points. We want to add square corners $b$ nonadjacent to $a$. For any one such addition, the remaining common neighbours of $a,b$ must be independent and must all see $b$ by marked edges. This suffices because $N_G(a)$ itself is safe. The common neighbours inside $K$ are independent and their edges to $b$ are marked at $v$.

Consider adding $0$ at $6$. If the only remaining exterior common neighbours are ordinary, they all belong to $D_{06}$. The [triple table](FourDemands.md#3-the-first-equality-graph) forces every one into $T_0$. **Since $0\in T_0$, this entire class is independent and all its edges to $0$ are marked.** A triangle or bare edge there would violate safety of that very top. No point of the class sees the internal common neighbour $1$. Thus the addition works even when no ordinary witness of $01$ exists.

This already resolves the shared $0123$ witness. It misses $6$, so $6$ can add $0$ after removing $v$. The clean cross test at corner $4$ in [Fourteen §5](Fourteen.md#5-removing-a-second-vertex) also gives $6\to4$. The two additions work together. Explicitly $(N_G(6)\setminus\{v\})\cup\{0,4\}$ is safe of size $C+1$. The same ownership argument works by symmetry at either end of either path.

## 2. Eight additions before accounting for exceptional points

Make one request for each internal pair and each of the four corners. For a corner of the same path use the nonadjacent internal point, as above. For a corner of the other path either internal point can be used. For example at corner $0$ with internal pair $35$, the ordinary classes $D_{03},D_{05}$ belong respectively to $T_2,T_1$. They are completely joined since $1,7$ can represent the other lists. If either class is empty, choose its source. Otherwise either source works since each class lies in the common neighbourhood of an edge from $0$ to the other class. This gives independence by four-clique exclusion and marks every required edge. All other cases follow by interchanging the paths and reversing either one, permuting lists with their matching edges.

The choices work when the only remaining exterior common neighbours for the chosen addition are ordinary. All additions at a fixed source can then be taken together. A pair of added corners is either nonadjacent or marked at $v$, and no triangle can use two added corners. Such a triangle would require a remaining neighbour of the source and both corners, impossible inside $K$ by triangle freedom and outside by the exact contact types. Three corners never form a triangle.

## 3. Charging exceptional points only once per affected source

A discarded request costs one. Removing an exterior point from one source neighbourhood costs one, regardless of how many additions that removal frees there. We can process all eight requests with total cost at most $b+h$.

* Remove every exterior point outside $U$ from each internal neighbourhood containing it. The cost is at most $b$.
* For a point of $U-K$ with $i$ internal contacts and $j\ge2$ corner contacts, remove it from each of its $i$ internal neighbourhoods. This costs at most $i+j-2$, its contribution to $h$.
* Points with no corner contact or no internal contact cannot interfere. For the remaining exceptional points $j=1$ and $i\ge2$. Group them by their sole corner. Each contributes $i-1$ to $h$.

If a corner group has total contribution at least two, discard both requests at that corner. For contribution one there is a single triple $z$. We need to retain just one request at the corner. Relabel the corner as $0$.

If $z$ misses $6$, the same-path addition at $6$ works. If its internal contacts are $1,6$, the cross request on $3,5$ works. The only remaining types are $036,056$, interchanged by reversing the second path. Take $036$.

The triple table allows only $T_0,T_2$ for $z$. If $z\in T_0$, use $6\to0$. The entire remaining exterior class, including $z$, belongs to $T_0$ and misses $1$, so §1 applies. Otherwise $z\in T_2$. Use the cross request. If $D_{05}$ is empty use $5\to0$. If it is nonempty use $3\to0$. Indeed $D_{03}\cup\{z\}$ is completely joined to $D_{05}$ by the same representatives $1,7$, which also miss $z$. This makes the first class independent with all its edges to $0$ marked. Its members miss the internal common neighbour $2$.

Every retained exceptional triple sees just one corner, so it creates no triangle using two additions. All joins and marks are properties of the original graph. Removing a point from a proposed safe set does not remove its ability to witness an edge in $G$.

## 4. Summing the four cap inequalities

Let $q$ be the number of discarded requests. At each internal source $a$ let $p_a$ be the number of exterior removals and $k_a$ the number of assigned additions. We have
$$
\sum_a k_a=8-q,\qquad q+\sum_a p_a\le b+h.
$$
An internal point is nonadjacent to every corner assigned to it, so the actual safe sets constructed above give
$$
\deg_G(a)-1-p_a+k_a\le C.
$$
Consequently
$$
8\le4+\sum_{a\in\{1,3,5,6\}}(C-\deg_G(a))+q+\sum_a p_a
\le4+g+b+h.
$$
This proves the theorem. In fact only deficits at the four internal points need be counted. The four safe sets are tested separately in the same graph, with all representatives and marks fixed.

At fifteen the only remaining possibilities from these results are A with $g+b+h=3$ or an eleven-edge link with $g+b+h=1$. No existence is claimed.
