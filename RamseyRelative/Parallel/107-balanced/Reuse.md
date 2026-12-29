# Reusing the actual output

The [balanced proof](README.md) suffices for the six-constraint application. This paper supplement shows how to use unequal inputs directly and how to keep the two exposed edges on the output, including the restoration data needed on the right of another merge.

## 1. Two different exposures

Take triangle-free graphs $P,Q$ of orders $n,m$ and caps $3\le p\le q$. In each assume an exposed edge with a full independent exterior set of size $p-1$ or $q-1$, respectively, and two disjoint independent transversals of all such sets in that exterior. The outer rows of §1 of the main proof qualify since a missed row would allow the witness and its opposite endpoint. In particular these data exist on suitable exact extremizers at both ranks.

Use $A,B$ and $C,D$ for the endpoint rows. Call the two transversals $U,W$ on the left and $R,T$ on the right. Shrink $W,T$ separately to inclusion-minimal transversals. Each has a point with a private full exterior set, meaning a set meeting the shrunken row in just that point. Otherwise a point could be removed. Use these two full sets as anchors. Retain all $q-1$ right anchors for future use, matching just $p-1$ of them, including the private point. Match the private points to each other and choose the rest arbitrarily. This gives a fixed matching $x_i y_i$ with

$$
                   x_i\in W\ \Longleftrightarrow\ y_i\in T .
$$

Use the same sites and old-neighbour rule for $f_i$ as in the main proof, with three specifications.

* At 4 attach $f_i$ for $y_i\in T$.
* At 1 attach $f_i$ for $x_i\in U$.
* At 8 use $X_R=\{x_i:y_i\in R\}$ in place of the left $U$.

Both modified refill rows are independent by the argument for (3) in the main proof. No $f_i$ sees both adjacent sites 1 and 4. The row $X_R$ misses $W$ by matching and misses the endpoint rows by construction. Those are the only nonempty left rows at neighbours of 8. The right row at 8 is $C$ and avoids every right anchor. All triangle tests therefore hold.

In the main proof's extra-request table every left $U$ request contains 1, so its own forbidden refill vertices are absent. Both right $R$ requests contain 8, so send every selected $f_i$ with $y_i\in R$ to $x_i$, which is excluded by 8. The $W,T$ requests are unchanged. Missing a transversal while both endpoint rows are missed leaves at most $p-2$ or $q-2$ old points in that column, exactly the bound needed. Thus no unshrunk witness is required for this step. The output has cap $p+q+1$ and order $n+m+p+6$. The construction works for the given inputs, even if their orders are below their respective Ramsey maxima.

## 2. Two exposed edges and their restoration data

Use either the balanced graph as originally given or §1's graph. Write $Y=U$ in the original graph and $Y=X_R$ in §1. Let $F$ be the set of all refill vertices, $F_T$ those adjacent to 4. Expose

$$
           (u_0,v_0)=(8,\mathrm X),\qquad (u_1,v_1)=(9,5),
           \qquad r=4,\quad s=2 .
$$

The four ends induce precisely these two edges. The adjacent $r,s$ see precisely $u_0,v_1$ and $v_0,u_1$, respectively, among the ends. Away from all four ends the actual endpoint rows are

| $i$ | $L_i=N(u_i)$ off the ends | $D_i=N(v_i)$ off the ends |
|---|---|---|
| 0 | $Y\cup C\cup\{4,7\}$ | $W\cup D\cup\{0,1,2\}$ |
| 1 | $B\cup C\cup\{1,2\}$ | $A\cup D\cup\{0,4\}$ |

All $F$, **all** right anchors and site 3 are independent together and miss these four rows. There are $(p-1)+(q-1)+1=p+q-1$ of them. For the balanced construction here take $q=p$ and full lists. Put

$$
 R_0=R_1=T\cup F_T,\quad S_0=A\cup R\cup\{3\},\quad S_1=R\cup\{3\}.
$$

These are subsets of the rows of $r,s$, respectively, so each is independent. The following weaker conditions suffice for [86 §2](https://github.com/Drefetr/open-math-agents/blob/e08a0340ed6071ec9c944cd95fa985c14a8252fe/RamseyRelative/Parallel/86-forest/Merge.md).

1. Within each line $L_i,D_i,R_i,S_i$ are pairwise disjoint. Also $R_i$ misses $D_{1-i}$ and $S_i$ misses $L_{1-i}$.
2. $R_0,R_1$ have identical anchor traces, as do $S_0,S_1$.
3. Avoiding $L_i,D_i,R_i$ in the remainder permits inserting $r$. Avoiding $L_i,D_i,S_i$ permits inserting $s$.

For 1, use the two lists above and $Y\cap W=\varnothing$. For 2, the only difference is $A$, which contains none of these anchors. For 3, $r$ sees $1,2$ and $T\cup F_T$ off the ends. Both 1 and 2 are covered by $D_0$ or $L_1$, as appropriate. The off-end row of $s$ is $A\cup R\cup\{3,4\}$, with 4 covered in both lines and $A$ covered by $D_1$. Each insertion is of a fresh point because both $r,s$ themselves are excluded by $L_i\cup D_i$.

**Consequence.** Let $b=p+q+1$. For a further triangle-free graph of cap $2\le a\le b$ and order $h$ with two induced disjoint edges and $a-2$ independent anchors missing all four ends,

$$
                M(a+b)\ge h+(n+m+p+6)+a+2 .
$$

Indeed use that further graph on the left and the output above on the right in the two-copy table of 86 §2. To see explicitly why the weaker conditions suffice, remove the four ends on each side, match $a-2$ anchors by the ordinary refill rule, and call the new left endpoint rows $A_i,B_i$. Let $X_R,X_S$ now denote the left mates of matched right anchors in $R_i,S_i$, independent of $i$ by 2. Use these rows in copy $i$.

| Site | Left | Right | Local neighbours |
|---|---|---|---|
| 0 | $A_i$ | $R_i$ | 125 |
| 1 | $B_i$ | $S_i$ | 034 |
| 2 | $X_S$ | $L_i$ | 03 |
| 3 | $X_R$ | $D_i$ | 12 |
| 4 | $A_i$ | $L_i$ | 15 |
| 5 | $B_i$ | $D_i$ | 04 |

From copy 0 to copy 1 add just $03,12,20,31$. There are no site contacts to the **new** refill vertices. The cross edges are a matching. Their row disjointness follows from 1 on the right and endpoint avoidance on the left. Within each copy adjacent rows are disjoint by 1 and the anchor conditions. Each site avoids a full matched pair. This proves triangle freedom, since the local site graphs are bipartite.

A singleton restores one endpoint, a pair one on each side. In each column the sites without endpoint rows are adjacent, so these requests are available. With no triple the requests are compatible across the two copies by the induced edges. The only triples are 034 and 125, and the cross matching forbids two triples. For 034 restore the left first endpoint, and on the right redirect refills off $R_i$ using site 3. Restore $r$ by 3 above and its nonadjacent endpoint on this edge. For 125 restore the left second endpoint and use site 2 to avoid $S_i$, restoring $s$ and its nonadjacent endpoint. If the other copy needs a right endpoint, the possible requests are exactly as follows.

| Triple | Its copy | Forbidden sites in other copy | Compatible right endpoint |
|---|---|---|---|
| 034 | 0 | 1,3 | $u_1$ |
| 034 | 1 | 0,2 | $v_0$ |
| 125 | 0 | 0,2 | $v_1$ |
| 125 | 1 | 1,3 | $u_0$ |

With 1,3 forbidden, either 2 or 4 calls for the first endpoint, or only the adjacent 0,5 remain and a left endpoint suffices. With 0,2 forbidden use 3 or 5 for the second endpoint, or pay the adjacent 1,4 on the left. This proves the summed cap. The order change is $-8+(a-2)+12=a+2$. This argument asserts one further merge with the displayed data. It does not require the stronger ten-set representation of 86 §1.
