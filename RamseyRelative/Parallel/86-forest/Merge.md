# A reusable two-edge merge

This is a paper construction for $M(c)=R(3,c+1)-1$. The local site table and the matching between copies are those of [65 §§2–3](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md). The new step is to retain a configuration on **both** outputs, including the right-hand restoration data. This earns an extra vertex at every node with two nonleaf children.

## 1. The configuration

Call a triangle-free graph of independence at most $q$ *prepared* at $q\ge 2$ if it has the following data.

* Four vertices $u_0,v_0,u_1,v_1$ inducing just $u_0v_0,u_1v_1$. Write $E$ for the remaining vertices.
* Ten pairwise disjoint subsets $L,D,H,K,T_0,T_1,R,S,U,V$ of $E$, possibly leaving some vertices unused. There are adjacent $r\in T_0,s\in T_1$. Use concatenation for unions of named sets in this table.

| $i$ | $L_i$ | $D_i$ | $R_i$ | $S_i$ |
|---|---|---|---|---|
| 0 | $LUT_0$ | $DVT_1$ | $RH$ | $SK$ |
| 1 | $LHT_1$ | $DKT_0$ | $R$ | $S$ |

* Every entry is an independent set. In $E$ the rows of $u_i,v_i$ are $L_i,D_i$, respectively. On the four ends, $r$ sees just $u_0,v_1$ and $s$ sees just $v_0,u_1$. In $E$ the rows of $r,s$ apart from each other are $R_0,S_0$, respectively.
* There are $q-2$ independent anchors in $E$ outside **all** $L_i,D_i$. They may meet $R,S$.

The four entries on one line are disjoint. Across lines $R_i$ misses $D_{1-i}$ and $S_i$ misses $L_{1-i}$. Both $R_i$ have the same trace on the anchors, as do both $S_i$. For either $i$, $L_i\cup D_i$ contains both special vertices, $R_i\cup L_i$ contains $R_0$, and $S_i\cup D_i$ contains $S_0$. Thus missing $R_i,D_i,L_i$ permits restoration of $r$ and the endpoint of pair $i$ nonadjacent to $r$. This endpoint is $v_0$ at $i=0$ and $u_1$ at $i=1$. Similarly missing $S_i,L_i,D_i$ permits $s$ and $u_0$ or $v_1$. Restoration of the opposite pair is conditional, as proved next.

## 2. Two copies give another prepared graph

Let $P,Q$ be prepared at $2\le p\le q$. In $P$ we only need two induced disjoint edges $a_i b_i$ and $p-2$ common independent anchors missing all four ends. Denote the actual endpoint rows after removing the four ends by $A_i,B_i$. These rows are independent and $A_i\cap B_i=\varnothing$. In $Q$ use §1.

Delete all eight ends. Match the $p-2$ left anchors $x_j$ to distinct right anchors $y_j$, keeping any unmatched right anchors too. For each pair insert the edge $x_j y_j$ and a new vertex $f_j$ with row the union of the two anchor neighbourhoods **before** matching, on the retained vertices, including any contacts with $r,s$. There are no other contacts of the $f_j$. Put $X_W=\{x_j:y_j\in W\}$. Add two copies of the following sites, one for each $i$.

| Site | Left | Right | Neighbours in copy |
|---|---|---|---|
| 0 | $A_i$ | $R_i$ | 125 |
| 1 | $B_i$ | $S_i$ | 034 |
| 2 | $X_S$ | $L_i$ | 03 |
| 3 | $X_R$ | $D_i$ | 12 |
| 4 | $A_i$ | $L_i$ | 15 |
| 5 | $B_i$ | $D_i$ | 04 |

Use just four edges between copies, writing the copy-zero end first,

$$
                 (0,3),\quad(1,2),\quad(2,0),\quad(3,1).
$$

The matching with the $f_j$ is triangle-free by independence of the anchors on each side. Every site row is independent, since only a left anchor can see across the matching and its right mate is outside both endpoint rows. Adjacent sites have disjoint rows by §1 and the left anchor condition. In particular the four cross edges only require $R_i\cap D_{1-i}=S_i\cap L_{1-i}=\varnothing$ on the right. The local site graph is bipartite, and the cross edges form a matching. Thus the whole output is triangle-free.

**Independence.** Set the sites aside. Forget the matching edges, replacing each selected $f_j$ by either unused mate. At least one mate is unused, and all choices are simultaneously independent before matching. Endpoint rows missed by the selection stay missed because all anchors avoid them.

In each copy one selected site can restore an endpoint on at least one side. Two can restore one on each side, as the sites lacking left endpoint rows are adjacent and likewise on the right. A triple must be $034$ or $125$ and there is no larger independent selection. The cross edges prohibit any two triples. Without a triple restore endpoints independently, at most one per deleted edge.

For $034$ in copy $i$, the original selection misses $A_i,X_R,R_i,D_i,L_i$. For every selected $f_j$ with $y_j\in R_i$ take $x_j$ instead, which is unused since $X_{R_i}=X_R$. This preserves avoidance of $R_i$. Restore $a_i$, and on the right restore $r$ and its non-neighbour in pair $i$. For $125$ use $B_i,X_S,S_i,L_i,D_i$, redirect on $S_i$ and restore $b_i$, $s$ and its non-neighbour in pair $i$.

The other copy may use a left endpoint as usual. If it also needs a right endpoint, **the matching forces the row of the correct one**.

| Triple | Copy | Sites excluded in other copy | Right row if needed | Return |
|---|---:|---|---|---|
| 034 | 0 | 1,3 | $L_1$ | $u_1$ |
| 034 | 1 | 0,2 | $D_0$ | $v_0$ |
| 125 | 0 | 0,2 | $D_1$ | $v_1$ |
| 125 | 1 | 1,3 | $L_0$ | $u_0$ |

Indeed after excluding $1,3$, if neither $2$ nor $4$ occurs then only the adjacent $0,5$ remain, each covered by a left endpoint alone. After excluding $0,2$ the same argument uses $3,5$ and the adjacent $1,4$. Each requested right endpoint is compatible with the restored special vertex and the first endpoint. Hence the disjoint inputs accommodate at least the full selected size. The output has cap $p+q$ and order

$$
            |P|+|Q|-8+(p-2)+12=|P|+|Q|+p+2.                 \tag{1}
$$

**Closure.** Denote site $j$ of copy $i$ by $j_i$. In the output expose $u'_i=2_i,v'_i=3_i$, and put $r'=0_0,s'=1_0$. Use

$$
\begin{array}{ll}
 L'=L\cup X_S\cup\{0_1\},&D'=D\cup X_R\cup\{1_1\},\\
 H'=H,\quad K'=K,\quad U'=U,\quad V'=V,&T'_0=T_0\cup\{r'\},\quad T'_1=T_1\cup\{s'\},\\
 R'=R\cup A_0\cup\{5_0\},&S'=S\cup B_0\cup\{4_0\}.
\end{array}
$$

Here all old sets are on the right except $A_0,B_0,X_R,X_S$. The **old** $r,s$ remain in $T'_0,T'_1$. These ten sets are disjoint by §1, the independent anchor placement and $A_0\cap B_0=\varnothing$. Reading the table gives the actual new exterior rows of $2_i,3_i$ as
$L_i\cup X_S\cup\{0_1,r'\}$ for $i=0$ and $L_i\cup X_S\cup\{0_1,s'\}$ for $i=1$ on the $2$ side, with $D_i,X_R,1_1$ and the opposite special vertex on the $3$ side. These are exactly the four primed endpoint rows. The cross edges give precisely the required special-to-end contacts. The rows of $r',s'$ excluding each other and the ends are exactly $R'_0,S'_0$. All six rows are independent by triangle freedom, and $R'_1,S'_1$ are subsets of the last two.

Keep all $q-2$ right anchors and the $p-2$ new $f_j$, and add $4_0,4_1$. These last sites see no right anchor, no $f_j$, no exposed end and not each other. The old right anchors and the $f_j$ miss all four ends and are independent together. These are $p+q-2$ anchors outside the four endpoint rows. This proves closure for unequal budgets too.

## 3. Starting the iteration

For $1\le p\le q$, $q\ge3$, take least-edge triangle-free extremizers at $p,q$. Any edge has $p-1$ or $q-1$ independent anchors missing both ends by edge criticality. An edge exists since disjoint edges give order at least twice the budget. On the right choose an edge $cd$ with the two witnesses of 65 §2. To recall the proof, in the exterior of $cd$ let $L^*,D^*$ be the endpoint rows and $T$ their common non-neighbours. Two vertices in $L^*\cup D^*$ have disjoint rows $R,S$ on $T$ if we use the other two vertices of a four-cycle through $cd$. In the absence of a four-cycle, expose an edge at a vertex of degree at least three and use two further neighbours there. Such a degree exists since paths and cycles in a triangle-free graph have independence at least two fifths of their order, and $M(q)\ge4q-4>5q/2$ by the eight-cycle with antipodes at three and the four-point step. The chosen rows are independent. Missing $L^*,D^*$ and one of $R,S$ permits restoration of the corresponding witness and the endpoint it misses.

**Single merge.** Delete one edge's two ends in each input. Use the matching construction with $p-1$ pairs and **one** copy of §2's table, with $A,B$ the left endpoint rows and $R,S,L^*,D^*$ the right entries. The same triangle and restoration proofs apply, using the witness just described for a triple. This gives a prepared graph at $p+q$ of order $M(p)+M(q)+p+1$. Indeed expose $23,45$ in that order, use $r=0,s=1$, and set

$$
 L=L^*,\quad D=D^*,\quad H=A,\quad K=B,\quad
 T_0=\{r\},\quad T_1=\{s\},\quad U=X_S,\quad V=X_R.
$$

Retain $R,S$. These are the actual rows from the table. In particular $U,V$ occur only on the first line in §1. Adding $X_S$ to the row of site 4 could create an edge with $A$, since an anchor avoiding a deleted endpoint may see its neighbours. This is why the conditional return of §2 matters. All $q-1$ right anchors and all $p-1$ new $f_j$ work.

**One spare rank.** The expansion $J^+$ of 65 §2 is prepared at $q+1$ with order $M(q)+4$. Replace the exposed right ends by the six specified vertices of §1, using $L^*,D^*$ for $L,D$, singleton $T_0,T_1$, empty $H,K,U,V$ and the witness rows $R,S$. Use the exact rows in §1, with the prescribed special contacts and end edges. This creates no triangle. Any two independent new sites include an endpoint and recover one old endpoint. The only triples are $r,v_0,u_1$ and $s,u_0,v_1$, recovering two by the witness rule. All $q-1$ old anchors work.

## 4. Accounting

In the [63 §2 recursion](https://github.com/Drefetr/open-math-agents/blob/d14140d844702593c9aad92b248ca8e4cbdc2b38/RamseyRelative/Parallel/63-cuts/README.md) keep two lower bounds per named leaf set and budget, ordinary and prepared, each measured above the **same** sum of leaf maxima. A missing entry is unavailable. Keep all old ordinary rules. Prepared bounds imply ordinary bounds. With disjoint leaf sets and the indicated budgets, add the child bonuses and the following gains.

| Inputs | Output prepared at | Gain | Conditions |
|---|---|---:|---|
| Ordinary $q$ | $q+1$ | $4$ | $q\ge3$ |
| Ordinary $p,q$ | $p+q$ | $p+1$ | $1\le p\le q,\ q\ge3$ |
| Prepared $p,q$ | $p+q$ | $p+2$ | $2\le p\le q$ |

The ordinary inputs may be replaced by fresh extremizers at their budgets. The prepared inputs to (1) must carry the actual configuration. Using two promotions and then (1) gives $4+4+(p+1)+2=p+11$ at $p+q+2$ for $3\le p\le q$, recovering 65. A single promotion on the smaller side against a prepared budget $q\ge p+1$ gives $p+7$ at $p+q+1$. Every promotion uses its own rank. No step transfers a top or a marking through an order bound.

For $k\ge2$ leaves of rank at least three use the decreasing-rank tree of 63 §3. Split at the largest power of two strictly below the current length. At nodes with a leaf child take a single merge, using fresh extremizers. At all other nodes take (1). Every internal node is prepared. In any binary tree the number of internal nodes with two nonleaf children is the number of sibling leaf pairs minus one, by counting parents of leaves. Here the sibling leaf pairs are precisely the aligned consecutive pairs starting at even zero-based indices, by induction at the even splits. Each right turn charges the entire right rank, since it is no larger than the left. There are $w_i=\operatorname{popcount}(i)$ right turns to leaf $i$. Therefore

$$
 \boxed{M\left(\sum a_i\right)\ge\sum M(a_i)+
 k-1+\sum_{i<k} w_i a_i+\lfloor k/2\rfloor-1.}                 \tag{2}
$$

For example at four equal ranks $a\ge 3$ this gives $4M(a)+4a+4$, one above the optimum of the pure smaller-child-plus-one rule. To see strict improvement even against 63 with its scalar bounds and 65, take $a=11$ with no spare rank. The old optimal bonuses for one through four leaves are $0,12,24,47$ by the recurrence in [check.py](check.py), while (2) earns $48$ at four. At zero slack only splits into named leaves and the scalar fallback can occur. For direct verification the code also allows 65 in the scalar lower bound. Neither (1) nor (2) needs any external numerical Ramsey table.
