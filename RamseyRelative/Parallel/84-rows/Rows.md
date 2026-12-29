# Testing the two shores on the same selections

These paper tests use the equality hypotheses of [77, Bridge §4](../77-synthesis/Bridge.md) **without** the rank-eleven improvement. They apply more generally whenever the indicated order and rank hypotheses hold. [Rank](Rank.md) ultimately rules out the fourteen-label setting.

## 1. The interface and the two-site test

Use actual ranks $a,b$ with $a+b=C$ at a least failing cap. The shores $A,B$ are anticomplete, $|A|=M(a)-1$, $|B|=M(b)$, and all separator incidences are bare. Comparison at smaller caps is used only for order. No secondary optimization is used. Put
$$
 P_x=N_A(x),\quad R_x=N_B(x),\quad P(Y)=\bigcup_{x\in Y}P_x,\quad U(Y)=\bigcup_{x\in Y}R_x.
$$
Each row is independent. All triangles lie within shores, so intrinsic safety there agrees with ambient safety. In every installation below the new vertices have independent old rows. Adjacent new vertices have disjoint old rows and the new site graph has no triangle. Thus new edges are bare, old marks are unchanged, and there is no new $K_4$.

For each separator vertex $x$, the order of $B+x$ forces rank $b+1$. Its top consists of $x$ and a $B$-top missing $R_x$. Consequently $P_x$ hits every $A$-top, since otherwise the two tops could be joined through $x$. If $xy$ were a separator edge, $A+x+y$ would retain cap $a$, impossible in order $M(a)+1$. Hence the separator $Z$ is independent. Define
$$
 f_A(Y)=a-\rho(A\setminus P(Y)),\qquad f_B(Y)=b-\rho(B\setminus U(Y)).
$$
Returning $Y$ to maximizers on both domains gives
$$
                         f_A(Y)+f_B(Y)\ge |Y|.                    \tag{1}
$$

**Two arbitrary independent hits.** Let $I,J\subseteq A$ be independent sets each meeting every $A$-top. They may be equal. They intersect, since otherwise two sites with rows $I,J$ joined by a bare edge would give order $M(a)+1$ at cap $a$. Install the two sites without an edge instead. Single-site selections cost at least one rank. If their union met every safe $(a-1)$-set, the double selection would also fit cap $a$. Therefore
$$
                  \rho(A\setminus(I\cup J))=a-1.                  \tag{2}
$$
In particular the original $A$-rows meet pairwise. Whenever $P(F)\subseteq I\cup J$ for $F\ne\varnothing$, one and the same safe $(a-1)$-set avoids **all** the rows of $F$. Neither hit needs to contain a whole row from each label assigned to it. Individual rows may be split across both.

Join $x,y$ in $L$ if $P_x\cup P_y$ contains an edge. A bipartite $L[F]$ supplies the two independent hits by taking unions on the classes, repeating a hit if necessary. One may independently enlarge either union in $G[A]$. In particular a new row can be included when each of its points has no neighbour in at least one of the two hits. Assign points to those hits, using independence of the row. For several new rows the assigned parts must also be independent within each class. This tests the actual points even when the enlarged label family is no longer bipartite in $L$.

## 2. A common top and the cost of incompatible extensions

No independent $I\subseteq B$ hits all $B$-tops. Otherwise adding one site with row $I$ would contradict the order bound at $b$. By (2) every label pair has $f_A=1$, so (1) implies that $R_x\cup R_y$ hits every $B$-top for $x\ne y$. There must be an edge in this union, necessarily between $R_x\setminus R_y$ and $R_y\setminus R_x$.

For $x\notin Y$ let $E_x(Y)$ be the points of $U(Y)$ with a neighbour in $R_x$, and put
$$
                F_x(Y)=U(Y)\setminus(R_x\cup E_x(Y)).
$$
If $F_x(Y)$ is independent, take a $B$-top $T$ missing $R_x\cup F_x(Y)$. This works always for $Y=\{y\}$. The **same** $T$ meets every one of the other thirteen rows in the fourteen-label case, by the pair test. For each $y\in Y$ every point of $T\cap R_y$ is outside $R_x$ and sees a point of $R_x\setminus R_y$. [Rows84.lean](Rows84.lean) proves these assertions for an arbitrary family of tops under the independent avoidance and pair hypotheses.

Here is a quantitative version without compatibility. For any vertex cover $D$ of $G[F_x(Y)]$ there is a $B$-top $T$ avoiding
$R_x\cup(F_x(Y)\setminus D)$. For **all** $W\subseteq Z$,
$$
                |T\cap U(W)|\ge f_B(W)\ge |W|-f_A(W),              \tag{3}
$$
since deleting the trace leaves a safe set outside $U(W)$. For $W\subseteq Y\cup\{x\}$ the trace lies in $E_x(Y)\cup D$. In particular, with $k=|Y|+1-f_A(Y\cup\{x\})$,
$$
       \rho(D)\ge k-\rho(E_x(Y)),\qquad
       |D|\ge k-\sum_{u\in R_x}|N_B(u)\cap U(Y)|.                 \tag{4}
$$
This bounds the rank and vertex cost of making the extensions compatible. Independently of a chosen $x$, every vertex cover of $G[U(W)]$ contains a safe subset of size at least $|W|-f_A(W)$. Take a top missing the independent complement of that cover inside $U(W)$ and apply (3).

**Distinct representatives.** Suppose a safe $(a-1)$-set avoids $P(F)$, for example by (2). For every nonempty $W\subseteq F$,
$$
                      f_A(W)=1,\qquad f_B(W)\ge |W|-1.            \tag{5}
$$
For every $B$-top $T$, the traces $R_y\cap T$ on $F$ thus admit distinct representatives after omitting at most one label, by Hall's theorem with one common dummy point. If $x\in F$ and $T$ misses $R_x$, apply (3) to $W\cup\{x\}$ for every $W\subseteq F\setminus\{x\}$. All of $F\setminus\{x\}$ now match into $T$. With $Y=F\setminus\{x\}$ the representatives can therefore be taken in $E_x(Y)\cup D$ for the top above. With $D=\varnothing$ they are distinct endpoints of edges towards $R_x$.

For example if a top misses $R_x$ and meets each of $R_y,R_z$ only at the same point, (3) forces $f_A(\{x,y,z\})\ge2$. The three labels form an $L$-triangle. Furthermore each of the three $A$-rows contains a point seeing both other rows, or else one could split that row between the other two hits as in §1. The two neighbours need not be distinct.

## 3. An extra site beyond the family

For a nonempty family $F$ as in (5), every safe set in $B\cup F$ can take the same avoiding $(a-1)$-set. Its cap is at most $b+1$. Add a new vertex adjacent precisely to $F$. It meets no triangle. Selecting that vertex excludes $F$ and leaves cap $b$ on the old vertices. Therefore the new graph also has cap at most $b+1$. Since $B$ remains unsignable, smaller-cap comparison and [77, Bridge (1)](../77-synthesis/Bridge.md) give
$$
                  |F|+1\le\min\{\Delta(b+1),\, b-2\}.              \tag{6}
$$
Indeed its order is $M(b)+|F|+1$ and the witness return bound at $b+1$ is $M(b)+b-2$. The comparison requires $b+1<C$, as holds here.

At the fourteen-label equality $m=\min(a,b)=11$ and $M(C)=M(a)+M(b)+m+1$. As $A+x$ is unsignable at full order, $\Delta(a)\le a-3$ by the same return bound. Merge at $(a-1,b+1)$ in increasing order to get
$$
 \Delta(b+1)\le\Delta(a)+m-\min(a-1,b+1)\le a-2.
$$
Thus **$|F|\le8$**, irrespective of which shore has rank eleven. Every nine labels have $f_A\ge2$ and induce an odd cycle in $L$. The conclusion covers all independent enlargements and split rows in §1.

Two new nonadjacent vertices can be used in (6) if there are independent $I,J\subseteq B\setminus U(F)$ whose union hits every $B$-top. Give them rows $F\cup I,F\cup J$ in $B\cup F$. Selecting both now costs one rank on $B$ and excludes $F$, as required. This yields $|F|\le7$ in that subcase. In particular at eight, for any two distinct outside labels $x,y$, some $B$-top meets $R_x\cup R_y$ only inside $U(F)$, by testing the two trimmed rows. This intersection must be nonempty.

More generally for any family $F$ with $k=f_A(F)$ and $b+k<C$, a single safe $(a-k)$-set avoids its rows. Add $k$ independent vertices with row $F$ to $B\cup F$. The same proof gives $|F|+k\le M(b+k)-M(b)$. These tests use actual tops before any order replacement.
