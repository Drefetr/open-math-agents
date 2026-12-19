# An order-33 witness has at least 143 edges

Let $Q$ be a $K_4$-free edge-minimal obstruction to a red/blue edge colouring avoiding monochromatic triangles, of order 33 after discarding isolates, with maximum degree at most thirteen. Then $F=2|E(Q)|-8\cdot33\ge22$. The proof compares the sets omitted by **different** failed path prescriptions in this same witness. It uses no bare-edge repair bound, signing assumption or host contact calculation.

Use the [order-32 proof](../../by_high/H35/Path.md) and [prescribed-path rank proof](../../simultaneous_selection/round5/PathRank.md) with their historical graph and catalogue inputs. The new integer checks are in [Path33.py](Path33.py). Run `python3 -B Path33.py` here with Python 3.11+ and a C++17 compiler. An optional argument supplies an existing seed file, checked by digest. The proof is computer-assisted outside Lean.

## The only possible exception

Suppose $F\le20$. All degrees below are in $Q$ unless specified. A light vertex has degree eight, a heavy vertex degree at least nine. For a set $T$ put
$$
 x(T)=\sum_{v\in T}(d(v)-8),\qquad
 \Delta(T)=8|T|+2x(T)-2e(T)=x(T)+e(T,\overline T),
$$
where $e(T)$ counts internal edges and $e(U,V)$ counts edges between disjoint sets. Adding a vertex with $q$ neighbours outside the enlarged set increases $\Delta$ by $2q-8$.

Call a degree-eight or degree-nine centre $v$ exceptional if some listed seed path $X$ misses a light neighbour of $v$. For each such path choose an edge-minimal failed prescription in $Q-v$ retaining the two path edges, and let $T$ consist of the omitted vertices. It contains $v$ and every missed light neighbour. Every vertex outside $T$ retains at least eight neighbours there except possibly on $X$, where the required degrees are at least five, four, five in path order. These are the restoration and path-link bounds of PathRank.

As in the order-32 proof, the three-thirteen slack test still holds since $3\cdot2596>1524\cdot20-760\cdot33$. The order-19 pivot argument therefore still gives at least twenty vertices in the failure, so $2\le r=|T|\le13$. For $r\le12$ the PathRank upper bound on $1524\Delta(T)$ only decreases when 32 is replaced by 33. All lower bounds in the order-32 proof still apply, including the twelfth-position bound since $v$ sees $X$. This leaves $r=13$. Here the residual order is twenty, exactly as at $(32,12)$, so the same upper bound gives $\Delta(T)\le21$. It is even, hence **every such $T$ has size thirteen and drop at most twenty**.

## Comparing two omissions

Let $T,S$ come from centres $v,w$, respectively. Put $A=T\cap S$, $B=T\setminus S$, $C=S\setminus T$, $R=V(Q)\setminus(T\cup S)$ and $j=|B|=|C|$. We first show that $T=S$ whenever the intersection contains at least two vertices and at least one of the centres. Take $v\in A$ by symmetry.

For $4\le j\le11$, count the cuts on both sides to obtain
$$
 \Delta(T)+\Delta(S)=\Delta(B)+\Delta(C)+2\big(x(A)+e(A,R)\big).
$$
Each of $B,C$ has drop at least 24 by [Deletion](../../active_contacts/Deletion.md) through ten and the order-32 eleven-set price at eleven. This contradicts the upper sum of forty. This case does not require a centre in $A$.

For $1\le j\le3$, each member of $B$ survives the failure omitting $S$. Thus $e(A,B)\le x(B)+p_j$ where $(p_1,p_2,p_3)=(4,7,10)$ are the largest cumulative deficits from the path degrees. By the $K_4$-free edge bound,
$$
 \Delta(T)=\Delta(A)+\Delta(B)-2e(A,B)
 \ge\Delta(A)+8j-2\lfloor j^2/3\rfloor-2p_j.
$$
The three lower bounds on $\Delta(A)$ are 22, 24 and 26. The first uses $v\in A$ and its three neighbours outside $T$, the second the eleven-set price and the third Deletion. Thus the respective lower bounds on $\Delta(T)$ are 22, 24 and 24. This proves the assertion.

## A stronger eleven-set bound

On any light-light edge $vw$, at least one end has **every** listed path containing the other. Otherwise choose an offending path at each end. Their omitted sets both contain $v,w$, hence coincide. Removing the two centres from that common set leaves eleven vertices of drop at least 24. Each centre sees three vertices outside the set. Adding them back in sequence costs at least $-2$ each with an extra two for their mutual edge, giving $\Delta(T)\ge22$.

On the full 393 eight-seeds, exactly 64 incidences with a light neighbour have that neighbour in every listed path, allowing the empty path list. All have codegree three with all common neighbours heavy. This property is symmetric in the two ends, so **every light-light edge has three common neighbours, all heavy**. Filtering only the eight-seeds by this condition leaves 77, each with at most three light neighbours. All 6,198 nine-seeds are kept.

Now repeat the order-32 eleven-set argument with these seeds. Use exactly its columns and the same eleven coordinates, with $l\le3$ and $a=0$ at light centres, where $l$ counts internal light neighbours and $a$ counts edges among them. The latter follows because there is no all-light triangle. For each possible number of heavy vertices from zero to eleven, the new price is nonpositive on the last six coordinates and is checked on every allowed column at scale 10,000. The minimum lower numerator is 245,018 at six heavies. Thus **every eleven-set has drop at least 26**, using evenness. The first overlap argument used only the earlier weaker bound.

## At most two exceptional centres

Two distinct exceptional centres cannot have the same omitted set. As above the drop is at least $26-2-2=22$ even without adjacency.

Distinct omitted sets intersect in at most one vertex. It remains to check $1\le j\le3$ when neither centre lies in $A$. At $j=2,3$ the preceding bounds never used the centre hypothesis. At $j=1$ we have $B=\{v\}$ and $C=\{w\}$. The graph $Q$ is connected by minimality, so some vertex of $A$ has a neighbour outside $A$. Adding it back to the other eleven gives $\Delta(A)\ge26-6=20$. If $v$ is off the path at $w$, it has at least eight neighbours outside $S$. Otherwise it has at least four there and also sees $w$. Either way $v$ has at least five neighbours outside $A$, giving $\Delta(T)\ge20+2=22$.

Choose one failed path for each exceptional centre. Three of the resulting sets would cover at least $3\cdot13-3=36$ vertices. Thus at most two centres are exceptional.

## Final incidence sum

Use the last mixed-edge prices in PathRank with positive sign at a light end and negative at a heavy end. On the retained seeds the signed charge at degree $d$ is at least $64-102(d-8)$ except for a loss of at most 34 at an exceptional eight or 28 at an exceptional nine. At degrees ten through thirteen even $-14d$ suffices. These signed charges cancel over all edges. Hence
$$
 0\ge64\cdot33-102F-2\cdot34\ge4,
$$
a contradiction. This proves the individual bound.
