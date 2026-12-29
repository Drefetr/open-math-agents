# The first failure after Round 7

These are paper proofs. Section 1 corrects an inherited count. Sections 2–6 combine the pinned results. [Checks](Checks.md) identifies the formal implications and external computations. Numbers refer to the assignments in [the inventory](README.md).

## 1. One set of markings and a corrected deficit

Let $G$ be finite, simple and $K_4$-free. An edge in a triangle is marked. Other edges are bare. A safe selection contains neither a bare pair nor a triangle. Write $\rho(D)$ for its maximum size in $D$ with the markings of $G$, and call any attaining selection a top. Recomputing markings on $G[D]$ gives the intrinsic cap $S(G[D])\le\rho(D)$. A good signing splits every triangle. Keeping the bare edges and either sign of marked edges then gives a triangle-free graph whose independent sets are safe.

Put $M(r)=R(3,r+1)-1$, $M(0)=0$, $\Delta_j(r)=M(r)-M(r-j)$ and $\Delta=\Delta_1$. If comparison fails, take the least failing cap $C$ and restrict to $n=M(C)+1$. We can do so by the intrinsic inequality. Every domain with ambient rank at most $r<C$ has order at most $M(r)$. This induction gives an order inequality only. We specify any additional optimization below.

**Correction to [61, Rank §1](https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/Rank.md).** For the neighbourhood row $P=N_Q(v)$, let $s=r-|P|$ and let $b$ count the bare neighbours of $v$ in the domain. At $s=b=2$ the two centres $t_1,t_2$ may have exclusive leaves $x_1,x_2$ and a common leaf $y$. The five extensions can induce the bare cycle $t_1x_1x_2t_2yt_1$ anticomplete to $P$. It has independence two. One can also join both centres to $v$ by bare edges. Thus the local star count does not give four. This refutes that inference, without asserting a counterexample at the proposed global order.

Use [83 §§1–4](https://github.com/Drefetr/open-math-agents/blob/c30c53012ec90dea256fc8fc9713293cc11dc0eb/RamseyRelative/Parallel/83-deficit/README.md) throughout, including whenever an older paper invokes the small-rank bound. This avoids the problematic estimate, in particular the $b'=2$ subcase in [88, Four](https://github.com/Drefetr/open-math-agents/blob/4f8319fed8d87877231256b06322bb32817669b1/RamseyRelative/Parallel/88-six/Four.md) and any appeal to the earlier count in [89, Shore](https://github.com/Drefetr/open-math-agents/blob/124e15a2c18e23d1e6425cbbfcb5c98dfd05f4ea/RamseyRelative/Parallel/89-unequal/Shore.md). The cyclic graph of 61 §3 is independent of the issue.

For clarity, the replacement uses one edge-minimal unsignable subgraph $Q$ of $G[D]$. Let $N=|D|$, $q=|\operatorname{supp}Q|$, $h_v=d_Q(v)$ on the support and $E=\sum(h_v-8)$. Each spoke has at least two witnesses in $Q$ by extension across one edge. The link test gives $h_v\ge8$. The inherited [intrinsic witness theorem](../../../Cap18Research/Lean134/sources/WitnessProject.lean) gives $E\ge16$. Every neighbourhood is ambient-safe, so $r\ge9$. For each row let $\ell$ count single extensions of $P$ outside $P+v$, and $z$ those with no contact to $P$. At $b=s$ at most one leaf is exclusive to each centre, since two such leaves can take all other centres and $P$. Thus $\ell\le b+\lfloor(bs+b)/2\rfloor$, allowing five, and $\ell+z\le10$ in the disputed case.

Here is the mechanism giving the new bound. Assign outside points to rows $P-u$ as in 83 §3. A single contact returns at that contact, two marked contacts spanning an edge return at both ends, and three marked contacts forming a path return at the middle. In the last two rules assume no bare contact. With just one edge on three marked contacts and no bare contact, request half at each end. At each end group these requests by the isolated third contact and take independent subfamilies there. This prevents triangles through that contact. All returns at $u$ lie in $N(u)$ and are jointly safe with $P-u$, by $K_4$ exclusion at the other contacts. The half-request shortfall is at most $\pi(p_u)/2$, where $p_u$ counts ambient marked neighbours in $D$, and $\pi$ takes values $0,1,2$ at $p\le8,9\ldots11,12\ldots13$ respectively. Two colours by other endpoint suffice without loss. Otherwise at least four marked neighbours are nonrequesters and the shortfall follows by the triangle-free independence bounds through nine vertices.

Writing $a,t,j$ for bare contacts, marked contacts and requested units of an outside point, $3a+t+j+2[{\rm extension}]+2[{\rm no\ contact}]\ge4$. Sum first on each neighbourhood and then over the same $Q$. Bare and loss terms at $u$ are charged exactly $h_u$ times. The sum of the numbers of link edges in $Q$ is at least $3\sum h_v/2$ by incidence rank. Indeed a nonzero kernel vector would split each touched triangle by signs, leaving a proper edge subset signable by minimality. The result, dropping nonnegative slack, is

$$
 8Nq\le\sum_v[8+2(1+2r-h_v)h_v+4(\ell_v+z_v)+h_v(4b_v+\pi(p_v))].
$$

Using the extension table of 83 §2 and $h_v\le p_v\le r-b_v$ gives $8Nq+\lambda E\le Aq$.

| Budget | $A$ | $\lambda$ | Maximum allowed $N$ | Lower bound for $M$ | Deficit $d$ |
|---:|---:|---:|---:|---:|---:|
| 9 | 232 | 35 | 25 | 39 | 14 |
| 10 | 320 | 35 | 38 | 45 | 7 |
| 11 | 408 | 27 | 49 | 52 | 3 |
| 12 | 512 | 35 | 62 | 58 | 0 at smaller caps |

Indeed $(A-8N)N\ge16\lambda$. At nine the remaining $N=26$ requires $E=16$ by parity and $q\ge24$. The `small` field of `projectWitnessInputs` gives $2q<3E$ since $0<q\le27$ and all degrees are at most 15. The alternative [85 proof](https://github.com/Drefetr/open-math-agents/blob/6e1828b8c932a7ea9dfe78d028384400a4f92ad6/RamseyRelative/Parallel/85-critical/RankEleven.md) also gives 49 at eleven. The lower inputs are the 35-point example and four-step, the 45-cycle construction with extra chords, the identical 52-point graph from 84 and 85 and the 58-point graph from 83. See [the independent checks](Controls.txt). No exact Ramsey number is assumed.

Consequently **$M_4(C)=M(C)$ through $C=11$**. The upper bounds for unsignable domains are absolute. The deficit inequality $|D|\le M(r)-d(r)$ at a budget $r<C$ uses $d=0$ from twelve up unless a stronger bound is available. It remains true above the actual rank and after enlargement if the budget survives and the unsignable subgraph remains. At $C=12$ a failure must have $59\le n\le62$, hence $58\le M(12)\le61$. The [77 one-point return](../77-synthesis/Bridge.md) also gives $\Delta(C)\le C-4$ at any first failure.

## 2. Two unsignable shores and the next equality

Let $A,Z,B$ partition the host with $A,B$ anticomplete and unsignable, $a,b$ their **actual** ranks, $m=\min(a,b)$, $t=|Z|$ and $j=C-a-b\ge0$. No optimization or marking condition at $Z$ is needed. The [77 merge and iteration](../77-synthesis/Cut77.lean) imply

$$
 t\ge m+2+4j+\lfloor j/3\rfloor+d(a)+d(b)+[j=0]. \tag{1}
$$

First omit the indicator, so $Z$ is nonempty. At $j=0$ any $x\in Z$ is blocked on at least one shore, meaning adjoining $x$ preserves its rank. Otherwise unite the two increasing tops, which share $x$ and have anticomplete differences. The blocked enlargement is unsignable, giving the extra unit by §1. The [77 bound $\Delta(C)+6$](../77-synthesis/Bridge.md) for the smaller unsignable shore also remains available.

For $m=9,10,11,\ge12$ the respective lower bounds are **26, 20, 17, $m+3$**. Thus all versions of the fourteen-cut disappear. At $t=15$ we must have $m=12$, $j=0$, $M(C)=M(a)+M(b)+13$, one full shore and one short by one. Every label is blocked on the latter. There is a full-order unsignable domain at rank twelve, enlarging by one label if necessary. Thus $58\le M(12)\le62$ and $\Delta(12)\le9$. With bare incidences, [84 §3](https://github.com/Drefetr/open-math-agents/blob/96bbc2fa43f0dc7b7ca443b39daf380518e9a474/RamseyRelative/Parallel/84-rows/README.md) makes $Z$ independent and forces an odd cycle on every ten labels in the graph joining two labels when their deficient-shore rows jointly contain an edge. The more specialized fourteen-label critical tests of 85 need no resolution at this order.

**Protected additions at fifteen (80 + 83).** Name the deficient shore $A$. For any $S$ with $|S\cap A|\le a+1$ and $|S\cap B|\le b+1$ one can insert a matching of **19** bare pairs across the cut missing the pairs internal to $S$. Without protection one can insert **21**. This works even with marked separator contacts. Any old safe $(C+1)$-set after a single edge erasure qualifies for $S$, by dropping one endpoint. The same witness survives every submatching since the added edges are bare and erasure creates no triangles.

Indeed $M(r)\ge58+4(r-12)+\lfloor(r-12)/3\rfloor\ge4r+10$ for $r\ge12$. Take any vertex cover, of sizes $x,y$ on $A,B$, of the allowable pairs with no common neighbour. Let $u,v$ be the uncovered shore sizes. Each separator label covers a rectangle of sizes at most $a,b$ by neighbourhood safety. If $v\ge3b+2$, every uncovered vertex on $A$ outside $S$ needs four rectangles, and even inside $S$ it needs three. Hence $4u\le15a+a+1$, so $x\ge9$. Similarly $u\ge3a+2$ implies $y\ge10$. Failure of either threshold costs at least $12+9-1=20$ in the cover already. Without protection use $v>3b,u>3a$ and $4u\le15a,4v\le15b$, giving $x+y\ge25$, or at least $12+9=21$ if a threshold fails. Apply bipartite matching duality. Disjoint new pairs create no triangle together. The first insertion destroys anticompleteness, so these choices cannot be iterated assuming the old cut.

**Large partner exclusion (83 + 89).** Put $l=\max(a,b)$. In the 58-point graph on two copies of $\mathbb Z/29$ from 83, with the second layer numbered from 29, take

$$
 0,1,2,3,4,5,16,17,18,19,43,44,45,46,53,54,55,56.
$$

The only induced edges are $(0,4),(1,5),(16,45),(17,46),(19,53),(43,56)$. Thus six edges and six anchors are available at rank twelve. By [89 §§4,6](https://github.com/Drefetr/open-math-agents/blob/124e15a2c18e23d1e6425cbbfcb5c98dfd05f4ea/RamseyRelative/Parallel/89-unequal/README.md), if $N=M(l)-24(l+1)$ satisfies

$$
 N\ge 6(l+1),\qquad N^3>96 l^4(l+1),
$$

then $M(12+l)\ge M(l)+58+12+6=M(l)+76$. Indeed the supply proof uses six four-point choices, discards at most $24(l+1)$ points while choosing, and needs just six final anchors. Witness rows are tested in the whole input. Each six-site replacement nets two, each matched anchor one. The proof of 89 §6 with $H=6$ gives these conditions in particular at $l\ge2^{104}$. This contradicts $M(12+l)=M(l)+M(12)+13\le M(l)+75$ at the cut. The growth threshold is deliberately coarse. The bound $M(12)\le62$ comes from the cut, and is not an unconditional Ramsey upper bound.

## 3. Many pieces and distinct contacts

At fixed $C,n$ minimize marked edges globally. Every nontrivial component of the marked graph is unsignable. Otherwise delete one sign there. Each destroyed triangle has a retained edge now bare, and every old bare edge survives. This contradicts minimality. The argument needs no secondary objective.

The new [two-edge merge of 86](https://github.com/Drefetr/open-math-agents/blob/e08a0340ed6071ec9c944cd95fa985c14a8252fe/RamseyRelative/Parallel/86-forest/Merge.md) maintains two numerical bounds. Let $L_r$ bound $M(r)$ from below, and $P_r$ bound the order at cap $r$ of a prepared graph, meaning the two induced edges, $r-2$ independent anchors missing their ends and the ten disjoint sets with the specified contacts of 86 §1. A value $P_r$ gives $L_r$ as well. The following updates are lower bounds, combined by maximum.

| Input | Output and increment | Range |
|---|---|---|
| $L_q$ | $P_{q+1}\ge L_q+4$ | $q\ge3$ |
| $L_p,L_q$ | $P_{p+q}\ge L_p+L_q+p+1$ | $1\le p\le q,\ q\ge3$ |
| $P_p,P_q$ | $P_{p+q}\ge P_p+P_q+p+2$ | $2\le p\le q$ |
| $L_q$ | $L_{q+3}\ge L_q+13$ | $q\ge3$ |

Ordinary inputs may be replaced by fresh extremizers. The prepared step needs the literal rows. It deletes eight vertices, adds two six-site copies and $p-2$ matching sites. In either copy the only triples are 034 and 125. The four cross edges exclude simultaneous triples. For 034 redirect every selected matching site whose right anchor belongs to the requested row to the free left anchor. Both exposed copies have the same trace there. The right special vertex can be restored, and the other copy, if it needs a right endpoint, forces precisely the endpoint nonadjacent to that special vertex. Use the other trace for 125. Without triples the two input edges on each side are independent of each other and the missed endpoint rows survive all refills. Disjoint rows across adjacent sites, independence within each row and the matching of cross edges exclude triangles. Closure uses the exposed 23 edges and sites 0 and 1 in the first copy as special vertices. See 86 §§2–3 for the actual new rows, including the old special vertices. This is one extra point over the ordinary merge without a spare rank. Two promotions followed by this merge recover the $p+11$ gain at budget $p+q+2$ of 65.

Take $k\ge2$ mutually anticomplete nontrivial marked components $A_i$, with ranks $a_i$ decreasing weakly from index zero. Put $R=\sum a_i$, $h=C-R$, $s_i=M(a_i)-d(a_i)-|A_i|$, $w_i=\operatorname{popcount}(i)$ and $b(k)=\lfloor k/2\rfloor-1$. For **each** tuple of tops let $X$ be their combined neighbourhood outside the pieces. The other outside labels have ambient rank at most $h$ since they can take the entire tuple. By splitting the list at the largest power of two strictly below its length, each right turn charges the entire smaller child rank. There are $w_i$ right turns for leaf $i$ and $b(k)$ nodes with two internal children (one less than the number of sibling leaf pairs). Every internal node is prepared. Merging once more with the unused rank when positive gives

$$
 |X|\ge k+b(k)+\sum_{i<k}\big(w_i a_i+d(a_i)+s_i\big)
       +\mathbf{1}_{h>0}\,(\min(R,h)+1). \tag{2}
$$

At $h=0$ all outside labels are in $X$. Each is blocked on some piece, else combine the increasing selections there. Hence $\sum s_i\ge1$. If the sum is one, only one piece can block any label, and $X$ is independent. Indeed an edge of $X$ becomes bare on restricting to that piece and its two ends, since contacts to a whole component are bare. Neither end separately increases rank. This violates the strengthened order bound on the enlarged piece.

**Combined floor (83, 84, 85 and 86).** Put

$$
 g(w)=\min(9w+14,10w+7,11w+3,12w)
     =12w-(w-3)_+-(w-4)_+-(w-7)_+ ,
 \qquad B_k=k+b(k)+1+\sum_{i<k}g(w_i).
$$

Then $|X|\ge B_k+[k\ge5]$. Indeed equality at $B_k$ requires $h=0$, unit total slack and all terms minimized. In particular $B_k\le C$ by independence and $a_i\le12$ for $i>0$. Regroup just the last $k-1$ pieces with weights restarted at zero, and merge with $a_0$ last. Comparing with equality gives

$$
 \min(a_0,\sum_{i>0}a_i)\le g(w_{k-1})+b(k)-b(k-1)\le g(w_{k-1})+1.
$$

For $k\ge5$ the other ranks sum to at least $9(k-1)>g(w_{k-1})+1$ since $w_{k-1}\le k/2$. Thus $C\le g(w_{k-1})+1+12(k-1)<B_k$, as the first four weights contribute 48 in total and each later term contributes at least twelve. For $k=4$ equality at 54 instead requires $a_1=a_2=a_3=12$ and $18\le a_0\le25$. In particular four equal ranks need at least 55.

| Number of pieces | 2 | 4 | 8 | 16 |
|---|---:|---:|---:|---:|
| 77 | 14 | 49 | 141 | 367 |
| 86 with the older deficits | 14 | 50 | 145 | 375 |
| Equation (2) and the joint equality test | **15** | **54** | **157** | **408** |

A component with only independent twins as exterior need not yield two pieces. In [87](https://github.com/Drefetr/open-math-agents/blob/44abcad368c396cfa9cc00f8f6fd1b5b5b994544/RamseyRelative/Parallel/87-twins/README.md) the neighbourhood $X$ of the twins is independent. Form a graph on $X$ joining two labels if their combined rows in the rest are triangle-free, all internal edges there are marked, and their bare contacts are isolated in that union. If there are $c$ components, $|G|\le M(C-1)+1+c$. Thus $c\ge\Delta(C)$ in a failure. When $|X|\ge y$ for $y$ twins, subtract from $c$ the maximum number of components of total size at most $y-1$. This does not cover arbitrary exteriors.

## 4. Returns inside a spanning component

These tests still apply if **one** component spans and (1)–(2) supply no cut. For a nonempty safe $D$ with $|D|=j$, [78, Returns](https://github.com/Drefetr/open-math-agents/blob/c916d9f8913a85ffe64ab36710e451eb3e782f6a/RamseyRelative/Parallel/78-return/Returns.md) gives the exact loss for restoring $D$ to every intrinsically safe set of an actual remainder. Remove $D$, its bare neighbours and all exterior common neighbours of adjacent members. In the remaining graph hit every triple $u,v,w$ where $uv$ is an edge in a link of a root and $w$ still witnesses $uv$. An intact triple makes $u,v$ a safe pair blocking the return. Conversely every possible new conflict is excluded by one of these tests. Let $L$ be the total loss including $D$. Necessarily

$$
 L\ge1+\Delta_j(C),
$$

with an extra $d(C-j)$ if the remainder stays unsignable at that budget. For any unsignable domain at budget $r\le C$, 78 supplies upper bounds $2r-8,3r-12,4r-16$ on the losses for $j=2,3,4$. Thus $\Delta_j(C)$ must be **strictly smaller** than the corresponding loss bound at $r=C$. With at least three tips on every marked edge, the last two losses improve to $3C-13,4C-18$.

**Packing (78 + 86 + 93).** Choose a maximum independent set $I_x$ among marked neighbours of each $x$, put $k_x=d(x)-|I_x|$, $U_x=N[x]\setminus I_x$ and $T_b=\{x:k_x\le b\}$. An ordered list is admissible when each later entry avoids all previous rows. Inserting in reverse returns the list to every safe subset off the union $W$ of its rows. For a longest list in $T_b$ of length $j>0$,

$$
 1+\Delta_j(C)\le |W|\le(b+1)j,\qquad
 |T_b|\le (b+4)j-1-\Delta_j(C). \tag{3}
$$

Indeed $W$ covers $T_b$. Members private to one row must mutually cover one another, else replace that root by two at the end of the list. They form a clique of size at most three. Count every multiply covered member against a repeated entry.

For $i<C$ with $\max(i,C-i)\ge3$ the ordinary merge pays $L_i+\min(i,C-i)+1$ toward $\Delta_i(C)$. Stop before the first prefix with payment at least $(b+1)i$. Using the seven graph checks, the elementary small seeds and the two-state recurrence of §3 gives the following uniform bounds.

| $b$ | $C$ at least | Forbidden prefix | Maximum from (3) |
|---:|---:|---:|---:|
| 4 | 14 | 7 | 18 |
| 5 | 32 | 16 | 47 |
| 6 | 126 | 64 | 189 |

The seeds include $M(6)\ge22$, $M(7)\ge27$ from 93. We get $L_{16}=79$, $L_{32}=176$, $L_{63}=376$, $L_{64}=386$ as lower bounds. At 126 the last prefix pays $386+62+1\ge448$. The envelope maximum occurs at 63. The same calculation with the coarser iterated increments in 78 gave 356 at cap 128. The computation in [check.py](check.py) merely iterates proved lower bounds.

For $C\ge14$ use payments $4,8,13,18,23,29,35$ at lengths one through seven. At $C=13$, $\Delta_6\ge63-33=30$, so $|T_4|\le16$. At $C=12$, $\Delta_5\ge58-33=25$, so $|T_4|\le13$. Here $M(7)\le33$ by the Ramsey recurrence from $M(4)\le13$ and parity at five, since an order-19 graph at five would be 5-regular.

Under minimum marks and at least three tips per marked edge, [78, Packing §3](https://github.com/Drefetr/open-math-agents/blob/c916d9f8913a85ffe64ab36710e451eb3e782f6a/RamseyRelative/Parallel/78-return/Packing.md) restricts $G[T_4]$ to isolates and edges with at most one exceptional component $P_3,P_4,C_5$. Independent sets are admissible. At $C\ge14$ a six-set needs six disjoint rows by $\Delta_6\ge29$, impossible if it includes two points at distance two in this graph, since adjacent members cover each other. An exceptional component admits a maximum independent selection containing such a pair. Consequently $|T_4|\le12$ at $C\ge14$ and the bounds at 13 and 12 are 11 and 9 respectively. This hypothesis is stronger than absence of weak edges.

**Marked erasures.** In a minimum-marked host, each nontrivial component contains a thick edge $xy$ with $k_x+k_y\ge\Delta_2(C)+1$ by [78 Theorem B](https://github.com/Drefetr/open-math-agents/blob/c916d9f8913a85ffe64ab36710e451eb3e782f6a/RamseyRelative/Parallel/78-return/README.md). For every marked $xy$, [79](https://github.com/Drefetr/open-math-agents/blob/eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10/RamseyRelative/Parallel/79-tips/README.md) uses all $(C+1)$-sets without original bare edges whose triangles all contain $xy$. Project them onto the common neighbours of $x,y$ and let $h$ be the transversal number. It includes a compulsory singleton charge for each tip with a thin spoke, in addition to the transversal number after actually erasing $xy$. With $B_x$ the bare neighbours and $D_x$ the link edges with a second witness,

$$
 \Delta_2(C)\le |B_x\cup B_y|+\tau(D_x)+\tau(D_y)+h-1 .
$$

Here $\tau$ is vertex cover number. Delete both endpoints, the bare rows and a full hit. Cover the two surviving links on this same domain. A hit on a genuine witness removes an entire cover edge on each side. Returning the two endpoints to an intrinsic $(C-1)$-set would now produce a missed record. Multiple pairs require the **joint** defect family. [79, Examples](https://github.com/Drefetr/open-math-agents/blob/eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10/RamseyRelative/Parallel/79-tips/Examples.md) exhibits why taking separate hits can fail.

**Separate objectives.** One may next minimize bare edges for critical witnesses, or maximize them for diameter. In [80](https://github.com/Drefetr/open-math-agents/blob/0fe67d50affbef0b5b46cffd2d7aa4abad9cd77a/RamseyRelative/Parallel/80-completion/README.md) with marks fixed, enlarging the feasible bare set filters every old edge-erasure family by the new pairs. Old witnesses need not survive. Its common completion supplies distance control on surviving witnesses with private charges on the original graph, including in the spanning case. In [81](https://github.com/Drefetr/open-math-agents/blob/047ce34eab399fc72419b77a6649a0c28101d95a/RamseyRelative/Parallel/81-weak/README.md) only the maximum-bare choice is used. For the seven-point weak pentagon with both counts five, the two rows together require repeated-contact count at least eleven. The singleton case remains open.

With no weak edges, [82](https://github.com/Drefetr/open-math-agents/blob/584d471f57afe5082057864ff2a36494340a0f9a/RamseyRelative/Parallel/82-incidence/README.md) studies a tight set of marked edges (as many incident triangles as edges). It forces at least four doubles, twelve if closed, six if it has no five spokes of a pentagonal wheel. These are alternative bounds on the original family. The paper proof uses the Pfaffian brace classification. It counts degrees before suppressions, including multiplicities and losses in the reduction. A general unsignable component need not supply a tight family. None of §§1–3 or (3) needs this input.

## 5. Reinvesting part of a return on the actual remainder

This composition of 78 or 79 with [93 §§1,4,6](https://github.com/Drefetr/open-math-agents/blob/fcb01ea387cb964319f4c494297b63a7122797f7/RamseyRelative/Parallel/93-twostep/README.md) has no signing assumption. Let $R$ be any **induced** remainder of order $n-L$ with intrinsic safe cap at most $C-j$, $1\le j\le C$. Choose an intrinsically safe $t$-set $P=\{x_1,\ldots,x_t\}$ in $R$. Remove all $X\subseteq R-P$ seeing at least two of those points (or any superset). Put $T=R-(P\cup X)$ and $U_i=N_R(x_i)\cap T$. The rows are disjoint but **may contain edges**. Use

$$
 g_1(t)=t+2\quad(t\ge1),\qquad
 g_2(3)=10,\quad g_2(4)=12,\quad g_2(t)=2t+3\quad(t\ge5).
$$

For $h\in\{1,2\}$ in the indicated range with $h<j$,

$$
 \boxed{L+|X|\ge 1+\Delta_{j-h}(C)+g_h(t).} \tag{4}
$$

For $h=j$ put $\Delta_0=0$. Then (4) holds if the host is minimum-marked and $h\sigma<m_0$, where $\sigma$ is the sum of the numbers of nonisolates in $G[U_i]$ and $m_0$ counts original marked edges meeting $V(G)\setminus R$.

**Proof.** Add the sites of 93, with $h+1$ mutually nonadjacent copies in group $i$, each seeing exactly $U_i$ on $T$. The other sites have empty rows. The site graph is triangle-free on $t+g_h(t)$ points and the subgraph on the empty rows and any $k$ groups has independence number at most $k+h$.

* At one use two opposite empty sites joined by an edge, with one site of each group on either shore. Take all cross edges except between group mates. A cyclic shift gives a perfect matching on any group subset with the empty sites, including the single-edge case separately.
* At two use the two disjoint empty edges and the group matchings in 93 §1 for three or four groups. With zero empty sites chosen a whole triple excludes every other group, and otherwise at most one group contributes a double. One empty site rules out triples, two leave at most one choice per group. At five or more groups take three empty sites with one edge, each seeing its corresponding index modulo three in every group. Match an earlier group to a later one by increasing the index by one. Two successive shifts cannot equal one shift. The same matching count applies.

Each row is triangle-free by $K_4$ exclusion. Adjacent sites have disjoint rows, so all site edges are bare and the output is $K_4$-free. Every old edge inside a row was already marked in $R$ by $x_i$. No edge bare in $R$ becomes marked on $T$. Thus the old part of a new safe selection is safe in $R$. Restore one original $x_i$ per used group to that old part. A bare spoke in $R$ stays bare at its copy, and a triangle with two selected old points would have existed at the copy. No old point sees two restored labels, and $P$ is safe. This restores all used groups together.

The output therefore has cap at most $C-j+h$ and order $n-L-|X|+g_h(t)$. Smaller-cap comparison gives (4) when $h<j$. At $h=j$, each nonisolate counted by $\sigma$ gives one distinct originally marked spoke removed with $P$. None meets $V(G)\setminus R$. The new marked spokes number exactly $(h+1)\sigma$, and old-old marks form a subset of the original marks. The net change is at most $h\sigma-m_0$. If negative, an output of order at least $n$ could be trimmed to $n$ without increasing the cap or marks, a contradiction. This proves the stated alternative.

For example a three-root loss $L=14$ forces at least **three** common-contact labels for every safe four-set of its remainder, by $h=2$ and $\Delta(C)\ge4$. A two-root loss nine forces $|X|\ge t-2$ by $h=1$. For $t=4$ it forces $|X|\ge4$ when $2\sigma<m_0$ by $h=2$. The independent partial rows of 93 §6 can avoid deleting some shared labels under their extra covering tests. Neither rule dominates the other. A larger exterior deletion can also reduce $\sigma$ by isolating vertices.

## 6. Six crossing constraints and the balanced Ramsey obstruction

This is a conditional comparison with a precise domain. In [65 §1](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md), $U,V$ have actual ambient ranks $a,b\ge2$, $a+b=C+1$ and the outside has size $s\le\min(a,b)-2$. Six specified crossing bare pairs or triangles hit every union of two tops. Other constraints are allowed. In a failure, after interchanging the blocks, $a=b=p+1$, $C=2p+1$, $s=p-1$ and, writing $m=M(p)$,

$$
 |U|=m+3,\quad |V|=m+4=M(p+1),\quad
 M(2p)=2m+p+1,\quad M(2p+1)=2m+p+5. \tag{5}
$$

Neither block is signable even after one deletion. On $V$ every top takes at least three of six singleton parts. On $U$ every top takes at least four **whole** parts. At most one of those parts is a double. Choosing representatives preserves this lower bound but does not turn an arbitrary representative occurrence into a whole-part occurrence.

**New range from the actual blocks.** The full block excludes $a\le11$. At $a=12$, remove the six labels from $V$ and adjoin any triple of them spanning an edge. The order is $M(11)+1$. Deleting any triple member lowers the budget to eleven. A signing would allow us to keep an edge of the triple on one side and force an independent twelve-set there, which must use the whole triple, impossible. By [83 §5](https://github.com/Drefetr/open-math-agents/blob/c30c53012ec90dea256fc8fc9713293cc11dc0eb/RamseyRelative/Parallel/83-deficit/README.md) the shifted rows of that unsignable graph force two points of degree twelve. Concretely $8M(11)q+27E\le408q+42k+90H$ with $k\le7$ shifted centres and $H$ the number of degree-twelve witness points. Already $27\cdot16>42\cdot7+90$. These points are outside the triple, since a twelve-neighbourhood would have to contain all three. Their label neighbourhood in $V$ is exactly that triple by the full degree bound. There are at least twelve such triples, by triangle freedom and independence at most three on the labels. Hence at least 72 exterior contacts are required, impossible since an internal edge also spends two of the 72 available incidences.

Combining this with [88, Gap](https://github.com/Drefetr/open-math-agents/blob/4f8319fed8d87877231256b06322bb32817669b1/RamseyRelative/Parallel/88-six/Gap.md) on the other block and 65 gives

$$
 \boxed{p\ge12,\qquad C\ge25,\qquad 5\le\Delta(p)\le p-4.}
$$

Thus comparison holds **through cap 24 under the six-constraint hypotheses**. At $p=12$, 83's next shifted-row bound additionally requires $58\le M(12)\le63$. In the one-double case use all seven labels when applying [88, Exterior](https://github.com/Drefetr/open-math-agents/blob/4f8319fed8d87877231256b06322bb32817669b1/RamseyRelative/Parallel/88-six/Exterior.md). No signing or minimality of the original two blocks enters this exclusion.

**Strictness of prepared bounds (65 + 86).** Under (5) no prepared graph at rank $p$ can have order $m$. Indeed just the two induced edges and $p-2$ clear anchors let 65 §3, with second rank $p$, give $M(2p+1)\ge 2m+p+6$. Every prepared lower bound at $p$ therefore loses at least one. In particular for each $p=u+v$ with $1\le u\le v$ and $v\ge3$,

$$
 m\ge M(u)+M(v)+u+2.
$$

Apply this rule also to any prepared output of the recursion in §3. A fresh extremizer at the same numerical budget need not retain its rows. At $p+1$ a prepared expansion achieving equality is entirely consistent.

**Degree and anchor counts (83 + 91 + 92).** By [92 §3](https://github.com/Drefetr/open-math-agents/blob/82742033da2a8bb0d360d04cbb9acf8998986f48/RamseyRelative/Parallel/92-equality/README.md), every extremizer at $p$ is edge-critical and maximal triangle-free, every nonedge occurs in a top and no independent addition of three vertices at cost one exists. Put $D$ for maximum degree. For any critical edge choose $p-1$ anchors off both closed neighbourhoods. Every two anchors have a common neighbour. Of the other $m-p-1$ points each sees an anchor and at most two have just one contact by [91 §6](https://github.com/Drefetr/open-math-agents/blob/3778ff131de1949b36fceb777a18c68e78fb1c91/RamseyRelative/Parallel/91-redirect/README.md). If $D\le8$, summing $r(r-1)\le9r-16$ for $2\le r\le8$, allowing seven each for the two exceptions, gives

$$
 (p-1)(p-2)+16(m-p-1)\le72(p-1)+14.
$$

But $m\ge58+4(p-12)=4p+10$ implies $p^2-27p+204\le0$, impossible. Thus **$D\ge9$**.

There is also a pointwise strengthening of the diameter estimate. For any $v$ of degree $d\ge5$, join two of its neighbours if they have a common neighbour other than $v$. Any three contain such a pair. Otherwise expose the edge from $v$ to a fourth neighbour. The three give pairwise disjoint outer rows, contradicting [92, Witnesses](https://github.com/Drefetr/open-math-agents/blob/82742033da2a8bb0d360d04cbb9acf8998986f48/RamseyRelative/Parallel/92-equality/Witnesses.md). Hence the graph on $N(v)$ has at most two components. For each nonneighbour $x\ne v$ let $k_x=|N(x)\cap N(v)|\ge1$ by diameter two. Its clique on $k_x$ points can reduce the component count by at most $k_x-1$. These cliques supply the whole graph. Consequently

$$
 d-2\le\sum_x(k_x-1)\le d(D-1)-(m-1-d),
 \qquad \boxed{m\le d(D-1)+3}.
$$

Since $M(16)\ge79$, **$D\ge10$ for $p\ge16$**. By [91, Four](https://github.com/Drefetr/open-math-agents/blob/3778ff131de1949b36fceb777a18c68e78fb1c91/RamseyRelative/Parallel/91-redirect/Four.md) every edge at any vertex $c$ of degree at least eight has at least five different whole critical anchor sets. The resulting tops through $c$ are distinct even for different mates, since two such mates could otherwise replace $c$ together. Thus some vertex belongs to at least **45** tops, or at least **50** if $p\ge16$. The five-choice step includes a finite enumeration outside Lean.

**What the constructions leave.** The exposed paths from [90 §5](https://github.com/Drefetr/open-math-agents/blob/466cef0b94e3c23aabb1f82e6fe34ed23cc8412e/RamseyRelative/Parallel/90-path/README.md) are necessary under failure. In the unchanged two-copy table a critical middle edge supplies a real obstruction, so an exposed path alone has not supplied the extra point. The eleven-site alternatives in 90 and 91 must use one matching and compatible refills for the whole selection. The 25-vertex example in 91, Four §5 has four tops in the exterior of a critical edge, with two common points meeting every independent transversal. It fails the narrow packing alternatives while lying far below extremal order. The independent-addition and paired-expansion obstructions of 92 hold at their specified ranks, including the extra tests for $\Delta(p)=5$. The nine-point two-rank gain of 93 is established at starting ranks three through six and under its structural conditions. There is no uniform nine-point input here.

## 7. The missing implication

At a least-cap failure choose a global minimum of marked edges. To close the comparison it suffices, for example, to force **one** of the following on every such host.

* A return with $L\le\Delta_j(C)$, or a violation of (4) on an actual remainder.
* A $K_4$-free replacement of order at least $n$ and safe cap at most $C$ with strictly fewer marks.
* A triangle-free graph at cap $C$ of order at least $n$, allowing arbitrary rewiring.

These are alternative sufficient certificates. No deduction forces their disjunction even when the marked graph is connected and spanning. In that case take the actual minimum-marked graph, an expensive edge from §4 and the complete record family of 79. The hit and two covers yield $j=2$ on an induced remainder, but their loss may exceed nine. The packing argument bounds the number of cheap rows from **above**. It supplies no such row. Neither (1), (2), the twin hypothesis nor a six-constraint cover follows from connectivity. A remaining concrete question is whether one can choose that edge, a full hit, both covers and a safe $P$ on the same surviving domain so that (4) fails, or draw a strict mark reduction from simultaneous equality. This tests the unrestricted bridge without requiring an affordable separator.
