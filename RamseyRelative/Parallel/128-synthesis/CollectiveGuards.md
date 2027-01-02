# Guarding other roots and the logarithmic price of simultaneous gains

[BorrowedPositions](BorrowedPositions.md) uses an exterior representative for each label beyond a Ramsey template. Here we can dispense with **all** representatives in a dispersed regime. Each root takes bare contacts into many other links. One selection using many new answers must then miss a quadratic array of possible contacts.

With bounded colour and interference parameters, a deficit $O(\log m)$ suffices for $m$ participating roots. With separated three-colourable links **two** suffice. For a fixed five-colourable link the logarithmic scale can be necessary even allowing arbitrary additional bare contacts and a simultaneous triangle-free template. The lower bound is for this operation on fixed initial rows, below extremality.

## 1. Using only simultaneous traces

Use the setup of [GuardedRestoration §1](GuardedRestoration.md). In a four-clique-free graph $G$ of safe rank $C$, safety excludes triangles and bare edges. For an independent pool $I$ and exterior $W$ keep $G[W]$ and use rows $R_j$ retaining original bare neighbours. Require every triangle in the installation to be original and some marks to be lost. The roots are still independent. For an exterior selection $S$ safe with the installed supports call a root passing if it can join $S$ in the installation. Write
$$
 O(S)=\{\text{original answers to } S\},\quad
 d(S)=C-|S|-|O(S)|,\quad X(S)=\{\text{passing roots}\}-O(S).
$$
Such $S$ is originally safe and original answers return simultaneously. Each $i\in X(S)$ has an actual original blocking pair in $S$, an edge of its original link, since no original bare neighbour was lost.

Consider only dangerous traces $|X(S)|>d(S)$. If none exist we have strict mark descent. Otherwise set $U=\bigcup X(S)$ over these traces, $m=|U|$, $h=\min d(S)$ over them and $k=h+1$. Assume the genuine-maximum test, namely that $X(S)$ is empty whenever $d(S)=0$, giving $h\ge1$. We will exclude $k$ simultaneous gains on dangerous traces. This suffices since any excess needs more than $d(S)$ selected gainers. We may first install any triangle-free template $Q$ on $U$ joining disjoint rows. Only $Q$-independent groups of gainers need testing. The empty template is allowed.

At each $i\in U$ properly colour the graph **induced in $G[W]$** on the endpoints of a chosen collection of blocking pairs. Include at least one blocking pair per dangerous trace with $i\in X(S)$. Denote its independent classes by $L_{ia}$. For each such trace nominate one actual pair per gainer and record its two class indices $P_i(S)$. A record is
$$
                  (B,(P_i(S))_{i\in B}),\qquad
      B\subseteq X(S),\quad |B|=k,\quad B\text{ independent in }Q.
$$
Keep distinct records once. They must come from one common $S$ per record. Overcounting by all formal choices gives a sufficient test too.

## 2. One joint guard distribution

A possible action $(j,i,a)$ adds all of $L_{ia}$ to $R_j$, for $j,i\in U$. Retain it only if the class is disjoint and anticomplete to $R_j$ and misses every row at a template neighbour of $j$. Any subcollection of possible actions can be used. Make a conflict graph on actions, joining

* actions at the same $j$ if an edge of $G[W]$ runs between their classes,
* actions at adjacent sites of $Q$ if their classes intersect.

Identical physical contacts may be installed just once. Every independent set of actions works simultaneously. New contacts are bare, template edges stay bare and no exterior support changes. The old rows keep all their old restrictions. For a record $D$ let $A_D$ consist of the available actions with $j,i\in B$ and $a\in P_i(S)$. Selecting one kills that record since the participating root $j$ would meet a selected endpoint by a bare edge.

Give actions arbitrary positive activities $z_u$ and put
$$
       w_u=\log\left(1+z_u\prod_{v\sim u}(1+z_v)^{-1}\right).
$$
A sufficient condition for same-order strict mark descent is
$$
              \boxed{\quad\sum_D\exp\left(-\sum_{u\in A_D}w_u\right)<1.\quad}       \tag{1}
$$
In a minimum-marked graph the reverse inequality holds for **every** choice above.

**Proof.** Sample an independent set with probability proportional to the product of its activities. Conditional on avoiding earlier actions the law is the same on the remaining induced graph. At $u$ the odds of inclusion are at least $z_u/\prod_{v\sim u}(1+z_v)$. Indeed from every independent set omitting $u$ remove its neighbours. The total weight per remaining set is at most its weight times that product, whereas adjoining $u$ multiplies by $z_u$. Thus conditional exclusion has probability at most $\exp(-w_u)$. Multiply successive exclusions in each record and take the union bound. An outcome missing no record precludes an excess by §1. No independence between action choices is assumed.

One can also obtain **one physical witness** with small total price. With at most $q$ classes per link and at minimum markedness, some record from a common trace satisfies
$$
       \sum_{u\in A_D}w_u\le \log\left(i_k(Q){\binom q2}^k\right),                 \tag{2}
$$
where $i_k$ counts independent $k$-sets and the power applies to the binomial coefficient. In fact if there are $N$ distinct records, the sum in (1) from records of price above $\log(2N)$ is less than $1/2$. The remaining records alone carry at least half the obstruction.

## 3. A sufficient supply without representatives

Take $Q$ empty. Omit self actions. Suppose for each $i$ at most $b$ other roots are unavailable, meaning some class at $i$ cannot be added individually there. Suppose each class has edges to at most $D$ other classes across **all** links, including its own. Use all individually legal actions. The conflict degree is at most $D$ since conflicts occur only within one receiving row. Taking $z=1/(D+1)$ gives $w_u\ge1/(2e(D+1))$ by $(1+z)^D\le e$ and $\log(1+t)\ge t/2$ for $0\le t\le1$. Each record has at least $2k(k-1-b)$ actions. Thus it suffices that
$$
              h>b+e(D+1)\log\left(\frac{em}{h+1}\binom q2\right).              \tag{3}
$$
This uses $\binom mk\le(em/k)^k$. In particular for bounded $b,D,q$ this accommodates exponentially many roots in $h$. If $I$ is independent in the original graph then $m\le C$, so the required depth is at most logarithmic in the cap. This implication does not assert that the parameters are bounded at Ramsey order.

Here is a deterministic improvement for genuinely separated links. Assume the classes at different roots are mutually anticomplete and can be added at every other root. For at most three colours, order $U$ arbitrarily. At $j$ take class one from every later root and class two from every earlier root, padding by empty classes. Any three simultaneous gainers would include a middle root whose nominated edge meets class one or two and is therefore guarded by one of the others. Thus $h\ge2$ suffices at every width. With two colours even $h\ge1$ suffices by giving each other root class one. If classes are also legal at their own roots, four colours work at $h\ge2$ by adding class three at home. The middle root now has three of its four classes covered.

This also works with dense interference between groups. On $U$ join two roots when there is an edge between their two sets of class points or some class at one cannot be installed at the other. For three colours, process each independent group in a proper colouring of this interference graph separately, using only actions internal to the group. There are no template edges, so actions in different groups cannot conflict. At most two gainers per group survive on any dangerous trace. Thus at minimum markedness the interference graph needs **more than $h/2$ colours**, with no maximum degree assumption. The same conclusion holds with four colours when home actions are allowed. If a group contains just one root its contribution can be charged as one.

## 4. A sharp family, including guards outside the links

Let $L$ be a fixed triangle-free graph of chromatic number five. For completeness start with a pentagon and twice apply the following operation. Keep the old graph, add independent shadows seeing the old neighbours of their respective originals, and add one vertex seeing all shadows. This preserves triangle-freeness and raises chromatic number by one. An extra colour suffices by copying old colours to shadows. In a colouring with only the old number of colours replace each old vertex of the last vertex's colour by its shadow's colour. These replaced vertices were independent and their new colours avoid all their old neighbours, contradicting the old chromatic number.

Take $m>h\ge1$. Give each of $m$ independent roots $i$ a private copy of $L$ as neighbours. Add two private nonadjacent points $c_i,e_i$, only $c_i$ seeing the root. On the $l=|L|+2$ points of this block designate the edges of $L$ and the *quiet pair* $\{c_i,e_i\}$ as permitted pairs. The latter is not a graph edge. For each link edge put a private tip and a leaf at the tip. For every nonpermitted pair put a private length-three path. Call the tip and leaf, or the two internal points, an auxiliary pair. Set $a=2+\binom l2-1$.

Add independent banks $A,B$ of sizes $m,m-h$ with all edges between them, each root seeing its own distinct $a_i\in A$. Join $e_i$ to all of $A$ and $c_i$ to $A-\{a_i\}$. Give each root two private pins $p_{i0},p_{i1}$ seeing it. For each auxiliary pair give its two points opposite indices and join each to **all** pins of its index. Finally add $2m$ disjoint three-vertex paths. In each join one leaf to all pins of index zero and the other to all pins of index one. There are no further edges.

The only triangles are on link edges with their own tips or roots. In particular all pin contacts and edges touching the banks are bare. The short paths contribute at most $4m$ points, at most $2m$ if any pin is selected, so together with all pins they contribute at most $4m$. With $X$ selected among the $l$ points, auxiliary pairs contribute at most $\binom l2-1$ minus the number of nonpermitted pairs in $X$. Deleting one endpoint per such pair leaves at most two points by triangle-freeness of the permitted graph. At most one remains if the root is selected, since it blocks every link edge and excludes $c_i$. Thus each block including its root contributes at most $a$. Every prescribed permitted pair attains $a$ without the root or pins, taking tip leaves and optimal path choices, provided bank contacts allow the pair. Hence
$$
                            C=ma+m+4m
$$
is attained with all of $A$, link edges in all blocks and the $4m$ short-path leaves.

Install just $R_i=\{a_i,c_i,p_{i0},p_{i1}\}$ at every root. Exterior supports persist. For selections with no $B$, every missing $a_i$ pays for its own root, so even counting **all** passing roots cannot give excess. Original answers still pass. With a point of $B$, the exterior and all original answers together contribute at most $ma+(m-h)+4m=C-h$. Equality holds with all of $B$, any prescribed link edge per block and the $4m$ leaves. All roots then pass and are originally blocked. These ranks verify exactly the parameters $m,h$. The link classes are separated, $q=5$, $b=0$, $D\le4$, so (3) gives descent for logarithmic $h$.

**Lower bound.** Keep the installed rows. Allow arbitrary additional bare contacts into the entire exterior and any triangle-free template with bare edges. At each receiving root all auxiliary points and the $4m$ leaves are inaccessible because of its pins. Every point of $B$ is inaccessible because of $a_i$. Both quiet points of every *other* block are inaccessible because of $a_i$ too. The intersection of the augmented row with any link is independent.

Take an independent set of at least $\lfloor\sqrt m\rfloor$ roots in the template. Indeed a large neighbourhood suffices or use greedy selection at maximum degree less than $\lfloor\sqrt m\rfloor$. Order these roots. Colour each pair $i<j$ by the two subsets of $V(L)$ that row $i$ sees in link $j$ and row $j$ sees in link $i$, using fixed identifications. There are at most $r=2^{2|L|}$ colours. In a monochromatic set of $h+1$ roots, at each participating link their rows together see at most three independent sets, from earlier roots, later roots and its own row. This union misses some edge, since otherwise its complement is independent and $L$ is four-colourable. Choose that edge. In every other block take the quiet pair. These pairs plus optimal auxiliaries, all of $B$ and the short-path leaves give one selection of size $C-h$ avoiding **all** participating rows. Adding the $h+1$ roots gives an excess.

Such a monochromatic set exists if $\lfloor\sqrt m\rfloor\ge(2r)^{rh+1}$. Repeatedly choose a point and retain a largest monochromatic neighbourhood among remaining points, keeping at least a $1/(2r)$ fraction while the current size is at least two. Among $rh+1$ chosen points some outgoing colour occurs at least $h+1$ times. This proves the logarithmic lower bound with a fixed, small positive constant.

Thus for fixed $L$ the order of magnitude of the slack needed in this family is $\Theta(\log m)$ even with simultaneous templates. The rows are pairwise disjoint. For $h$ a sufficiently large constant times $\log m$, we have $m>M(h)+h$ for large $m$ even by the elementary quadratic Ramsey upper bound (maximum degree at most $h$, then greedy). The guard construction handles this entire range. For fixed $h\ge2$ the same construction with any fixed triangle-free link of chromatic number two through four instead gives descent by the middle-root rule, since home classes are legal too. The lower-bound proof works for every fixed triangle-free link of chromatic number at least five, using its own chromatic number in (3). This gives a sharp change at five colours within the family.

The family has degree-two path centres and fails the singleton return price at first-failure order. Deleting one centre and its two neighbours reduces cap by at least one, whereas $M(C)-M(C-1)\ge3$ by [gluing](AdjacentClasses.md). The lower bound keeps the installed contacts bare throughout and makes no claim for arbitrary resets. The gap in a first failure is to force a favourable record price or exploit concentration on the actual witness in (2).

[Checks](collective_guards.py) cover the physical construction, joint exclusion probabilities and the simultaneous guard rules.
