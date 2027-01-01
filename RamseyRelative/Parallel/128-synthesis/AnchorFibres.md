# One Ramsey anchor pays for an entire separated set

The positive-slack case of [RowRank §4](RowRank.md) admits a
deterministic construction. It needs only **one** spare unit of
rank for any number of disjoint groups, even when every two groups
are incompatible in a common row. At zero slack there is a
different obstruction involving actual maxima, one per label.

The construction also works on existing vertices of a single
four-clique-free graph. It extends the one-to-one attachment in
[MatchedContacts](MatchedContacts.md) to many vertices per anchor
and allows adjacent anchors. There are no constraints on the
chromatic numbers of the original links.

## 1. An order gain in an arbitrary host

In a four-clique-free graph $H$ let $s(H)$ be the largest size of
a set containing neither a triangle nor an edge with no triangle
tip. Use intrinsic safety in each graph. Let $Q$ be triangle-free,
disjoint from $H$. Take an independent set $P$ of vertices in $H$
and any map $f:P\to V(Q)$ satisfying
$$
 N_H(i)\cap N_H(j)\ne\varnothing,\quad i\ne j
 \quad\Longrightarrow\quad
 f(i)\ne f(j),\quad f(i)f(j)\notin E(Q).                           \tag{1}
$$
In other words within one fibre or across adjacent fibres the
labels have disjoint neighbourhoods. They may have arbitrary
edges between those neighbourhoods. The empty label set is allowed.

**Theorem.** There is a four-clique-free graph $L$ with
$$
       |L|=|H|+|Q|+|P|,\qquad s(L)\le s(H)+\alpha(Q).              \tag{2}
$$

Retain $H,Q$ and add the contacts $i f(i)$. For each $i$ put
one new vertex $z_i$ with old neighbours
$$
 N_H(i)\ \cup\ \big(f^{-1}(f(i))-\{i\}\big)
              \ \cup\ N_Q(f(i)).
$$
Join $z_i,z_j$ exactly when their images are adjacent in $Q$.

**Triangle check.** The only new triangles are $z_i xy$ for
$xy$ an edge inside $N_H(i)$. In fact the contacts $i f(i)$
alone create none by independence of $P$. Among the displayed
neighbours the other labels of the fibre have no edges to
$N_H(i)$ by (1), and their own image is not in its open
neighbourhood. There are no label contacts from $N_H(i)$,
and the last set is independent. For adjacent new vertices
the displayed neighbourhoods are disjoint by (1), independence
of $P$, disjointness of the two fibres and triangle-freeness of
$Q$. Nor can three new vertices make a triangle. This also
excludes four-cliques through new vertices since $H[N_H(i)]$
is triangle-free. All old bare edges stay bare. Each old bare
contact at $i$ is bare in its copy at $z_i$.

**Simultaneous decoding.** Keep the old points of a safe
selection. For every selected $z_i$ with $i$ absent insert
$i$ in the $H$ part. Bare obstructions are absent by the copied
bare contacts, and a selected pair completing a triangle with
$i$ would make the same triangle with $z_i$. All insertions
coexist by independence of $P$.

For every remaining selected $z_i$, the selection already
contains $i$. Insert $f(i)$ in the $Q$ part. Its bare contact
to $i$ ensures it was absent. Its neighbours were excluded by
the bare edges from $z_i$. Two such insertions cannot coincide:
$z_i$ has a bare edge to every other label in its fibre. They
cannot be adjacent by the edges between the new vertices.
Thus the two decoded sets have total size exactly that of the
selection. They need only be safe in $H$ and independent in $Q$
separately. This proves (2).

### An unconditional choice of anchors

Let $M(b)$ be the maximum triangle-free order at independence
at most $b$, $M(0)=0$. An extremizer has independence exactly
$b$ since otherwise one more isolate fits. For $b\ge1$ write
$\lambda_b(H)$ for the maximum size of an independent set
partitionable into $b$ classes, each with pairwise disjoint
open neighbourhoods in $H$. Empty classes are allowed.
Assign each class to a distinct member of one independent
$b$-set in an extremizer. Thus (2) adds
$$
                     M(b)+\lambda_b(H)                            \tag{3}
$$
vertices at rank cost at most $b$. For $b=1$ this adds two
points plus the entire size of a distance-at-least-three packing.
For an arbitrary independent set $P$ the partition test is
ordinary colouring of its common-neighbour graph. In particular
if that graph has maximum degree $D$, greedy colouring and taking
the largest classes give at least
$|P|\min(1,b/(D+1))$ labels.

## 2. The actual smaller-cap test

Use the least failing cap $C$ so that all four-clique-free graphs
of rank at most $c<C$ have order at most $M(c)$. Let $H$ be
any proposed remainder of rank at most $r$, with $r+b=c<C$,
$b\ge1$. Then
$$
             \boxed{\lambda_b(H)\le M(c)-M(b)-|H|.}               \tag{4}
$$
A violation constructs a smaller-cap graph by (3). This is also
a common deletion price. Let $G$ have order $n>M(C)$ at that
cap and let $G-X$ have rank at most $r$. For an independent
$P$ off $X$ fix any partition into $b$ classes. In $G-X$ put
$Y$ equal to the union of all common neighbours of pairs in
the same class. No point of $P$ lies in $Y$. Thus
$$
          |X|+|Y|\ \ge\ n-M(c)+M(b)+|P| .                         \tag{5}
$$
Indeed use $H=G-(X\cup Y)$ and recompute the witnesses there.
Only the union of common neighbours is paid. For $c=C$ the
analogous conclusion $|X|+|Y|\ge M(b)+|P|$ holds if $n$ is
maximum order at that cap, by (2) directly. This last statement
does not assume the maximum order is $M(C)+1$.

For example in a maximum-order graph take $X=N_G[v]$ for any
vertex $v$. The remainder has rank at most $C-1$ since every
selection there can take $v$. With $b=1$ it follows that
$$
          \lambda_1(G-N_G[v])\le \deg_G(v)-1 .                    \tag{6}
$$
The distances are measured **after** the whole deletion.
More generally, for every independent $P$ in this remainder
there are at least $|P|+1-\deg_G(v)$ distinct remaining vertices
seeing two or more members of $P$. This uses (5) at maximum
order. It needs neither a markedness hypothesis nor a chosen
maximum selection.

### Balanced partitions with a single physical charge

Fix $P$ of size $l>0$ in $G-X$ and prescribe class sizes
$t_1,\ldots,t_b$ summing to $l$ (balanced sizes are allowed).
For each remaining nonlabel $v$ let $a_v=|N_{G-X}(v)\cap P|$.
Uniformly permute the labels into those slots. The probability
that $v$ escapes deletion is exactly
$$
     q(a_v)=\frac{[z^{a_v}]\prod_j(1+t_j z)}{\binom l{a_v}}.
$$
Indeed its occupied slots form a uniform subset, with at most
one slot allowed per class. Thus (5) holds with $|Y|$ replaced by
$\sum_v(1-q(a_v))$. A strict violation produces a partition
with an affordable union by averaging. One can fix slots
successively by conditional expectation, using the remaining
capacities and excluding classes already used at each vertex
(a previous collision fixes its charge at one).

For maximum class size $t$ and $l>1$ each term is bounded by
$\min(1,\binom{a_v}2(t-1)/(l-1))$ by counting pairs.
There is **no charge for an exterior edge** between two rows.
The shared anchor and the contacts from copies to other labels
in its fibre permit those edges without creating new triangles.
The number of available classes here is tied to the spare
rank $b$, so this comparison does not grant arbitrary class
counts at a fixed price.

## 3. What this settles for the grouped construction

Take the disjoint independent groups $X_1,\ldots,X_p$ of
[RowRank §3](RowRank.md) on an exterior $R$. First install just
the independent primaries $i$ seeing $X_i$ to form $H$.
Write $J(T)=\{i:X_i\cap T\ne\varnothing\}$,
$a=\max_T(|T|-|J(T)|)$ over intrinsically safe sets in $R$.
Then $s(H)=a+p$: all primary contacts are bare and every
untouched primary may be added. All $p$ labels form one class
for (3).

Consequently for **every** $b\ge1$ there is an output of order
$|R|+2p+M(b)$ at cap $a+p+b$. In a least failure
$$
     |R|+2p+M(b)\le M(c)\quad\text{if }a+p+b\le c<C.              \tag{7}
$$
In particular the previous order hypothesis $|R|+2p>M(c)$
cannot coexist even with one positive unit of slack
$c-(a+p)$. The exponential trace implication there remains
valid but has no large positive-slack regime at first failure.
Already the primary graph alone would imply
$M(c-(a+p))<p$ under that order hypothesis by disjoint union.
The new attachment removes the entire remaining positive range.

This differs from the cycle construction even when the whole
union of groups is not independent. Let $p\ge7$. Put the $p$ singleton
groups on a cycle on the exterior, one vertex per group.
Here $a=0$. For any successor cycle of the previous construction
there are at least two indices independent both on the exterior
cycle and on the successor cycle since their union has
maximum degree at most four. Touching just these two gives
two sinks, so the previous output has rank at least $p+2$.
The present output has rank at most $p+1$ and two more points.

## 4. Exact test at zero slack

A variant with no auxiliary graph is useful even with overlapping
neighbourhoods. On any independent $P$ in $H$ draw $D$ by
joining distinct labels having a common neighbour. Choose any
$B\subseteq P$. Add independent $z_i$ for $i\in B$ on rows
$$
            N_H(i)\ \cup\ (P-N_D[i]).
$$
These two sets are anticomplete and the second is independent.
The same triangle check preserves old safety on old vertices.
For an old safe $T$ let $U_D(T)$ consist of the labels in
$P\cap T$ adjacent in $D$ to every other label of $P\cap T$.
A singleton qualifies. The exact new rank is
$$
               \max_{T\text{ safe in }H}
                    (|T|+|B\cap U_D(T)|).                       \tag{8}
$$
Insert all missing labels represented by selected new vertices.
If both $i,z_i$ were selected, no label in $P-N_D[i]$ was
selected, nor can such a label $j$ have $z_j$ selected, since
$z_j$ sees $i$ by a bare edge. Thus the duplicates all belong
to $U_D(T)$ on the decoded old set. Conversely, keeping $T$,
add every indicated duplicate. Its copied neighbourhood permits
this by safety through $i$, its extra bare neighbours are absent
and no two copies interact.

In particular for disjoint neighbourhoods the only possible
gain is one, precisely on an old selection whose label trace
is a singleton from $B$. If $s(H)=c<C$ and $|H|=M(c)-e$,
**all but at most $e$ labels** therefore have an actual
maximum meeting $P$ in just that label. Otherwise install the
copies of all labels missing this witness and use (8).
At maximum order $L(C)$ the same conclusion holds in every
$H=G-X$ with $s(H)=C$, with $e=|X|$. In the grouped case a
singleton witness for $i$ requires an exterior set of size $c-1$
missing exactly $X_i$ among the groups, since any further free
primary would enlarge the maximum.

### The witnesses survive common deletions

In fact take $H$ of rank at most $c$ and order $L(c)-e$, where
$L(c)$ is maximum four-clique-free order at cap $c$. Thus
$L(c)=M(c)$ below the least failing cap. Keep $P$ with disjoint
neighbourhoods. For $I\subseteq P$ let $\mathcal T_I$ consist
of the safe $c$-sets meeting $P$ in a singleton belonging to $I$.
Then
$$
                |I|-e\le \tau(\mathcal T_I)\le |I|.              \tag{9}
$$
Indeed fix any $Y$ of size below $|I|-e$.
Write $Y_0=Y-P$ and apply (8) on $H-Y_0$ with the **whole**
label set $P$ and copies for $I-Y$. There are more than
$e+|Y_0|$ copies, so the enlarged graph exceeds $L(c)$.
It needs a singleton witness of size $c$ in $H-Y_0$ even if
the rank initially appeared to drop. This witness is safe in
$H$ and automatically avoids the deleted labels. The reverse
bound uses $I$ itself. Hence at maximum order the transversal
number is exact for every subfamily indexed by labels.

For a general independent $P$ the same argument works for any
$I$ independent in $D$, replacing the singleton condition by
$U_D(T)\cap I\ne\varnothing$. Now take $Y_0=Y-I$ and use
labels $P-Y_0$ with copies for $I-Y$. There are still more
than $e+|Y_0|$ copies. The new common-neighbour graph is a
subgraph of $D$, so (8) can gain at most one since $I$ is
independent there. The required size-$c$ trace has a universal
label in $I-Y$, hence excludes all of $I\cap Y$. It avoids
$Y_0$ by construction, and its universal label remains universal
on that same trace in $D$. This proves (9) for arbitrary vetoes.

The zero-slack condition is real for these constructions.
In a matching of $p$ disjoint edges take one shore as $P$.
Every label has a singleton witness, choosing the opposite
shore on all other edges. Any nonempty copy set raises
the rank from $p$ to $p+1$. This example is below first-failure
order. The main open step is still to obtain sufficient labels
and small enough deletion cost simultaneously in (5), or to
rule out the surviving tight traces when no slack is available.

[Checks](anchor_fibres.py) test the attachment, including adjacent
anchors, the exact duplicate rule, and the cycle separation.
