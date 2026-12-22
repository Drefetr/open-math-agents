# Two roots and simultaneous replacements

Use a reduced host as in the [main note](README.md). The diameter assumption is needed here only to rule out two disjoint nonadjacent neighbourhoods. Let $x,y$ be pure of degrees $p\le q$ from ten to thirteen, $\epsilon=[xy\in E(G)]$, $i=|I|$, with

$$
I=N(x)\cap N(y),\quad A=N(x)\setminus(I\cup\{y\}),\quad
B=N(y)\setminus(I\cup\{x\}),\quad R=V\setminus(I\cup A\cup B\cup\{x,y\}).
$$

Both neighbourhoods are independent by bareness. Thus $I$ has no edges to $I\cup A\cup B$. Its vertices spend two bare incidences on the roots and have all remaining neighbours in $R$. We have $|A|=p-i-\epsilon$, $|B|=q-i-\epsilon$, $|R|=65-p-q+i+2\epsilon$. Adjacency forces $i=0$. Otherwise $1\le i\le p$, and each of the $i$ shared anchors has bare degree at least two.

## Exact matching test with a seed

Let $U=N(x)\cup N(y)$, including both roots if adjacent. Fix any safe $Z$ disjoint from $U$. Remove each vertex in $U$ that makes a bare pair or triangle with $Z$, leaving $U'$. Between surviving vertices put a conflict edge on each bare pair or pair forming a triangle with a vertex in $Z$. This graph is bipartite because the original two sides are independent. The isolated intersection causes no difficulty. By matching and vertex cover duality, with maximum matching size $\nu$ the largest safe set of this form containing $Z$ has size

$$
 |Z|+|U'|-\nu\le13.
$$

Indeed no triangle lies in $U$, and all other obstructions were explicitly removed or made into conflicts. The complement of a minimum cover gives the enlargement itself. This is the seeded matching test of Order67Fourteen §1 in the publication snapshot. For adjacent roots the matching on $U$ can use at most two edges incident with a root. Deleting both roots from the matching gives the following lower bounds on a bare matching between $A$ and $B$. They are counts of edges with distinct endpoints. In the adjacent case each edge produces a four-cycle through $xy$.

| Degrees | Adjacent | Nonadjacent | Upper bound on low anchors in $I$ |
|---|---:|---:|---:|
| 13,13 | 11 | $13-i$ | 4 |
| 12,13 | 10 | $12-i$ | 4 |
| 11,13 | 9 | $11-i$ | 4 |
| 12,12 | 9 | $(11-i)_+$ | 5 |
| 10,13 | 8 | $10-i$ | 4 |
| 11,12 | 8 | $(10-i)_+$ | 5 |
| 10,12 | 7 | $(9-i)_+$ | 5 |
| 11,11 | 7 | $(9-i)_+$ | 6 |
| 10,11 | 6 | $(8-i)_+$ | 6 |
| 10,10 | 5 | $(7-i)_+$ | 7 |

The first two columns use $(p+q-13-i-2\epsilon)_+$. The last column uses the smaller anchor cap of the two roots, hence also bounds the number of shared active vertices.

## One ledger of physical edges

Write $c$ for the number of bare edges between $A,B$, $a,b$ for the bare edge counts from $A,B$ to $R$, and $j$ for that from $I$ to $R$. Set $C_x$ equal to the total **unclipped** bare contacts into $N(x)$ from outside the closed neighbourhood, and similarly $C_y$. Then

$$
\begin{aligned}
j&=\sum_{v\in I}(b_v-2),&
a+c&=\sum_{v\in A}(b_v-1),&
b+c&=\sum_{v\in B}(b_v-1),\\
C_x&=a+c+j+i+\epsilon(q-1),&
C_y&=b+c+j+i+\epsilon(p-1).
\end{aligned}
$$

Thus $C_x+C_y-2i-\epsilon(p+q-2)-j-c=a+b+j+c$ counts distinct nonroot bare edges touching the union. Shared contacts really can serve both roots, but the two totals require the **same** $j$ and $c$. For $z\in R$ let $i_z,a_z,b_z$ be its bare degrees to the three anchor classes. Its two charges are $i_z+a_z$ and $i_z+b_z$. Their sum minus $i_z$ is at most $b(z)$, at most five on an active vertex. The identical identities count ordinary contacts if all labels are ignored. At a marked edge the common neighbours form an independent set, since any edge there completes a $K_4$. In particular, a triangle witnessing a marked $A,B$ edge has its third vertex in $R$.

A zero-contact outsider at a root of degree $d$ is a vertex with no **bare** contact into its neighbourhood. There are at most $17,8,3,0$ such outsiders in increasing order of $d$. An independent $(14-d)$-set would extend the neighbourhood, so these are the elementary $K_4$ versus independent-set bounds. In particular an outsider in $R$ missed at both roots must miss all three classes in bare contacts and can be chosen as a seed. The joint zero set satisfies the smaller of the two caps. At a twelve the zeros form a clique, and any nonbare pair of zeros must have a common witness in that neighbourhood. Otherwise the pair extends it. At a thirteen every vertex of $R$ missing $I$ in bare contacts must touch the exclusive side of that root. If both are thirteens it needs a distinct bare contact on each side.

Private users at a position are mutually nonadjacent and number at most $14-d$, by deleting that position. More generally, let $P_i,P_j$ be the users private to two distinct positions, and $D$ the users whose only bare contacts are those two. Members of $D$ are mutually nonadjacent and miss both private groups. Between $P_i,P_j$ count conflicts by bare edges or triangles via retained positions. A matching of size at least

$$
 (|P_i|+|P_j|+|D|-(15-d))_+
$$

is necessary. Otherwise the complementary independent set, $D$ and all retained positions give a safe fourteen. This applies separately in both neighbourhoods, including shared positions. At degree thirteen the paths forced by three-position replacements give the stronger [anchor theorem](AnchorDemand.md).

For bare contact multiplicities $c_z$ the exact loss at cap two is $\sum_z(c_z-2)_+$. For nonadjacent roots the other root alone costs $(i-2)_+$ **on each side**. Thus $C_x\ge L_p+(i-2)_+$ and $C_y\ge L_q+(i-2)_+$ for $L=(61,73,82,93)$ from the individual contact floors. When adjacent, each $z\in B$ already has the contact $y$, hence the loss at $x$ is at least $\sum_{z\in B}(b_A(z)-1)_+$ with $b_A$ the bare degree to $A$. The reverse formula uses $A,B$ interchanged. At a thirteen also use the cap-three floor $99+\gamma_\ell$ and its corresponding loss. For instance two nonadjacent thirteens require

$$
 \sum_{v\in A\cup B\cup I} b_v
 \ge 224+\gamma_{\ell_x}+\gamma_{\ell_y}+2(i-3)_+-\sum_{v\in I} b_v.
$$

## Mixed choices at two thirteens

For nonadjacent thirteens fix a perfect bare matching $a_jb_j$ on the exclusive parts. Call $j$ free if $b_j$ has no other **ordinary** neighbour in $A$. Keep $C=I\cup\{a_j:j\text{ is not free}\}$. For each free pair take either member. Every one of the resulting sets is an independent thirteen. Any $z\in R$ must have a bare neighbour in $C$, since bareness of $a_jb_j$ lets us avoid a bare contact with $z$ on every free pair simultaneously. In particular if $f$ pairs are free then

$$
 |R|\le j+\sum_{a\in C\cap A}(b_a-1-b_B(a)),
$$

where $j$ on the right denotes the physical count from $I$ above. This bounds the free positions by the available nonfree capacity. The reverse orientation imposes the same test. There is also a bound with **bare** degree one defining the free pairs for this single-user test. Switch only those $a_j$ touched bare by $z$. All added $b_j$ miss $z$, so they cannot make triangles through it and their marked edges to retained $A$ are harmless.

For ordinary free pairs let $m_z$ count free pairs touched bare by $z$. For any fixed $a\in C$ one has

$$
 \sum_{z\in R:\ N_{\rm bare}(z)\cap C=\{a\}} 2^{-m_z}\le1 .
$$

Choose each free position independently and uniformly. The summand is the probability that $z$ is private at $a$, and the private cap is one in every choice. Charging two users separately without this compatibility condition could overlook opposite choices forced on a free pair.

Finally apply the coverage table of AnchorDemand to $I$ in both neighbourhoods. With $k=13-i$ and $M_k$ its tabulated cap, at most $M_k-k$ vertices of $R$ can avoid $I$ in bare contacts. Indeed the $k$ opposite exclusive anchors already use $k$ places in the avoiding set. For instance $i=12$ forces every member of $R$ to touch $I$ bare, and $i=11$ permits just one exception. When $i=13$ direct domination gives zero exceptions. These tests constrain a pair in any larger family. They do not exclude its degree type on their own.

For every nonadjacent $(p,13)$ the same argument works from the larger side. The bare matching saturates $A$. Retain $I$, all unmatched members of $B$, and every matched $b_j$ whose partner has another ordinary neighbour in $B$. For each other pair choose either member. These independent thirteens give both the compulsory bare coverage and the private probability bound above, with the roles of the sides reversed. The avoiding-set bound becomes $M_{13-i}-(p-i)$ for $i<13$. The [low repetition correction](AnchorDemand.md#repeated-low-contacts) charges the shared low anchors on the thirteen side even when $p<13$.

For active vertices in these formulas use the support of the critical union. A pure root is outside it. If $a_I,a_A,a_B$ count active vertices of the three anchor classes, then $a_I+a_A$ and $a_I+a_B$ obey the individual low caps, and exactly $a-a_I-a_A-a_B$ actives are in $R$ for total order $a$. An active in $I$ spends two bare incidences on the roots and must place all its at least eight critical neighbours in the active part of $R$. Thus $a_I>0$ forces $a_I+a_A+a_B\le a-8$. An active in $A$ can have critical neighbours only among the actives of $B$ and $R$, with the reverse constraint for $B$. In particular the active vertices in a shared anchor class cannot be assigned independently to the two root ledgers.
