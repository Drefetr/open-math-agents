# 93 · Two ranks from shared neighbours

**The nine-point gain holds for $3\le q\le6$ and under any of the structural tests below. The unrestricted inequality remains open.** Write $M(q)$ for maximum triangle-free order at independence at most $q$, and $\Delta_j(k)=M(k)-M(k-j)$, $\Delta=\Delta_1$. Throughout §§1–5 the Ramsey inputs and outputs are finite, simple and triangle-free. No host comparison is assumed.

Here are three ways to prove $M(q+2)\ge |J|+9$ for a graph $J$ of independence at most $q$.

* For some independent $P$ of size $t\ge3$, at most $b(t)$ vertices have at least two neighbours in $P$, where $b(3)=1$, $b(4)=3$ and $b(t)=2t-6$ for $t\ge5$.
* For some vertex $c$, join $x,y\in N(c)$ when their **only** common neighbour is $c$. If this graph contains a triangle or a path of three edges, the gain follows. The path may have chords.
* Two edges have every endpoint of one at distance at least three from every endpoint of the other.

It suffices to find **one** such $J$ of order $M(q)$. The first bound is sharp for the class rule of §1. The second test allows arbitrarily many common neighbours on each of three other pairs. Section 6 gives a separate test on a genuine compulsory-pair remainder, including an unsignable one. Only the three- and four-group construction and the indicated four-point-hit application are new Lean results.

## 1. Restoring independent labels

Let $P=\{x_1,\ldots,x_t\}$ be independent, $D$ the set of labels touching at least two members of $P$, and $T=J-(P\cup D)$. The rows $U_i=N_J(x_i)\cap V(T)$ are independent and pairwise disjoint. Put

$$
 g(3)=10,\qquad g(4)=12,\qquad g(t)=2t+3\quad(t\ge5).
$$

**Lemma.** $M(q+2)\ge |J|+g(t)-|D|$. Thus $b(t)=g(t)-9$.

Retain $T$. Install a site graph with a set $W$ of empty rows and disjoint independent groups $A_i$ carrying $U_i$, three sites per group. There are no other contacts to $T$. We will have

$$
 \alpha\left(W\cup\bigcup_{i\in K}A_i\right)\le 2+|K|\qquad(K\subseteq [t]). \tag{1}
$$

Take $K$ to consist of groups used by an independent selection. The old part misses every $U_i$ with $i\in K$, so can take **all** corresponding $x_i$ together in $J$. This pays (1). Independence of rows and disjointness across site edges exclude all mixed triangles.

### Three or four groups

Let $W$ consist of two disjoint edges, writing $a'$ for the mate of $a$. Index the groups by any $t$ points of $W$. Group $A_a$ consists of $s_a$ seeing $a$ in $W$ and two $p_{a,b}$ seeing $\{a',b\}$, one for each $b$ outside the pair of $a$. Between each two groups put just the following perfect matching.

* Between mates, join $s_a s_{a'}$ and $p_{a,b}p_{a',b'}$ for both choices of $b$.
* For $a,b$ on different edges, join $s_a p_{b,a'}$, $s_b p_{a,b'}$ and $p_{a,b}p_{b,a}$.

There are no further edges. At each matching edge the two rows in $W$ are disjoint, and each such row is independent. Among the $p$ sites, swapping the two indices and taking both mates are commuting involutions giving squares before any group is omitted. The group neighbours of $s_a$ are among $s_{a'}$ and $p_{b,a'}$ for the two $b$. The latter share the contact $a'$ and none sees $s_{a'}$. This proves triangle freedom.

Between any two used groups the matching limits the combined count to three. With no point of $W$, either a whole triple is taken alone, or there is at most one double and otherwise singles. With one point of $W$ each group loses at least one site, so at most one double remains. With two points $a,b$ of $W$, necessarily from different edges, $A_a$ loses $s_a,p_{a,b}$ and $A_{a'}$ loses both its $p$ sites. Exchanging $a,b$ accounts for the other two groups. This proves (1), including when some groups are absent. There are $4+3t$ sites.

### Five or more groups

Take three empty-row sites $w_0,w_1,w_2$ with only the edge $w_0w_1$. Number the sites of each group modulo three. Join $w_h$ to site $h$ in every group. Between groups $i<j$ join site $h$ of $i$ to site $h+1$ of $j$ for each $h$. These are all the edges. A triangle on three groups would make two shifts by one equal one shift. The contacts of the $w_h$ cannot complete a triangle. The same matching count proves (1), since one selected $w_h$ blocks one site per group and two block two. This gives $3+3t$ sites. Subtracting the $t+|D|$ removals proves the lemma.

### Sharpness of this rule

Allow arbitrary group sizes, with the groups still independent and (1) imposed for **every** subset, in a triangle-free site graph partitioned into $W,A_1,\ldots,A_t$. Then at most $t+g(t)$ sites are possible. Each group has at most three points. The body $W$ has at most five, since six triangle-free points contain an independent triple by considering three neighbours or three non-neighbours of a point. At five the body is a pentagon by the degree bounds.

For a group of three, every point of $W$ must see the group. When $|W|\ge4$, some point of $W$ must see **two** of the group. Otherwise some group member sees two points of $W$ which, being nonadjacent, can take the other two group members, violating (1). On a pentagon a double contact would give a point with four independent neighbours in the body and that group. Thus at five there are no triples. At four the body has no isolate, and no point can see two members of each of two triple groups, since its body neighbour and those four give five independent points. Hence there are at most four triple groups. The bounds according as $|W|\le3$, $|W|=4$ or $|W|=5$ are $3+3t$, $4+2t+\min(t,4)$ and $5+2t$. Their maximum is attained above.

There is also a specific obstruction to keeping a shared contact $z$ in the exterior. In the construction with four empty rows let $z$ block $x_i,x_j$. If one requires the test with $z$ selected, all other groups unavailable and zero restoration, the ten points of $W+A_i+A_j$ must have independence at most two after deleting the site neighbours of $z$. These neighbours are independent and hence number at most four by (1). At least six survive, impossible. For the cyclic construction the corresponding nine points have ten edges and minimum degree two. Removing at most three points leaves six, while removing four independent points destroys at least eight edges and cannot leave a pentagon. A stronger argument must bypass this trace test, for instance by showing that the old selection is short. Neither obstruction bounds $M$ from above.

## 2. A path among the unique common-neighbour pairs

At $c$ form the graph on $N(c)$ described above. A triangle gives the three-label case with $D=\{c\}$. For a path in order $d,a,e,b$ remove $c$ and the four leaves. Write $Z,A,B,E,D$ for the rows of $c,a,b,e,d$ on the retained exterior. The leaves are independent. Each row is independent, $Z$ is disjoint from all the others and

$$
 A\cap D=A\cap E=B\cap E=\varnothing .
$$

The other overlaps $AB,BD,DE$ are unrestricted. Use hexadecimal site labels, writing row names in math type. The 14 sites have these rows.

| Sites | 0,1,2 | 3 | 4,5 | 6 | 7,8 | 9,A | B | C,D |
|---|---|---|---|---|---|---|---|---|
| Row | empty | $Z$ | $A$ | $A\setminus B$ | $B$ | $E$ | $E\setminus D$ | $D$ |

The full site edge list is

~~~text
15 06 35 67 69 3D 1C 6C 0D 39 89 6B 8B 12
29 3A 02 4B 0A 34 24 1B 37 08 BD 4C 27
~~~

Each site neighbourhood is independent by inspection. In particular 6 sees 0,7,9,B,C and B sees 1,4,6,8,D. The two row differences ensure disjointness against $B$ and $D$ respectively. All remaining row separations on edges follow from the displayed empty intersections or the centre. This proves triangle freedom.

For the old selection let $r$ count the missed full leaf rows. It can take those $r$ leaves simultaneously. If site 3 is used it can instead take $c$. We prove the site bound $2+r$ without 3 and $2+\max(1,r)$ with 3.

For $(A,B)$ the available sites among 4 through 8 lie in the following lists according as the missed rows are neither, just $B$, just $A$, or both. The lists are 6, 78, 456, 45678. In particular a miss of $B$ with a hit of $A$ blocks 6. For $(E,D)$ in analogous order the lists are B, CD, 9AB, 9ABCD. With 3 absent the table partitions the available supersets including 012 into singletons, edges and induced pentagons. Each pentagon costs two and each shorter block one. Summing gives exactly $2+r$.

~~~text
             B             CD               9AB               9ABCD
6            0126B         0126C.D          0A.1269B          0A.1269C.BD
78           0128B.7       08.1C.27.D       0A.1289B.7        0A.1C.27.89.BD
456          0246B.15      0246C.15.D       0A.15.2469B       0A.15.2469C.BD
45678        0248B.15.67   08.15.2467C.D    0A.15.2467B.89    0A.15.2467C.89.BD
~~~

With 3 selected, the remainder lies in the pentagon 0126C and the edge 8B, giving at most three more. This suffices for $r\ge2$. For $r\le1$ the remainder lies in one of the pentagons 0126B, 0128B, 0126C, giving at most two more. Thus every selection is paid. The gain is $14-5=9$.

In particular, under failure each such graph on $N(c)$ is a **star forest**. A cycle contains a triangle or a three-edge path, and a tree of diameter at most two is a star. Thus for $d(c)>0$ at most $d(c)-1$ pairs in $N(c)$ have just one common neighbour. The extra restorations in this proof can be as many as four leaves, beyond the two allowed by the one-edge rule of [60, Ports](../60-synthesis/Ports.md).

## 3. Two distant edges

Remove the ends of the two edges of the third test. The four exterior rows are disjoint by the distance condition and triangle freedom. On $\mathbb Z/13$ use steps $\pm1,\pm5$. Assign the first edge's two rows to $\{1,5\},\{0,2,6\}$ and the second's to $\{4,8\},\{3,7,9\}$. The remaining three sites have empty rows. Each class is independent and no sum of two steps is a step. Thus the result is triangle-free.

The site cap is four. Five points around the cycle would have cyclic gaps at least two summing to thirteen. Either one gap is five or two successive gaps sum to five, both impossible. Avoiding all five sites of one edge lowers the cap to three. By reflection $i\mapsto9-i$ it suffices to remove $\{0,1,2,5,6\}$. In the remaining graph the non-neighbours other than the vertex itself induce two disjoint edges at 3 and 4, a pentagon at 7 and 10, and a four-vertex path at 8,9,11,12. Avoiding both edge classes leaves $10,11,12$ of cap two. Hence three selected sites restore one endpoint and four restore one from **each** edge. There are no cross adjacencies between those endpoints. This proves the gain $13-4$.

Consequently in every rank-$q$ extremizer under failure, vertices at distance at least three from both endpoints of an edge are independent, hence number at most $q$. For example if the maximum degree is $d$ and the order is $n$, then
$$
 n-q\le d(d+1).
$$
Indeed let $s(x)$ count points at distance exactly two. For an edge $xy$, the union of the two closed balls of radius two contains at least $n-q$ points. Their intersection contains $N[x]\cup N[y]$ of size $d(x)+d(y)$, so $n-q\le 2+s(x)+s(y)$. With $m$ edges, the number of pairs with a unique common neighbour is at most $2m-n$ by §2, since there are no isolates by the four-point gap at $q\ge4$. Counting two-edge walks with distinct ends gives
$$
 \sum_x s(x)\le \sum_x\binom{d(x)}2+2m-n\le (d+1)m-n.
$$
Sum the edge inequality and use $2m\le nd$.

## 4. What two consecutive fours require

Assume $q\ge3$ and $M(q+2)<M(q)+9$. The four-point theorem of [59](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Merge.md) forces
$$
 M(q+1)=M(q)+4,\qquad M(q+2)=M(q+1)+4.
$$
Every rank-$q$ extremizer fails all three tests. In particular it has a four-cycle through every vertex of degree at least three. There is no independent hit of the maxima of an extremizer at **either** rank, since a new point on that row preserves triangle freedom and the cap.

**One-step version.** On the same $T$ as §1 use an empty-row edge $w_0w_1$ and, for each label, a pair $u_i,v_i$ on its row. Join $w_0v_i,w_1u_i$ and all $u_i v_j$ for $i\ne j$. There are no other edges. This is bipartite on the sites with disjoint rows across edges. For any $k$ allowed groups there is a perfect matching on those groups and the edge. For $k>0$ number both shores from 0 to $k$ with $w_0,w_1$ first and match by cyclic shift. This bounds the selection by $1+k$, so the same restoration gives order $|J|+t+2-|D|$ at cap $q+1$. Thus in either tight starting rank $q,q+1$ every independent $t$-set has $|D|\ge t-2$. This includes the three-disjoint-closed-neighbourhood test of [65 §5](https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md).

**Changing witnesses on one exterior.** In a rank-$q$ extremizer expose $cd$, put $E=J-\{c,d\}$, $L=N(c)-d$, $B=N(d)-c$, $T=E-(L\cup B)$. Here subtraction of a single label removes that label. Let $R,S$ be **any disjoint independent hits** of the independent $(q-1)$-sets in $T$. The outer rows of 65 §2 are examples. Indeed if such a set avoids the outer row of $z\in L\cup B$, it can add $z$ and the opposite endpoint. One may shrink the rows as long as they are still hits.

On $E$ add adjacent $r,s$ with rows $R,S$. Add two disjoint edges $u_i v_i$ for $i=0,1$ with respective rows
$$
 (L+r,B+s),\qquad(L+s,B+r)
$$
on $E+r+s$. The site graph is a six-cycle with a chord. Each row is independent and adjacent rows are disjoint. A pair of sites forces a missed endpoint row since $r,s$ are adjacent. A triple is $r,v_0,u_1$ or $s,u_0,v_1$, so the old part lies in $T$ missing one hit and has size at most $q-2$. There is no larger site selection. Thus **every** such expansion is extremal at $q+1$. Any $q-1$ old anchors in $T$ still avoid the four ends of the two induced edges, regardless of the choice of hits. They are available at every edge of a least-edge extremizer by deleting that edge temporarily. The two induced edges themselves fail §3's distance premise.

This gives the following simultaneous obstruction on the original $T$. Fix $R$. For any $x,y\in T$ with disjoint closed neighbourhoods in $E$ and both outside $N_E[R]$, **every independent hit $S$ in $T$ disjoint from $R$ must contain $x$ or $y$**. Otherwise in the expansion $x,y$ gain no new neighbours, and both closed neighbourhoods avoid that of $r$, which consists of $r,s,u_0,v_1$ and $R$. The one-step test on $r,x,y$ pays the last five. In particular if an admissible $S$ exists, then $S-\{x,y\}$ must miss a $(q-1)$-set in $T$. This conclusion tests all choices on one exterior and permits the missed set to vary. It also applies with $R,S$ interchanged.

**Four-point hits.** By §5 we can take $q\ge7$ in a failure. At $C=q+2$ apply [69, preceding_hit](https://github.com/Drefetr/open-math-agents/blob/e4864bf5430e5c46b351187b459ea82e0151e535/RamseyRelative/Parallel/69-return/README.md) on **each rank-$(q+1)$ extremizer** with a four-point hit $H$. Its actual complement is extremal at $q$, has internal minimum degree at least four and is subject to §§1–3. Every cubic belongs to every such hit. In the expansion, $\{r,s,u_i,v_i\}$ is such a hit for each $i$, since deleting it recovers $J$ on the other edge. A further test uses the four endpoints themselves. If every independent $q$-set of $E$ meets **both** $R$ and $S$, then $E+r+s$ has cap $q$ as well, producing a further rank-$q$ extremizer to test on the same $E$. Otherwise this third hit is unavailable.

The preceding bounds $\Delta(q)\ge5$ and $\Delta_2(q)\ge10$ also follow directly by subtracting eight from the thirteen- and eighteen-point bounds of [68](https://github.com/Drefetr/open-math-agents/blob/de8c1005d2c2ef5a15981fbef4e486c56ff72199/RamseyRelative/Parallel/68-thirteen/README.md) and [59](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Credit.md). They hold without a hit. In particular a rank-$q$ extremizer cannot have a four-point hit, as deleting it would lose fewer than five points. No application of 69 is needed at that lower rank.

## 5. Small starting ranks

In a cap-$k$ graph a vertex has degree at most $k$ and at most $M(k-1)$ non-neighbours other than itself. Starting with $M(2)\le5$ gives $M(3)\le8$, because order nine would be cubic. Then $M(4)\le13$, $M(5)\le18$ (order nineteen would be 5-regular), and $M(6)\le25$.

| $q$ | Upper bound at $q$ | Constructed lower bound at $q+2$ |
|---|---:|---:|
| 3 | 8 | 17 |
| 4 | 13 | 22 |
| 5 | 18 | 27 |
| 6 | 25 | 35 |

For 17 apply the four-point step to the 13-vertex graph of §3. For 35 use 59's checked circulant with steps $\pm8,\pm12,\pm14,\pm17$ modulo 35. For 22 take two copies of $\mathbb Z/11$ with steps $\pm1,\pm3$ and $\pm1,\pm4$ respectively, joining $i$ in the first to $i,i+5$ in the second. For 27 use the 27 decimal masks in [check.py](check.py), with bit $j$ of mask $i$ indicating $ij$. These are positive finite witnesses. The program checks symmetry, looplessness and disjoint neighbourhoods across edges. It computes independence both by branching on inclusion of one vertex and by extending all increasing independent lists. The latter gives, starting at the empty set,

~~~text
22     1 22 165 550 880 660 187
27     1 27 259 1162 2675 3203 1864 410
~~~

The maxima are six and seven. Graph discovery is unnecessary for verification. These small cases do not enter the structural constructions.

## 6. A compulsory double in the original host

Here only, assume a least failing cap $C$ in the $K_4$-free comparison. Fix order $n=M(C)+1$, minimize marked edges and then minimize bare edges as in [61, Double §§1–2](https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/Double.md). A bare edge lies in no triangle. All other edges are marked, and safe sets contain neither a bare edge nor a triangle. Work with $q=C-2\ge3$, as ensured by [77, Bridge §1](../77-synthesis/Bridge.md).

Let $uv$ be a compulsory double in the sense of 61. For $i=u,v$ set $\omega_i$ equal to the number of bare neighbours of $i$ plus the cover number of the link graph keeping opposite edges in at least two triangles. Write $w=\omega_u+\omega_v$. The endpoints have disjoint bare contacts. By 61, after charging either tip, removing both ends and their bare contacts and taking the indicated two covers on the common remaining domain, the induced remainder $R$ has **intrinsic** safe cap $q$ and
$$
 |R|\ge n-1-w=M(C)-w,\qquad M(C)-M(q)\le w.
$$
The order comparison here uses only smaller caps. In particular any of §§1–3 on an actual rank-$q$ triangle-free extremizer gives **$w\ge9$**. At $w=8$ all counts are exact, $|R|=M(q)$, and the two fours and the restrictions of §4 are compulsory. A triangle-free graph on the same labels whose independent sets are intrinsically safe in $R$ would permit the structural tests on that graph. A good signing of $R$ supplies one by retaining all its bare edges and either sign. Equality in order alone supplies no such transfer.

### A direct exclusion without signing

The following two tests apply to **each actual $R$** at $w=8$. All bare and thick statuses in the tests are recomputed in $R$. Take a safe $t$-set $P=\{x_i\}$ in $R$ and a disjoint deletion set $X$. Write $T=R-(P\cup X)$.

1. **Full neighbourhoods.** If every point of $T$ sees at most one member of $P$, then $|X|\ge t-2$.
2. **Independent rows.** Suppose the following rows $U_i\subseteq N_R(x_i)\cap T$ exist for $t\ge3$.
   * Each is independent in $T$. They are pairwise disjoint.
   * Each contains every bare contact of $x_i$ in $T$ and covers every edge in its link on $T$ lying in at least two triangles of $R$.
   * If $x_ix_j$ is an edge, all their common neighbours in $T$ are in $U_i\cup U_j$.

   Then **$|X|\ge b(t)+1$**. In particular a triple with such rows after at most one deletion, or four such points after at most three deletions, excludes cost eight. For independent $P$ the last condition is vacuous. One can test the full rows in the second criterion whenever they are independent and disjoint.

**Proof of 1.** Use the one-step site graph of §4 on $T$, copying the whole remaining neighbourhood of $x_i$ at each of its sites. Now a row can contain edges. Each such edge already has the witness $x_i$ in $R$. No old bare edge of $R$ is made marked. The row is triangle-free by $K_4$ exclusion. No two adjacent sites have a common old contact, so the enlarged host is $K_4$-free and its site edges are bare.

In a safe selection, the old part is safe in $R$. For any selected group replace a representative site by $x_i$ in $R$. A bare contact in $R$ would have stayed bare at the copy, and any triangle with two selected old points would have appeared at the copy. These restorations work together since $P$ is safe and no old point sees two of its members. The same matching count bounds the new safe rank by $q+1=C-1$. Thus smaller-cap comparison gives
$$
 M(q)+t+2-|X|\le M(q+1)=M(q)+4 .
$$

**Proof of 2.** Use the two-step graph of §1 with the specified rows. All new edges are bare and the intrinsic status of each old edge in $T$ is unchanged. In any safe selection, restore every used group label to the old part in $R$. Its bare contacts are blocked. A triangle with just one restored point would have an opposite edge either covered by the row or supported solely by that restored point in $R$. In the latter case the edge is bare in $T$, impossible. Triangles with two restored points are excluded by the last row condition. The internal constraints of $P$ are satisfied by assumption. Thus (1) gives safe cap $q+2=C$.

For $|X|\le b(t)$ this produces at least $|R|+9=n$ points. Trim to $n$ if necessary. Intrinsic safety after trimming implies safety before trimming. All marks of the output are among edges marked in $R$, strictly fewer than in the minimum-marked failure since $uv$ was lost. This contradicts minimality. The proof never invokes order comparison at cap $C$.

There is also a direct path variant. In $R$ take a centre $c$ with four pairwise nonadjacent neighbours $d,a,e,b$. Delete these five points. For each of them choose an independent row on the remaining $T$ satisfying the bare and thick cover requirements of 2. Require the centre row disjoint from the leaf rows, and the three separations of §2. The 14 sites with the indicated **row differences** again create only bare edges. Apply the same one-point argument whenever a full row is missed. Only the centre alone or independent leaves together are restored. This gives $|R|+9$ at cap $C$ with fewer marks, also impossible.

## 7. Checks and hand-off to 94

**Lean.** Import [Shared93.lean](Shared93.lean) in the flat Std build and open the namespace `Erdos151.RamseyRelative.Gap.Shared93`. The following is the reusable statement with implicit variables as in the source.

~~~lean
theorem nine (h : Good d q Q) (e : Exposure Q v P T) (ext : d.card allV = M q)
    (cost : d.card allV + 5 ≤ d.card T + 3 * (indices 4).card P) :
    M q + 9 ≤ M (q+2)
~~~

The four slots of $v$ are injective, $P$ selects the active slots, and $T$ is the retained domain. Only active labels must be independent, outside $T$ and have disjoint rows on $T$. A fourth arbitrary distinct label can fill the unused slot of a triple at the ranks in question. `profile` checks (1) for all subfamilies by kernel reduction and 68's soundness theorem. `replace` constructs the order $|T|+4+3|P|$ on arbitrary inputs. `hit_gain` proves the consequence at $C\ge8$ on the actual complement of a four-point hit at $C-1$, using 69 in the last-gap equality branch. The 42 dependencies matched the 69 SHA-256 manifest. I rebuilt them and the new module with Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). All four axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The module replay and fresh kernel replay with imports passed.

**Paper and finite controls.** The general-$t$ proof, sharpness, path and two-edge constructions, equality deductions beyond the Lean statements and host applications are paper arguments. [check.py](check.py) reconstructs the four-group graph, compares every Lean row, checks the eight symmetries of the two-edge body and all 16 group profiles. For the path it enumerates all site subsets and checks the literal partitions. Independently it reads a second adjacency table and branches on inclusion and exclusion for all 256 exterior incidence masks, testing reversal of the path. An exterior label can see only the centre, one leaf, one of the three allowed pairs, or none. Thus the masks cover every possible collection of types including the simultaneous presence of all three overlap types. The two-edge check tests all site subsets and all 16 endpoint masks. The subset histograms are

~~~text
four groups 1 16 80 164 160 80 16
path 1 14 64 127 123 60 12
two edges 1 13 52 78 39
~~~

The small graphs use the two independent checks of §5. No failed search or solver verdict enters any proof. The older 65 control was also rerun at its stated pin.

**Reproduction.** Run from the repository root with Python 3.10 or later, Bash, Git, GNU patch, coreutils and the indicated Lean toolchain. [replay.sh](replay.sh) gives the exact older pins. Fetch missing historical objects before the default replay. The alternative executed here passes a flat directory holding the 42 staged sources, with the temporary Capacity compatibility patch applied, and 69's manifest named `69Inputs.sha256`. Both modes verify its fixed digest and all dependency hashes and build in a fresh temporary directory.

~~~sh
d=RamseyRelative/Parallel/93-twostep
python3 -B "$d/check.py"
bash "$d/replay.sh"
# Alternatively, using the described flat inputs
bash "$d/replay.sh" "$flat"
~~~

**Provenance.** The refreshed source [research/rr-77-synthesis at 2769369847204c86047042aa5c5c99864268f210](https://github.com/Drefetr/open-math-agents/commit/2769369847204c86047042aa5c5c99864268f210) matched the reference. Git transport failed certificate validation. I created the absent branch `research/rr-93-twostep` at that exact commit via the GitHub connector and used an isolated local extraction of the requested blobs with Git hash checks. The older 39, 54, 59, 61, 65, 68 and 69 readings used the assignment pins, separately from the source. The source showed no later change on the pre-publication refresh. All additions are in this directory.

**First unresolved implication for 94.** At two consecutive fours, can criticality force a rank-$q$ extremizer with one of §§1–3, or a choice of two disjoint hits evading the forced pair in §4? The star-forest test leaves open even neighbourhoods where every pair has a second common neighbour. For a compulsory pair, the independent-row test is directly on each of 61's remainders. It remains to force those covers or an alternative return. Neither the uniform gain nor the unrestricted host comparison follows here.
