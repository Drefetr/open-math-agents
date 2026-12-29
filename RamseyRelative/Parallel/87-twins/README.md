# 87 · Independent twins and a forest on the old contacts

**Paper result.** Let $B$ be $y\ge1$ independent vertices with identical independent neighbourhood $X$ in a finite $K_4$-free graph $G$. Write $T=V(G)\setminus(B\cup X)$, $A=T\cup X$, $x=|X|$, $R_u=N_G(u)\cap T$ for $u\in X$. The case of interest has marks on $A$ and full rank there. The order result does not require either extra hypothesis.

Join two distinct labels $u,v$ in a graph $L$ on $X$ if $U=R_u\cup R_v$ passes all three tests.

1. $G[U]$ is triangle-free.
2. Every edge in $G[U]$ is marked in $G$.
3. Every bare contact in $T$ of $u$ or $v$ is isolated in $G[U]$.

Let $c$ count the components of $L$, including isolates. Under the smaller-cap comparison and $S(G)\le C$,

$$
                    |G|\le M(C-1)+1+c.                         \tag{1}
$$

Thus at a first failure **$c\ge\Delta(C)$**. For one exterior vertex, at most three components already suffice for exclusion. There is no separate restriction on how many other contacts see a given row. The test allows overlapping rows, edges inside them, and arbitrarily many contacts. For $x\ge y$ improve $c$ in (1) to **$c-d$**, where $d$ is the largest number of components with total size at most $y-1$. This is optimal for the union construction and counting rule in §2.

Dropping all $y$ ranks gives a different bound. At failure put $h=M(C-y)-|T|$. For any one permitted set of supports on $T$, at most $\binom{h+y}{y+1}$ distinct $(y+1)$-subsets of $X$ can each be represented by a single new vertex in the sense of [Masks §1](Masks.md#1-choosing-the-permitted-supports). At $h=0$ even one such subset suffices for exclusion. [Masks §5](Masks.md#5-dropping-all-y-ranks-and-counting-compatible-tuples) proves a sharp covering formula for this construction.

At the original order one can instead distribute the obstructions from distinct odd links among the same rows. [Rows.md](Rows.md) rechecks 62 §4, weakens its contact bound directly, and gives a uniform family with one marked component where the specified 62 test fails and both new methods succeed.

**What remains open.** I do not exclude every one-vertex exterior. I obtain a smaller-cap comparison under the stated hypotheses and necessary conditions for the remaining hosts. No implication from failure of a repair to failure of the Ramsey comparison is used.

## 1. Dropping one rank

A bare edge lies in no triangle. A safe set contains no triangle and no bare edge. Write $\rho_G(D)$ for the maximum safe size on $D$ with the marks of $G$ and $S(G)=\rho_G(V(G))$. A top attains the specified maximum. Intrinsic safety in an induced graph implies ambient safety. Use $M(r)=R(3,r+1)-1$, $M(0)=0$ and $\Delta_j(C)=M(C)-M(C-j)$, with $\Delta=\Delta_1$.

At a least failing cap restrict to $n=M(C)+1$. Use smaller-cap induction only for order. When invoking minimality, minimize the number of marked edges among **all** such hosts of cap at most $C$. There is no secondary bare-edge optimization. As in [77, Bridge](../77-synthesis/Bridge.md), $C\ge11$ and the established four-point step gives $\Delta(C)\ge4$. For the twins, $p=C-y\ge0$ and $\rho_G(T)\le p$ by adjoining $B$. In particular $x+y\ge1+\Delta_y(C)$ at failure. All triangles lie in $A$, so the marks of $G[A]$ agree with $G$ there. No order comparison on $A$ at cap $C$ is available.

**Construction.** Remove $B\cup X$. Keep $G[T]$ induced. For each edge $uv$ of a spanning forest of $L$, add one new vertex with neighbourhood $R_u\cup R_v$ in $T$. Leave these vertices independent. Add $y-1$ independent twins complete to just the new vertices. This graph $J$ has order $|G|-1-c$.

All new twin edges are bare. A $K_4$ using a forest vertex would require a triangle in its row. An edge of $T$ may regain a triangle witness through a forest vertex, but then test 2 makes it an old marked edge. Consequently every $J$-safe choice has a $G$-safe part $Q$ in $T$. For each chosen forest vertex both old endpoints can return to $Q$. A forbidden bare spoke would still be bare by test 3, and a forbidden triangle through an endpoint would be a triangle through the chosen vertex. All these returns work together because $X$ is independent.

If no forest vertex is taken, $|Q|\le C-y$ pays for all $y-1$ twins. Otherwise no twin is taken and $h>0$ chosen edges have at least $h+1$ distinct endpoints. Hence $|Q|+h+1\le C$. This gives $S(J)\le C-1$ and proves (1) by smaller-cap comparison. In particular this argument permits new marked edges incident with the new vertices. It uses no descent assumption on their count.

**At equality.** Suppose $n=M(C)+1$, $c=\Delta(C)$. Every spanning forest above gives a graph of order $M(C-1)$ at cap $C-1$. The cap is attained, since otherwise adding an isolate would contradict the smaller-cap bound. Every vertex belongs to some top of this graph. Otherwise add a nonadjacent copy with the same open neighbourhood. This preserves $K_4$-freeness and all old markings. A safe set using both copies loses just one on identifying them, giving an old set through the copied vertex, of size at most $C-2$. Sets using at most one copy already obey the cap. This would exceed the smaller-cap order bound.

Consequently **for any spanning forest with $c$ components and any one of its edges**, there is a connected nonempty subtree containing the edge whose vertex set is exactly the $X$-trace of an original $C$-top avoiding $B$. Indeed take a new top through the edge site. Two nonempty components of its selected forest would return at least $h+2$ labels. Thus the selected edges form a tree, and their $h+1$ endpoints together with $Q$ attain $C$. They are precisely the old labels individually compatible with $Q$, since all such labels return jointly. Any edge of $L$ can be included in a spanning forest. In particular both its endpoints must occur together on an old top.

## 2. More than one twin and an exact count

Allow independent sites indexed by groups $W_i\subseteq X$ with row $\bigcup_{u\in W_i}R_u$. Impose tests 1–3 for the group, including every member in test 3. Groups can repeat. For a drop of $1\le j\le y$ keep $y-j$ twins complete to the sites. It suffices that

$$
 \left|\bigcup_{i\in I} W_i\right|\ge |I|+j
            \qquad (|I|>y-j).                                  \tag{2}
$$

The proof of §1 gives cap $C-j$. Up to $y-j$ sites are paid by the bound on $Q$ alone. If $m$ sites are installed the order cost is $x-m+j$, so **$x-m+j\le\Delta_j(C)$ suffices**. For instance one may use a matching in $L$ when $y\ge 2j-1$, since $|I|>y-j$ then implies $2|I|\ge|I|+j$. Another option takes $j-1$ common labels and forest pairs on the rest, checking each enlarged union. These tests do not presume a five-point step.

**Exact maximum for $j=1$ when $x\ge y$.** The maximum $m$ under (2) and tests 1–3 is $x-c+d$. Keep one singleton site per vertex of the $d$ smallest components. Use a spanning tree per remaining component. Any selection of more than $y-1$ sites includes a tree edge and returns at least one extra distinct label. This proves attainment.

Every nonempty allowed group is contained in a component of $L$, since the tests pass to pairs. Assign empty groups to any component. Write $n_i,m_i$ for its number of labels and assigned sites. Order the components by increasing $n_i-m_i$. If $m>x-c+d$, the first $d+1$ components have sum of differences at most zero. Indeed this holds if the last of these differences is nonpositive, and otherwise all $c-d-1$ later differences are at least one while the total is at most $c-d-1$. Those first components have at least $y$ labels by definition of $d$, and at least that many assigned sites. Selecting all those sites contradicts (2). This proves the asserted optimum, including groups of size greater than two. When $x<y$, the maximum is $y-1$ by taking empty groups and applying (2) to any $y$ sites. Optimality here concerns this counting certificate. The true safe traces may permit more.

## 3. Application after changes to the host

* If the exterior of a marked component consists of one vertex, all its edges are bare and its neighbours independent. More generally for a bare cut with nonempty nested exterior rows and no exterior noncontact, every two rows intersect, so the exterior is independent. The largest row is independent too. Complete the rectangle between the two independent supports. Each inserted edge is bare since a common neighbour would need to be in one support and adjacent to another member of it. No marks change and the cap cannot rise. Thus this is still a minimum-marked failure if the input was one. No diameter assumption is needed.
* Delete $D$ first if useful, take the intrinsic graph $K=G-D$, and test the entire hypothesis there, including any completion. With $S(K)\le C_0\le C$, $y\ge1$ and $1\le j\le y$, the same construction gives
  $$
          |G|\le M(C_0-j)+|D|+x-m+j .
  $$
  Thus for $C_0=C$, $j=1$, even a deletion is paid if $|D|+c-d\le\Delta(C)-1$ for $x\ge y$. No edge optimization is inherited by an induced deletion. One can also discard $Z\subseteq T$ and apply the test afresh, counting $|Z|$ in the cost.
* There is a version allowing supports lost at $Z$. Use $T-Z$ in the construction, evaluating tests 2–3 against the original graph on $T\cup X\cup B$. Returning to that graph is still valid. In this version removing $Z$ only relaxes pair compatibility. At failure, for every tree on $X$ the triples forming a triangle in a pair union and the edges inside such a union that violate test 2 or are incident with a contact required to be isolated by test 3, taken over its edges, have vertex-cover number at least $\Delta(C)-1$ in $T$. Otherwise delete a cover and use the connected tree, losing at most $\Delta(C)$ vertices in total. More generally for a forest on all of $X$ with $k$ components the bound is $\Delta(C)-k$. This quantifies the cost of fixing multiple pairs by one common deletion.

## 4. Hand-off to 94

For one exterior vertex start with $L$. If disconnected, keep the joint obstruction sets of §3 when testing deletions. At exactly $\Delta(C)$ components test the subtree requirement for **each choice** of spanning forest. [Masks](Masks.md) gives the exact single-step count allowing flexible rows and an obstruction to improving it with every label still represented. [Rows](Rows.md) instead tests simultaneous changes to the old contact vertices on the original graph.

The first missing implication is whether, in a minimum-marked first failure with $y=1$, some deletion and set of allowed supports reaches the order threshold in [Masks §2](Masks.md#2-the-exact-single-step-test), or the remaining contacts admit a marked descent. A large neighbourhood alone does not provide a spanning tree of compatible pairs. There is no assumption here of a signing deletion, a second shore of positive rank outside the twins, or optimality for either bare count.

## 5. Proof scope and reproduction

**Lean.** [Twins87.lean](Twins87.lean) checks the return, cap reduction for arbitrary $j$ with the stated coverage, oriented forest argument, projection and order arithmetic in the explicit three-part encoding. [Masks §4](Masks.md#4-lean-interface) describes the interface and remaining paper steps. Run with Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, from the repository root. Use a fresh temporary directory.

~~~sh
set -eu
d=RamseyRelative/Parallel/87-twins
work=$(mktemp -d)
cp "$d/Twins87.lean" "$work/"
(cd "$work" && lean -j 1 -o Twins87.olean Twins87.lean && LEAN_PATH=. leanchecker Twins87)
python3 -B "$d/control.py"
~~~

The build and kernel replay passed. Nine printed axiom reports use only `propext`, `Classical.choice` and `Quot.sound` or subsets thereof. No solver premises, other project binaries, changed imports or endpoint data enter this build.

**Finite controls.** [control.py](control.py) generates the $y=1,m=n=2$ example of [Rows §3](Rows.md#3-one-marked-component-with-two-odd-links) with standard-library Python 3.12. It checks the original graph, the intrinsic remainder after the specified removal, and the repaired graph by subset enumeration with common-neighbour tests and a separate forbidden-set recursion for the ranks. It checks the obstructions both by the odd-cycle and contact arguments in the paper and by explicit link-cover and support checks. It enumerates all 400 safe core traces for the two-row test. For the forest graph it enumerates every safe choice and verifies its larger old return independently. The last controls compare [Masks](Masks.md) formula (5) with direct enumeration on four labels for every pair graph and threshold $0$ through $3$, and (8) with independent packing and covering recurrences on five labels for all families of $(j+1)$-sets, $1\le j\le4$. The controls are separate from the proofs. Output was

~~~text
original edges/triangles/marks 47 26 38 safe counts 1 16 111 420 943 1292 1082 539 147 17
remainder edges/triangles/marks 32 16 28 safe counts 1 13 74 228 401 400 213 51 3
repaired edges/triangles/marks 43 16 28 safe counts 1 16 105 362 710 813 538 195 34 2
checked 400 safe T traces
compressed edges/triangles/marks 24 10 20 safe counts 1 12 62 172 273 246 119 28 3
single drop cases 256
packing/cover families 1024 1024 32 2
~~~

**Provenance.** Repository `Drefetr/open-math-agents`. The refreshed `research/rr-77-synthesis` was `2769369847204c86047042aa5c5c99864268f210`, exactly the supplied base. The later source check found no change. The target `research/rr-87-twins` was absent and created at that base. Direct Git transport failed certificate validation. I used the GitHub connector, a separate branch and an isolated sparse checkout with the base commit, path trees and reading blobs verified by Git object ID. No earlier work was present at `RamseyRelative/Parallel/87-twins/`. Only that path is added. Earlier reports were read separately at these fixed revisions.

| Directory under `RamseyRelative/Parallel/` | Commit | Files |
|---|---|---|
| 77-synthesis | `2769369847204c86047042aa5c5c99864268f210` | README.md, Bridge.md, Checks.md |
| 37-descent | `79be93ee8aaaa694c942c6a3cce9547424869259` | README.md |
| 38-exchange | `0d417841f98731f6e04e6562298afb6010e1f94a` | README.md, Examples.md |
| 61-critical | `65c7c0d59dff685cf7f57bc167385a6d3b358608` | README.md |
| 62-component | `ceac67b2c8108d0a61ed51ccf066d4833bc597e2` | README.md, Local.md, Obstruction.md |
| 63-cuts | `d14140d844702593c9aad92b248ca8e4cbdc2b38` | Cuts.md |

To check the branch in a clone with the source history, run

~~~sh
git fetch --no-tags origin refs/heads/research/rr-87-twins
base=2769369847204c86047042aa5c5c99864268f210
git log --format='%H %P' "$base..FETCH_HEAD"
git diff --check "$base" FETCH_HEAD
git diff --name-status "$base" FETCH_HEAD
git diff "$base" FETCH_HEAD
~~~
