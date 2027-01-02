# Simultaneous choices on disjoint physical conflicts

Exponential separation of traces need not by itself exhibit even one common exchange. Here one can prescribe **either of two exact local states on each of many disjoint forbidden cliques**, with all binary words realized in one remainder. The deficit is common and small compared with the dimension. The cliques are found from the responses, without a prescribed list of switches or a hypothesis on active coordinates.

## 1. Recovery or a cube

Let $H$ be four-clique-free at safe cap $C$. Safety excludes triangles and edges with no common neighbour in $H$. Take one safe row $R$. Its tests are its induced isolates as singletons and its induced edges as pairs. Write
$$
 a=C-\max\{|T|: T\text{ safe in }H,\ T\text{ contains no test}\}.
$$
Fix any $A>0$. As $a\to\infty$ with $\log(2C)=o(a)$, either more than $Aa$ vertices can be added at cap $C$, or the following holds for some integer $0\le d=O_A(\log(2C))$.

* There is a family of $\exp(\Omega_A(a(d+1)))$ inclusion-maximal safe selections of size $C-d$, pairwise separated by $\Omega_A(a)$ in symmetric difference on $R$.
* On at least
$$
                  \Omega_A\left(\frac{a(d+1)}{\log^2(2C)}\right)       \tag{1}
$$
  vertex-disjoint forbidden cliques crossing $R$, there are two prescribed traces per clique. They differ on the row, their union covers the clique, and **every word** occurs in the very same separated family. One trace contains the whole exterior side. Either the other misses an exterior point, or both retain the same exterior tip and exchange the two row ends of a triangle. For an independent row, one state has its unique row point and the other has precisely all exterior points of the clique.

In particular if $\log^2(2C)=o(a)$ the dimension divided by $d+1$ tends to infinity. The theorem works for $H=G-Y$ in a maximum-order graph at any cap whenever $|Y|\le Aa$. More generally it works with any known order ceiling at most $|H|+Aa$. Below the least failing cap this ceiling can be the triangle-free Ramsey order. No assumption on the chromatic number or degrees of the row is needed.

For $R=N_H(x)$ the price is exactly the deficit through $x$. Indeed a selection without tests can take $x$ if absent, and one through $x$ has no test. This application includes links with arbitrary triangle supports. The construction uses no external independence estimate.

## 2. Why the depth multiplies the entropy

We provide details since a bound exponential just in $a$ would lose the dependence on $d$ in (1). This combines repeated independent assignments with the disjoint blocker argument of [PrivateDepth](PrivateDepth.md) and the joint coverage in [JointShadows](JointShadows.md).

Fix a finite triangle-free graph on $q$ vertices of independence $b$ with $q/b>16(A+1)$. For existence, on $q$ vertices include edges independently with probability $q^{-3/4}$. The expected triangle count is $O(q^{3/4})$, and the expected number of independent sets of size $\lceil q^{0.9}\rceil$ tends to zero by the binomial bound. With positive probability both the independence and triangle count are at most $2q^{0.9}$. Removing one edge per triangle increases independence by at most the number removed. Take $q$ sufficiently large and then keep it fixed.

Install $\lfloor a/(8b)\rfloor$ disjoint copies, more than $Aa$ sites for large $a$, with total independence at most $a/8$. Independently for each copy and each row point choose a uniform site in that copy and attach the point just there. Site edges stay bare. No site sees a triangle or supports an old bare edge, by safety of $R$. Thus the output is four-clique-free and its old selections remain safe in $H$. A singleton test assigned to a used site is excluded by bareness. A pair assigned together there is excluded by a triangle.

An excess of exactly $C+1$ uses $1\le j\le a/8$ sites and an old part $U$ of deficit $j-1$. Any safe selection of deficit at most $j-1$ has a disjoint list of $r=\lfloor a/3\rfloor$ tests. Indeed any transversal of its tests costs at least $a-j+1$ by the price definition, and a maximal packing supplies a cover by its endpoints.

Fix a disjoint list and $j$ independent sites. At least $j/b$ copies are used. A particular test fails to be assigned together to any of these sites with probability at most $\exp(-\lambda j)$ for $\lambda=1/(bq^2)$, independently over the list. Choose a sufficiently small constant $\eta>0$ depending only on the template. The probability of hitting at most $\eta a$ listed tests is at most
$$
 \left(\sum_{i\le\eta a}\binom ri\right)\exp(-\lambda j(r-\eta a))
                       \le \exp(-caj)                                  \tag{2}
$$
for some $c>0$. For example take $\eta<1/24$ with $\eta\log(e/\eta)<\lambda/32$ and count possible exceptional subsets. There are at most $(K a)^j$ choices of the sites, with fixed $K$.

**First bound the depth.** If $B$ is the number of row tests, there are at most $(1+B)^r$ choices of the list. By (2) the probability of any excess with $j\ge h=\lceil K'\log(2+B)\rceil$ tends to zero for large fixed $K'$. Here the list is taken directly in $U$, with no hits allowed. We have $B\le C+C^2$ since $R$ is safe, so $h=o(a)$.

**Then retain the depth in the count.** For each $0\le d<h$ take a maximum family of maximal selections of deficit $d$ separated by more than $\eta a/2$ on the row. If all these families have size at most $\exp(ca(d+1)/4)$, fix one disjoint list per representative. By (2) the probability of any failure to hit more than $\eta a$ members for any $j<h$, any site choice and any representative of depth $d<j$ is at most
$$
             \sum_{1\le j<h} (Ka)^j j\,\exp(-3caj/4)=o(1).
$$
Both stages then succeed together. For a small excess extend $U$ to a maximal selection of deficit $d<j$. Pass to its representative. At most $\eta a/2+j-1$ points of the representative's row trace are lost going back to $U$. This cannot destroy all hit tests, a contradiction. This proves the first alternative or the asserted family.

## 3. Extracting physical choices from partial observations

Here is the finite lemma. Let $\mathcal F$ have $N\ge2$ safe sets at deficit $d$ separated on $R$ by more than $D$. Take as coordinates all forbidden cliques crossing $R$, with an unordered pair of proper traces whose union covers the clique, which differ on $R$ and of which at least one contains the exterior side. Let $M$ count these decorated coordinates. A set has a bit at a coordinate only if its trace is exactly one of the pair. Order the two traces once and for all. No completion of missing bits is used.

For any positive integer $l$ with
$$
        3l+d<D/2,\qquad (4M)^l\le N,                                 \tag{3}
$$
the number of shattered sets of physically disjoint coordinates, including the empty set, is at least $2^l$. Here $M\ge1$ when $d<D/2$.

**Proof.** At depth $i<l$ exclude the vertices of the $i$ coordinates already chosen, a set $Z$ of at most $3i$ points. For any two remaining selections $S,T$, orient them so $X=(T-S)\cap R$ has size greater than $D/2$. Then $(S\cup X)-Z$ exceeds $C$. It contains a forbidden clique $e$. This clique meets $X$ by safety of $S$ and goes outside $R$ by safety of $R$. Its two actual traces have union $e$, differ on $X$, and the $S$ trace contains the exterior side. If the $T$ trace does too, each trace must omit a different row point since both are proper and their union is $e$. This forces two row points, a common exterior tip and the two opposite pairs. Thus the pair is separated by a still permitted coordinate. For an independent row exactly one point of the clique is on the row, which proves the stronger description in §1.

In a node with $v\ge2$ sets some coordinate separates at least $\binom v2/M$ pairs. Its two exact branches therefore each have size at least $(v-1)/(2M)\ge v/(4M)$. Discard the sets with neither trace. Recurse in both branches excluding the entire new clique. Inequality (3) permits $l$ levels.

Count shattered sets upwards, using only coordinates outside the ancestor vertices. Every set shattered in either child remains shattered. Every set shattered in both can also be enlarged by the splitting coordinate, with physical disjointness guaranteed by the exclusion. These enlarged sets are distinct and absent from both child counts. Thus the parent count is at least the sum of the child counts. Each leaf contributes the empty set. This proves the lemma.

If the largest shattered disjoint family has size $m$, the count is at most $(M+1)^m$ by padding a sorted list. Here $M=O(C^3)$ since each row point has degree at most $C$ by neighbourhood safety. Apply (3) with $D=\eta a/2$ and $l$ a sufficiently small constant times $a(d+1)/\log(2C)$ rounded down. The first condition uses $d=O_A(\log(2C))$ and $d=o(a)$, the second uses §2. Taking logarithms gives (1). This step is essential because treating all the incomplete coordinates as honest binary words could manufacture combinations never seen in the graph.

**Link consequence.** For $R=N_H(x)$ and deficit through $x$ equal to $a$, no witness in §1 contains $x$ since $d<a$. All exterior points of the cliques therefore lie at distance exactly two from $x$. At least half the coordinates are of one of the following kinds, and projection to them retains every binary word.

* The traces differ outside the row. One may prescribe independently the presence or absence of a fixed distance-two point at each such coordinate, together with the opposite status of a fixed link point. Indeed the full-exterior trace omits some row point which the other trace contains.
* Both traces retain the tip. The corresponding triangles together with $x$ are induced diamonds sharing only $x$, since the tips lie outside its neighbourhood. Every choice of one end of each spine occurs with **all** the exterior tips simultaneously retained. In particular this whole set of tips is safe in $H$.

The second possibility is necessary in the extraction lemma. Take a triangle with row consisting of two of its vertices. The two pairs retaining the third vertex have distinct row traces and zero deficit, but there is no change at the exterior point.

## 4. Repeated openings with a fixed earlier footprint

Assume now $\log^2(2C)=o(a)$ and $H=G-Y$ at maximum order with $|Y|\le Aa$. For **each prescribed** $Z\subseteq V(H)$ of at most $La$ vertices, with $L$ any fixed positive constant, one may require the following simultaneously.

* All coordinates avoid $Z$. All witnesses are maximal in the original $H$ and agree exactly on $Z$, with common intersection $W$.
* Put $d=C-|T-Z|$ for a witness $T$. The bounds in §§1–3 hold with this paid deficit, including $|W|\le d=O_{A,L}(\log(2C))$. The actual deficit in $H$ is $d-|W|$.

To prove this, physically delete $Z$ and use the installation of §2 with parameter $A+L$, assigning only the remaining row points. Keep the original tests and safety in $H$ for the analysis. A site cannot support a bare edge of $H$ or see a triangle, so the output is four-clique-free and its old selections are safe in $H$. Restoring support to an edge newly bare after deleting $Z$ causes no problem. Original singleton tests remain isolated whenever assigned, and a pair assigned together still gives the required triangle. This permits the entire proof of §2 with maximality taken among **frozen-safe** sets avoiding $Z$. No such selection without tests exceeds $C-a$.

Extend each representative to a maximal safe set of $H$. It can only gain points of $Z$, at most $d$ of them. Keep a most frequent footprint. The number of choices is at most $(1+|Z|)^d$, negligible on the log scale $a(d+1)$ since $a\le C$. The restricted family retains its separation outside $Z$. Apply §3 to the restrictions outside $Z$ at deficit $d$, using only forbidden cliques of $H$ disjoint from $Z$. Any set of size above $C$ outside $Z$ still contains such a clique. Every resulting pattern persists on extending the witnesses with the common footprint. This proves both assertions. The restrictions need not be intrinsically safe in $H-Z$.

**Consequence.** Starting with $Z$ empty, keep adjoining all vertices of each new cube to $Z$ until its size exceeds $La$. This produces more than $La/3$ disjoint physical conflicts grouped into cubes. Every later cube realizes all its words with a single fixed pattern on the entire preceding region, empty except at $O_{A,L}(\log(2C))$ points. In fact the exceptional count is negligible compared with the dimension of that later cube, by (1) with its paid deficit. The words of distinct cubes are not asserted to combine arbitrarily.

This gives a sufficient recovery criterion by bounding the dimension in any one such remainder. It leaves open whether maximum order can sustain these simultaneous choices after every affordable deletion. The proof makes no claim that the individual alternatives can be installed as new vertices without changing supports.

[Checks](conflict_cube.py) compare the split recursion with direct shattering and verify the physical choices, including triangles with overlapping traces.
