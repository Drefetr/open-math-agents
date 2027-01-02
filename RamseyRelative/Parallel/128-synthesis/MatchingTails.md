# Paying for whole families with one random join

The degree test in [ExpandedJoins](ExpandedJoins.md) tried to hit every small rectangle of contacts. A maximal selection can instead pay for a whole neighbourhood of smaller selections. The useful random variable is the **matching size inside the selection**. The matching can be different for each selection, while the graph is fixed.

We get a Ramsey alternative even without finding a pivot cube. For $1\le a\le b$ with $a$ sufficiently large, put $r=\lfloor a/65536\rfloor$. Either
$$
                     M(a+b-r)\ge M(a)+M(b),                          \tag{1}
$$
or for every pair of triangle-free extremizers at $a,b$, one of them has exponentially many (in $a$) separated maximal independent sets near its cap. In that shore a single induced matching of size $\Omega(a/\log^2(2b))$ allows **all** endpoint choices within this family at one common deficit below $r$. Here $M(i)$ is maximum triangle-free order at independence bound $i$. This is a dichotomy. We do not prove the numerical inequality unconditionally.

## 1. A lower tail that permits shared endpoints

Let $H_0$ be four-clique-free with disjoint sets $A,B$ and no edges between them. Allow any mask $E$ of pairs between them with no common neighbour in $H_0$. Two cells clash if they share an endpoint and the other endpoints are adjacent in $H_0$. Nonclashing additions create no triangles, so all are bare and old supports stay fixed. Write $D$ for the maximum clash degree. Draw independent Bernoulli cells of parameter $0<p<1$ conditioned on no clash, obtaining $F$. Put $z=p(1-p)^D$.

Take any rectangle $X\times Y\subseteq A\times B$ and positive integer $k$. Let $L$ be any nonnegative integer lower bound for the number of mask cells remaining in the rectangle after striking out up to $k-1$ rows and up to $k-1$ columns. Then
$$
         \Pr\{\nu(F[X,Y])<k\}\le
                    \Pr\{\operatorname{Bin}(L,z)<k\}.                \tag{2}
$$
For a complete rectangle take $L=(|X|-k+1)_+(|Y|-k+1)_+$.

**Proof.** Query unexamined cells inside the rectangle in any adaptive order. On a yes strike out its whole row and column. All yes answers form a matching. Conditional on the history the remaining law on the unqueried mask is the same hard-core law with neighbours of yes answers forbidden. Every such forbidden cell lies in a struck row or column. Other unqueried cells in the struck lines are left random, not conditioned absent. Each next query has conditional success probability at least $z$. Indeed with that cell omitted the probability of avoiding its at most $D$ neighbours is at least $(1-p)^D$, by exposing them successively, since conditional inclusion under exclusions is at most $p$. Restoring the cell gives inclusion probability $pu/(1-p+pu)\ge pu$ for avoidance probability $u$.

If fewer than $k$ yes answers have occurred when no query is left, at least $L$ queries have been made, since every cell outside the final struck lines was queried. Couple to uniform independent numbers for the first $L$ trials, continuing with forced successes if $k$ has already been reached. This proves (2). A lower bound conditional only on earlier **misses** would not justify the adaptive matching step.

### A tail uniform in the number of contacts needed

For a complete rectangle set $u=|X|-k+1$, $v=|Y|-k+1$, both positive. Write $w=1-z$ and $\lambda=-\log w$. There is a second bound
$$
 \Pr\{\nu(F[X,Y])<k\}
 \le w^{uv}\prod_{i=1}^{k-1}(1-w^i)^{-1}
 \le \exp(-\lambda uv+2/\lambda).                                   \tag{4}
$$
Query one unused row at a time against all unused columns until its first yes or exhaustion, then retire the row. After $j<k$ successes the next row fails with conditional probability at most $w^{|Y|-j}$ by the same exposure argument. A failure to reach $k$ requires $u$ failed rows before the $k$th success. Record the number $j$ of preceding successes at each of these first $u$ failures. The weakly increasing list specifies the entire success/failure prefix. Ignoring the probabilities of successes gives an upper bound $w^{uv}$ times $w$ raised to the sum of the $u$ offsets $k-1-j$. These decreasing (weakly) offsets are in $[0,k-1]$. Sum over their multiplicities, allowing arbitrary multiplicities of positive offsets and filling any remaining positions with zeros. This gives the product. Its logarithm is at most
$$
 \sum_{l\ge1}\frac{1}{l(e^{\lambda l}-1)}
 \le\frac{1}{\lambda}\sum_{l\ge1}l^{-2}\le 2/\lambda.
$$
No union bound over the possible identities of the matched endpoints was taken.

## 2. One finite order test

Safety excludes triangles and bare edges. Target cap $c$. For a safe $T$ in $H_0$ put $X_T=T\cap A$, $Y_T=T\cap B$ and $j_T=|T|-c$. For each inclusion-maximal safe $T$ with $j_T>0$ assign a representative rectangle $X_i\times Y_i$ and require
$$
       k_i\ge j_T+|X_i-X_T|+|Y_i-Y_T|.
$$
Representatives and positive integer thresholds are fixed before drawing $F$. A sufficient condition for an installation of cap at most $c$ is
$$
              \sum_i\Pr\{\operatorname{Bin}(L_i,z)<k_i\}<1,         \tag{3}
$$
with $L_i$ as in (2). One matching in a representative loses at most one edge per missing endpoint. Hence $T$ contains at least $j_T$ disjoint installed edges and a safe subset loses at least $j_T$ points. Every old safe set extends to a maximal one. This proves (3) by the union bound. Conversely the matching requirements on the actual maximal sets themselves are exact, by bipartite covering as in [CutRewiring](CutRewiring.md).

Apply this after any opening and clearing of ExpandedJoins. With $c=C-r$ and order above $M(c)$ at a least failure, the test must fail. It can use the actual maximal selections **after** clearing, including newly safe ones. There is no charge for the number of different sets with the same two traces. In particular $D$ may be linear in $C$ even when the earlier all-rectangles test is uninformative.

### An obstruction at arbitrary cleared rank

Consider a complete expansion with the guarantee of [ExpandedJoins §1](ExpandedJoins.md) that every safe set of size $c+1$ in $H_0$ meets both shores at least $q$ times. Then every maximal excess $T$ has **at least $q+j_T-1$ points on each side**, by removing $j_T-1$ points preferentially from that side. Cover the excesses by representatives that are themselves maximal excesses. Assign $T$ to $S$ only when $j_S\ge j_T$ and the two traces differ by at most $h<q$ in total symmetric difference. Take $k_S=j_S+h$. Now $u,v\ge q-h$ for every representative regardless of how large $j_S$ is. By (4) recovery follows if the number of representatives is strictly below
$$
                        \exp(\lambda(q-h)^2-2/\lambda).             \tag{5}
$$
Otherwise, if recovery is impossible, greedily taking representatives by decreasing excess forces at least this many pairwise separated traces. This is a statement about two traces of **one** maximal selection per representative.

For example take $p=1/(2(D+1))$, so $\lambda\ge z\ge 1/(4(D+1))$. If $q\ge16(D+1)$ and $h=\lfloor q/2\rfloor$, the required log count is at least $q^2/(32(D+1))$. This replaces a logarithmic safety factor in the degree test by a structural alternative, with no upper bound on the excess. It applies separately after every further affordable deletion preserving the expansion hypotheses. When the exponent is negative the estimate gives no useful restriction.

## 3. Full cuts and Ramsey order

Suppose $H_0$ consists of two disjoint four-clique-free graphs of safe ranks $a\le b$, with the full crossing mask. Write $n=|H_0|$. Use $c=a+b-r$ with $1\le r\le a/65536$. Assume $a$ is sufficiently large. If **no** installation attains $c$, one shore has a family of at least $\exp(a/4096)$ inclusion-maximal safe selections at a common deficit less than $r$, separated by more than $h=\lfloor a/1024\rfloor$ in symmetric difference.

To see this, take $p=1/(4(b+1))$. Each degree in a shore is at most its safe rank, since a neighbourhood is safe. Thus $D\le2b$ and $z\ge1/(8(b+1))$. In each shore take a maximal $h$-separated list of maximal selections at each deficit below $r$, using separation strictly greater than $h$. A maximal set of the union above $c$ consists of two such maximal selections with deficits summing to less than $r$. Use the product of the covering lists with $k=r+2h$. Both surviving dimensions in (2) are at least half their respective ranks. Thus $Lz\ge ab/(32(b+1))\ge a/64$, and $k\le Lz/2$. The binomial lower tail is at most $\exp(-a/512)$ by the elementary Chernoff bound. If neither shore has the asserted family, the sum in (3) is at most $r^2\exp(2a/4096-a/512)<1$. This proves the claim.

In a maximum-order least failure this applies to any cleared full cut of remaining order above $M(c)$ with $c<C$, including after common deletions whenever the rank hypotheses persist. For (1) use triangle-free extremizers instead. Their ranks equal the prescribed caps by maximal order. The installed output is triangle-free, so it witnesses (1) directly. This application needs no first-failure assumption or asymptotic independence input.

**Common switches in one shore.** Take the separated family in that shore. Coordinates are a forbidden clique of the shore and an unordered pair of proper traces on it whose union is the clique. A set reports a bit only for one of these two exact traces. There are at most $M_0=20(n+1)^3$ coordinates. We give the short extraction argument to specify the rank used here.

After excluding the vertices of $i$ previously used cliques, any two different family members still have union larger than the shore rank if $3i+r<h/2$. Indeed their sizes agree and their difference has size above $h/2$. Some remaining forbidden clique in that union distinguishes the two, so for a subfamily of size $v\ge2$ one available coordinate separates at least $\binom v2/M_0$ pairs. Both exact branches have size at least $v/(4M_0)$. Recurse excluding its vertices in both branches for
$$
                 l=\left\lfloor\frac{a}{8192\log(4M_0)}\right\rfloor
$$
levels. The size and exclusion conditions hold throughout. Counting shattered sets of pairwise disjoint coordinates as in [ConflictCube §3](ConflictCube.md), take the union of both child lists and additionally put the splitting coordinate on every member of their intersection. This gives at least $2^l$ such sets at the root. If the largest size is $m$ then $(M_0+1)^m\ge2^l$. Even if $l=0$, one coordinate exists by the initial separation. Hence $m=\Omega(a/\log^2(2n))$.

For triangle-free shores every coordinate is a bare edge with opposite endpoints selected in the two states. Any edge between two coordinates would rule out a word. They therefore induce a matching. Also $n\le 2b(b+1)$ by the degree bound and greedy independence, proving the advertised size. In a cleared graph these are intrinsic switches on a shore. Their edges may have had outside tips before clearing.

## 4. A separation from single matchings and small rectangles

There are triangle-free graphs $D$ of order $v$ with transitive translations and independence $\alpha$ satisfying $\alpha/v$ arbitrarily small. Here is an elementary construction. On the binary vectors of dimension $s$ choose $d=\lfloor v^{1/4}\rfloor$ independent uniform generators with replacement, where $v=2^s$. Join vectors differing by a generator. The probability of zero, a repetition or three distinct indices summing to zero is $O(d^3/v)$. For each nonconstant sign character $x\mapsto(-1)^{u\cdot x}$ the sum over generators has absolute value at most $\sqrt{6d\log v}$ simultaneously with probability tending to one, by the fair-sign exponential tail and a union bound. These characters form an orthogonal basis by cancellation and diagonalize adjacency by translation. For an independent set of size $\alpha$, decompose its indicator into its mean and perpendicular part. With $w=\sqrt{6d\log v}$ the zero adjacency quadratic form gives $d\alpha^2/v\le w\alpha$, as required.

Fix such a $D$ with $\alpha/v<1/200000$. Use two copies of the blow-up replacing each vertex by $t$ independent twins and edges by complete joins. On each shore add one further point seeing precisely all twins of a fixed maximum independent set. This preserves triangle-freeness. Each shore has rank $a\in\{\alpha t,\alpha t+1\}$ and maximum degree at least $\alpha t$. Take $r=\lfloor a/65536\rfloor$.

* Every single global matching fails for large $t$. Translate a maximum of $D$ independently on each side and take all its twins. Expected matching edges between the resulting sets are at most $vt(\alpha/v)^2<r-2$. Hence some pair of size $\alpha t$ each misses even the required $r-2$ contacts.
* The maximal sets of a shore are unions of whole twin classes with or without the added point. There are at most $2^{v+1}$, constant in $t$. Thus §3 supplies a fixed wiring at cap $2a-r$ for large $t$. This step permits shared endpoints across demands. Each individual demand still gets a matching.
* Every excess uses at least $q=a-r+1$ points on each side. The maximum degree test (2) of ExpandedJoins on all such rectangles cannot certify the gain. Its right side is at least $16\alpha t\log\binom{vt+1}q>q^2$ for large $t$, since $\binom{vt+1}q\ge((vt+1)/q)^q$.

These are abstract shore controls below extremal order. They separate a single global matching and a particular sufficient probability bound from the new test. They do not demonstrate failure of all other installation methods.

The unresolved part of (1) is whether both extremizers can force failure even with the large switching family. More generally a full cut of a first failure can have a rank sum far above the range of §3. The finite test (3) remains valid there, without guaranteeing a positive margin.

[Checks](matching_tails.py) compare the conditional matching tails with exact probabilities, verify the resulting ranks on small installations and exercise the finite estimates. The large graph construction is a paper proof.
