# Erdős 151 · Excluding 30 highs and reducing 31 at order 67

18 December 2026 · Computer-assisted research checkpoint

## Result

**The lower bound for the noncolourable branch is now 31 highs.** Assume the existing project reductions, embedded order exclusions and comparison inputs described below. In a $K_4$-free graph on 67 vertices with no safe fourteen-set, if the marked graph has no good colouring then the original number $H$ of high vertices satisfies $H\ge31$. At $H=31$ just two internal excesses remain.

An edge is bare if it lies in no triangle. All other edges are marked. A high vertex has bare degree at least six. A safe set contains no bare edge or triangle. A good colouring is a red/blue assignment to the marked edges with no monochromatic triangle.

For the Erdős comparison, a good colouring already gives a triangle-free graph on the same vertices by retaining the bare edges and the red edges. Every independent set in it is safe in the host. Thus a counterexample to the project’s Erdős comparison has to lie in the noncolourable branch. **The stronger assertion of a safe fourteen-set in both branches still has the established lower bound $H\ge30$ for a counterexample.** A separate section below records the restrictions proved here for the colourable case at 30.

### What remains at 31

Let $A$ be the union of the supports of all edge-minimal noncolourable subgraphs of the marked graph, dropping isolates. Let $T=|A|$, and let $J$ be the full marked graph induced on $A$. Put $e=2|E(J)|-8T$. For each vertex use $d,b,h=d-b$ for ordinary, bare and marked degrees. Set $D=\sum_{A}(5-b)$, $w=d+b$ and $W=\sum w$. The width bounds refer to the completion among existing highs described below.

| Internal excess $e$ | $T$ | Edges of $J$ | $D$ | Marked edges leaving $A$ | Bare edges inside $A$ | Even width $W$ |
|---:|---:|---:|---:|---:|---:|---:|
| 14 | 24–27 | $4T+7$ | 14–20 | ≤6 | ≤11 | 1330–1364 |
| 16 | 24–31 | $4T+8$ | 16–19 | ≤3 | ≤9 | 1332–1360 |

These are necessary conditions. The table leaves at most twelve pairs $(e,T)$ to investigate. No realization is claimed.

**Every minimal obstruction has exactly the same support $A$.** If a witness omitted a vertex, its excess of at least fourteen plus a crossing cut of at least eight would force $e\ge22$. Hence deleting any one vertex of $A$ gives a good colouring on the inherited marked edges. At $e=14$ the whole graph $J$ is edge-minimal. At $e=16$ each minimal obstruction is $J$ or $J$ minus one edge. At $T\ge28$ the latter would have excess fourteen and contradict the strict density bound, so $J$ is itself minimal there.

For $m$ marked edges across the boundary of $A$ there is the exact identity

$$
D-e=m+\sum_{v\in A}(13-d_v).
$$

It follows by writing $5-b_v=(13-d_v)+(h_v-8)$. This bounds both the number of marked crossings and the total unused degree at active vertices. In particular at $e=16$ all but at most three active vertices have degree thirteen and all their marked neighbours in $A$. Each crossing edge belongs to an ambient triangle, which uses exactly two crossing edges. Hence $m=1$ is impossible. With two crossings they meet at one endpoint. With three they form a three-edge star or a three-edge path, since no edge is isolated in the bipartite crossing graph.

## 1. Setting up the original high count

Use the lower-frontier proof through 29 highs from the project bundle at revision 6a54336e4b41fc7be87ae07fa4553961adf782cc. The common contact proof and scripts are included under prior. The earlier result covers both colouring branches. For 30 or 31, complete among **existing highs** by adding an edge between two nonadjacent highs with no common neighbour whenever possible. Such an edge is bare, creates no triangle, leaves all previous labels intact and cannot create a safe set. This keeps $H$, the low vertices, the marked graph and every critical support unchanged. All later restrictions retain the labels from this completion. No signing reduction increasing $H$ is used.

Every neighbourhood is safe, so $d\le13$. Any minimal obstruction has minimum degree eight and thus uses only lows. The project transfer in Transfer23.md excludes orders 22 and 23 after the earlier lower-order results. Its input here is the ambient graph with no safe fourteen-set. An obstruction in any later restriction is also an obstruction in the original marked graph, so the order floor continues to apply without any assumption on the safe cap of the restriction.

## 2. A strict density bound for the entire live set

For every nonempty live support in this proof,

$$
24\le T\le37,\qquad \boxed{2e>T}.
$$

First consider a single minimal obstruction of order $T$ and excess $E$. The new local calculation in TenPrice.md prices edges with exactly one degree-eight endpoint. At a vertex of degree $k$, let $t$ count triangles there and $C$ be the sum of incident prices. The bounds on $104t-C$ at eights and $104t+C$ elsewhere are $488+1680(k-8)$. Prices cancel over edges. The critical triangle-versus-edge matrix has full column rank, since a nonzero kernel vector gives a two-sign colouring on its support and every triangle meeting it sees both signs. A good colouring on the other edges would extend, contradicting minimality. Therefore there are at least $4T+E/2$ triangles. Summing gives

$$
312(4T+E/2)\le488T+1680E,\qquad 760T\le1524E.
$$

If $2E\le T\le37$, then $760(T-2E)\le4E\le72$, forcing equality $T=2E$. Since $E$ is even, the four possible orders are 24, 28, 32 and 36. The local slack is at most 72. The link checks force equal numbers of eights and nines. Matching their incidence counts leaves zero pairs of multisets at orders 24 and 28, six pairs at 32 and nine pairs at 36. Checking the availability of distinct common neighbours and corresponding incidences eliminates all fifteen. TenPrice.py checks the local recolourings and all four equality cases.

For the union $A$ take a witness on $s$ vertices. If $s=T$, $e\ge E$. Otherwise a witness through an omitted vertex intersects the first since $2\cdot24>37$. Its cut against the first support has at least eight edges by the project critical cut theorem. Every vertex outside the first support has degree at least eight in $J$, and the cut contributes at least eight additional degrees on the first side. Thus $e\ge E+8$. Since $T-s\le13$, the strict bound transfers. In particular the even excess floors at orders 24–27, 28–31, 32–35 and 36–37 are respectively 14, 16, 18 and 20.

## 3. Matching contact supply to the recipients

Use the prior Order67Small29 model with the actual values of $H$ and $67-H$. In particular each vertex has $t$ high bare neighbours, $r$ bare neighbours in $A$ and $a$ marked neighbours in $A$. The prior incidence equalities keep these counts consistent. We use the internal value $a\ge9$ for the dense count. The inequality $2T\le10|\{v\in A:a_v\ge9\}|+e$ follows by counting two neighbours of higher internal degree at every internal eight, as in the prior proof.

For each vertex complete the marked link to a maximal triangle-free graph $F$ of independence number $k$. The contact units at position $i$ are $u_i=h-1-\deg_F(i)$. Let $S$ consist of positions whose spoke belongs to some minimal obstruction. Then $S$ lies among the $a$ active positions. Its size is zero off $A$ and between eight and $a$ on $A$. On $S$ require minimum degree two, at least $\max(10,|S|)$ edges and at least two edges within the parts of every bipartition. These follow from the critical link tests and persist on adding edges. A single witness supplies the ten-edge bound for order eight or nine, and the minimum degree suffices at larger orders.

MaxLink.cpp and MaxLink.py generate 11,232 records, including the empty link. The construction and isomorphism test are described in MaxLink.md. For fixed $h,k,a$ and membership in $A$, take a maximum for each of the following quantities over all allowed records.

* Total outgoing units.
* Units going into $A$, using all positions in $S$ and the largest $a-|S|$ remaining units.
* Units going outside $A$, using the largest $h-a$ units outside $S$.
* The sum of $(u_i-j)_+$ over those last $h-a$ positions for each $1\le j\le11$. High recipients are all outside $A$.

The first and fourth bounds can be intersected with the old unit and tail bounds. The second and third are summed by donor group against the corresponding directed unit columns. This prevents allocating a donor’s whole supply to a small class of recipients. No rank assumption is imposed on the full marked graph.

## 4. Weighted deletion and the sum over all high roots

The weighted deletion argument is the one in LiveDeletion.md and StrongerDeletion.md. With $\theta$ zero through nine and then $6,16,30,44$, let

$$
W'=\sum_v\left(w_v-[h_v=k_v+1](h_v-3)_+-\tfrac23[h_v=2]\right).
$$

The prior star and leaf comparison lemma and the weighted terminal estimate imply the necessary inequality

$$
87W'-3\sum_v\theta(b_v)+3L(T,e,D)\ \ge\ 87\cdot1336.
$$

Here $L$ is the loss produced by Floor.cpp. The recurrence uses $24\le T\le37$, $e\ge14$ and $1524e\ge760T$ at every nonempty state. This deliberately keeps a few more states than the strict density theorem permits. The nine-link and strict cut tests are enabled. For a potential deletion with internal marked degree $8+q$ and retained bare degree $5-y$, the old shifted loss is $29(16+4y-2q)+14(5-y)$. The table adds $7(y-q)\ge0$, a permissible weakening since the total degree is at most thirteen. The comparison penalty uses bare degrees throughout.

**The additional inequality is obtained by deleting the closed neighbourhood of every high vertex in turn and summing the bounds.** Consider a high $x$ and delete its closed neighbourhood. Exactly $u=r_x+a_x$ original live vertices are removed there. If the remainder still has a live support, the excess has dropped by at least

$$
g(0)=0,\quad g(1)=8,\quad g(2)=14,\quad g(u)=16\quad(u\ge3).
$$

Delete the vertices successively. A deletion of a current live vertex that leaves a live support costs at least 8, 14 or 16 excess according as one, two or at least three vertices cease to be live. This uses the old strict cut at size at most 37. A vertex already outside the live set changes no witness. At least $u$ live vertices are lost in total, proving the displayed bound.

Continue by deleting live vertices until a good colouring exists. With $e\le e_{\max}$ the number $z$ of additional deletions satisfies

$$
0\le z\le j_x=\max\!\left(0,1+\left\lfloor\frac{e_{\max}-g(u)-14}{8}\right\rfloor\right).
$$

Indeed if $z>0$, just before the final deletion the excess is still at least fourteen. Each earlier additional deletion consumed at least eight. Each additional deletion removes at least sixteen units of width since its vertex still has eight marked neighbours. The two terminal comparisons have independence number at most twelve because any comparison-independent set is safe and extends by $x$. Write $T_{12}(n)$ for the established triangle-free edge floor with this cap. Just after the closed neighbourhood deletion the width is at least

$$
P_x=\min_{0\le z\le j_x}\{4T_{12}(66-d_x-z)+16z\}.
$$

Every edge removed in the first step meets $N(x)$. The edges inside $N(x)$ are counted twice and all are marked. Twice their number is at most $M_x=\min(2\lfloor h_x^2/4\rfloor,h_x k_x)$ by the triangle-free link bounds. Therefore

$$
W-P_x+M_x\ \ge\ 2\sum_{v\sim x}w_v.
$$

Sum over all $H$ high roots. Bare incidences give exactly $2\sum t_v w_v$. If $s_v$ counts high marked neighbours, then $s_v\le h_v-a_v$ since all live vertices are low. Hence

$$
\sum_v s_vw_v\ge\sum_v s_v(13+b_v)-\sum_v(h_v-a_v)(13-d_v).
$$

The first term on the right uses recorded marked edge pairs. This proves AllHigh.py. Summing over a fixed set of $H$ roots retains the exact term $HW$ and avoids estimating a variable number of pure roots.

For $H=31$ at $e=30$ and $32$–$36$, All31Simple.py improves the first additional deletion by choosing maximum retained weighted degree and averaging over the residual live set. For $e=38$, All31Light.py uses an alternative choice whenever the residual excess is at most 22. Some live vertex then has internal degree eight, since its support has at least 24 vertices. Deleting a marked neighbour forces both vertices out, so another live support would have excess at most $22-14=8$, impossible. Thus one extra deletion suffices. The complete sums and the separate choices are in All31Simple.md.

## 5. Coverage by integer certificates

The full excess $\sum_A(h-8)$ includes the internal excess plus the marked boundary. The two preliminary certificates bound it by 99 at 30 highs and 101 at 31 highs, using integrality. Thus $e$ is even and at most 98 or 100 respectively. The ranges below allow excess through 102 for convenience. With the necessary weighted score as target, the table gives upper bounds on score minus target multiplied by $10^8$, **after** including the rounding allowance.

| $H$ | $e$ | $T$ restriction beyond the model | Upper numerator |
|---:|---:|---|---:|
| 30 | 14–20 | All | −4,413,034,253 |
| 30 | 22–28 | All | −125,190,262,027 |
| 30 | 30 | All | −32,354,688,445 |
| 30 | 32–46 | All | −47,794,064,909 |
| 30 | 48–102 | All | −281,930,803,298 |
| 31 | 18 | 24–28 | −21,323,482,427 |
| 31 | 18 | 29–36 | −13,261,741,625 |
| 31 | 20 | All | −64,976,703,630 |
| 31 | 22–26 | All | −56,930,677,607 |
| 31 | 28 | All | −213,405,808,393 |
| 31 | 30 | All | −15,581,304,286 |
| 31 | 32–36 | All | −19,173,525,859 |
| 31 | 38 | All | −26,432,545,791 |
| 31 | 40–46 | All | −23,524,100,998 |
| 31 | 48–102 | All | −131,368,796,676 |

The tightest 30-high case is the first. Its margin exceeds 44 score units. At 31 the split at $e=18$ matters because a relaxation over all sizes can average small and large supports. An actual graph has an integer support size in just one of these two ranges.

For $e=14,16$ at 31, impose the weighted score as a constraint and use the objectives in Verify.py, each scaled by 1,000. First prove $D<21,20$ respectively. Then restrict to those debt caps and certify the following strict inequalities.

| $e$ | Width | Twice the internal bare edge count |
|---:|---:|---:|
| 14 | $1328<W<1366$ | $<24$ |
| 16 | $1330<W<1362$ | $<20$ |

Both quantities are even. These inequalities and the strict density lemma give the opening table. At 31 the next split is whether any marked edge leaves $A$. At $e=16$ there are only four possibilities for that boundary up to isomorphism after ignoring isolated vertices, including the empty boundary.

## 6. The separate colourable question

At 30 highs, with no safe fourteen-set, every good colouring now has at most seven pairwise nonconflicting marked edges that are never the minority edge in any triangle. Two such edges conflict when they occur in a common triangle. The completed width lies in $1358\le W\le1382$, and seven independent deletions require $W\ge1380$. The conflict graph is triangle-free, so using the classical $R(3,8)=28$ gives at most 27 never-minority edges. The proof and eleven certificates are under colour. These are necessary restrictions only.

## Replay and scope

Extract Order67Lower30.zip and run the following from its Order67Lower30 directory with Python 3.10 or later and a C++17 compiler named g++. Keep assertions enabled. No optimiser or network access is required.

~~~sh
sha256sum --check SHA256SUMS
python3 -B Verify.py
~~~

Replay.txt records the successful run. The 25 noncolourable and 11 colourable integer certificates check 1,226,261 columns in total. The local link, equality and deletion checks are additional. For every price vector the verifier expands the full column list, checks nonnegative prices on inequality rows, and charges each positive rounding residue at the proved upper bound on its column family’s mass. The final signed upper numerator must be negative.

These additional commands reproduce the prior nine-link, strict-cut and comparison checks used here. The results are in PriorCuts.txt and PriorOverlap.txt.

~~~sh
cd prior/order67_lower
python3 -B NineLoss.py
python3 -B Order67StrictCut.py
python3 -B Order67LowerOverlap.py
~~~

The package contains the numerical dependencies for these runs and selected prior notes. Historical references in those notes point to the wider project. The order-22 and order-23 transfer uses existing external censuses documented in Transfer23.md. The inherited contact, critical-link, comparison and deletion lemmas are inputs. Catalogue completeness retains the published class-count assumptions described in Order67LowerOverlap.md. The graph-to-inequality arguments are mathematical proofs supplemented by exact finite checks. This checkpoint has no new end-to-end Lean formalisation.

