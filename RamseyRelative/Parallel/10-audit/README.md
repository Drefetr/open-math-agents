# Referee report on the planted lower-rank obstruction

**Verdict.** [Obstruction](../../Components/Obstruction.md), [Separation](../../Components/Separation.md) and [Live](../../Components/Live.md) hold with their stated asymptotic quantifiers. The unique bipartite outside support has size $2m$ in each orientation. With the two original anchors fixed, every choice passing the triangle and upper tests therefore supplies its own independent set of size $C+1$ in the proposed repair. With the five remaining rows free, the minimum number of original anchor incidences that must change is one. Both whole sides nevertheless admit an extension, and the live examples permit all $d$ deleted labels to be restored together.

There is one scope clarification for reusing the greedy construction in Live. Choose fillers **only in the original classes**. The added class has none and can never dominate a relevant trace. Section 7 below proves this and gives a bounded simultaneous version in $d$ beyond the fixed-$d$ statement.

**Revision.** The refreshed `research/ramsey-relative-recurrence` tip and the requested reference were both [abf2f98c4966e44b27619648dad3607abbbc4330](https://github.com/Drefetr/open-math-agents/commit/abf2f98c4966e44b27619648dad3607abbbc4330). The comparison was identical, zero ahead, zero behind, no changed files. Direct Git transport failed certificate validation. I created `research/rr-10-audit` at that SHA via GitHub and used an isolated sparse copy of the pinned source and Python dependencies, checking each downloaded blob with `git hash-object`. All contributions are under `RamseyRelative/Parallel/10-audit/`.

**Follow-up.** [OneContact.md](OneContact.md) resolves the one-deletion question negatively with a different host. Its entire forced support survives each single erasure, and two erasures suffice on that family.

## 1. Claim ledger and scope

The section numbers in the source column refer to the papers. The last column refers to this report. O, S and L denote Obstruction, Separation and Live above. E denotes [Bipartite/Example](../../Bipartite/Example.md), F denotes [DegreeThree/Forced](../../DegreeThree/Forced.md).

| Claim | Source | Required input | Verdict and check |
|---|---|---|---|
| Old anchor tests, all site sets, row bounds | [Split, initial data](../../Alternating/Split.md), [Seven §1](../../Private/Seven.md), [Components overview](../../Components/README.md) | Ambient marking, one good signing, original boundary for the anchor tests | Pass, §2. Row bounds hold even for changed anchors at full cap |
| Rigidity at core losses zero and one | E §§1–2, O §2 | Bare matching, guard triangles | Pass, §3. Distinct witnesses for the two signs |
| Prescribed triangles, path, tree and designated tops | O §2 | E, disjoint groups, odd path contacts | Pass, §3. Sizes become maximum by §5 |
| Eligibility with high link degrees and exclusions | O §3, S §1 | Prescribed graph on and off the sampled labels | Pass, §4. Count target bans from the targeting class |
| Sampling and deletion | S §§2–3 | Independent eligible pairs, local star exposure | Pass, §4. Local loss and global loss need different bounds |
| Expansion, concentration and connectivity | S §1, O §§3–4 | Post-deletion estimates | Pass, §§4–5. Connectivity survives the four anchor exclusions in the bulk |
| Mixed safe sets, exact cap, filler losses | O §4 | Class bounds and bare expansion | Pass, §5. Use the maximum of possibly overlapping costs |
| Forced support and lower failure | O §§1,5 | Planted witnesses, joint near test | Pass, §5. Independent blockage follows |
| Simultaneous upper tests | O §6 | Filler losses, bounded added degree | Pass, §6. These tests alone allow a row of size $m$ at $v$ |
| One deletion and whole-side extension | O §7 | Full site test, retained boundary matching | Pass, §6. No transfer of safety through a rewiring |
| Seed, senders and gluing | F §1, [Bipartite/Live §1](../../Bipartite/Live.md), L first section | Folkman and Hales–Jewett, verified below | Pass, §7. Only the old prescribed pattern is forced up to inversion away from the root |
| Every route, every good signing, growth | L middle section | Vertex minimality, surviving signals, single choice of added edges | Pass, §7. Skip the empty filler pool and use the optional edges at $p$ for degree growth |
| Simultaneous restoration within a side | L last section | No selected edges inside the added class, §5 | Pass, §7. Restore only the selected bare edges at deleted labels |
| Script replay and independent control | [Checks.txt](../../Components/Checks.txt) | Pinned Python sources, assertions enabled | Exact match, §8. Finite evidence only |

This is a mathematical audit of the obstruction and its dependencies. The separate results about flips, gadgets and auxiliary rank were replayed as requested. Their general proofs and the Lean draft are outside this verdict.

## 2. Which tests are exact

Let $G$ be K₄-free with safe cap $C\ge4$. A safe set contains neither an ambient bare edge nor a triangle. A bare edge belongs to no triangle of $G$. On $F$ of order $N$ keep all such surviving edges on both sides and assign each surviving ambient marked edge one colour, splitting every surviving triangle. Each side is triangle-free. An independent set of one side is safe in $G$ since any triangle in it would be monochromatic in the other colour. This implication concerns the original sides.

Remove $v_0,p$ and the four alternating link vertices to get $P$. The only neighbours of $v_0$ in $F$ are its bare neighbour $p$ and four vertices joined to it by marked spokes. Fix one sign and write $J$ for its restriction to $P$. Put $b=C-1$ and $m=b-2$. A top, near or lower trace is an independent set of that **particular** $J$ of size $b,b-1,m$ respectively.

Adjoining $v_0$ shows $\alpha(J)\le b$. For one original shore let the rows be $A,A'$ and put $Z=P\setminus(A\cup A')$. A top missing one row could take that link vertex and $v_0$ safely. A near set in $Z$ could take both shore mates and $v_0$ safely. Indeed the spokes are marked, the mates nonadjacent, the root misses $P$, and a triangle using one added link vertex and two trace points would have all edges of the opposite colour. Both extensions would have size $b+2$. Thus each row hits all tops and $\alpha(J[Z])\le m$.

For the repaired graph keep $J$ induced, use sites $xyzuvwt$ with rows $X,Y,X',U,V,W,T$ and edges $xy,yz,xv,zv,yt,uv,vw,wt,tu$. The site graph is triangle-free. Row independence and disjointness along those edges are exactly the remaining triangle tests. For any independent site set $S$, the largest independent set with site part $S$ has size

$$
 |S|+\alpha\left(J\left[P\setminus\bigcup_{i\in S}\operatorname{row}(i)\right]\right).
$$

Empty and singleton site sets are automatic. Enumerating by whether $y$ or $v$ occurs, or directly inspecting the nine edges, gives the entire remaining test.

| Sites | Their row union must hit |
|---|---|
| $xz,xu,xw,xt,yu,yv,yw,zu,zw,zt,uw,vt$ | Every top |
| $xzu,xzw,xzt,xuw,yuw,zuw$ | Every near set |
| $xzuw$ | Every lower trace |

There are no larger independent site sets. In particular the neighbourhoods of $y,v$ are independent, including the rows and respectively $x,z,t$ and $x,z,u,w$. Full cap implies

$$
 |Y|\le C-3=m,\qquad |V|\le C-4=m-1,\qquad |Y\cup V|\le2m-1 .
$$

The pair $yv$ forces the union to hit all tops. It is bipartite, even allowing overlap of the two independent rows, and lies outside $X\cup X'$. These conclusions survive arbitrary anchor changes. For original anchors the lower test says $K=U\cup W$ hits every independent $m$-set in $Z$, while $K\cap V=\varnothing$. Success gives $|P|+7=N+1$. These implications hold whether or not there is an independent outside transversal.

For the one-point deficit in the Components overview, retain original anchors. For a successful repair with $|Y\cup V|=2m-1$ the two rows partition the support in sizes $m,m-1$. The union of the larger bipartition classes over all components has size at most $m$ by the bound on $Z$. Hence the sum of absolute imbalances is at most one and is odd. The sole larger part must go to $Y$. Each point of $Z\setminus V$ anticomplete to $V$ completes a lower trace with $V$, so belongs to $K$ and cannot be in $T$. Two such nonadjacent points would contradict the same bound on $Z$. They form a clique of size at most two, and an edge forces a split between $U,W$.

## 3. Reconstruction of the deterministic part

Take a sufficiently large integer $h$, $n=h^{20}$, $s=h^4$, $t=h^{18}$, $b=n+s$, $C=b+1$. In these formulas $t$ is the target size limit. The site with the same name is unrelated. Shore $d\in\{0,1\}$ has spoke colour $d$ and cross edge $ij$ has colour $1\oplus i\oplus j$. The link is the complete bipartite graph on the two shores of size two. The edge $v_0p$ is bare. Begin with no other edges at $p$ or $v_0$.

### Two cores sharing the link

Do the following once per shore, calling that shore $a_0,a_1$ and the other $c_0,c_1$. Use fresh points both times. There are sixteen points $h_{\sigma ij}$ for bits $\sigma,i$ and $0\le j<4$. Write $\bar j=1-j$ for $j<2$ and $\bar j=j$ otherwise.

* Join $h_{\sigma ij}$ to $a_i$ in colour $\sigma$. For $j<2$ join it to $c_j$ in colour $i\oplus j$ and join the two points with fixed $\sigma,j$ in colour $1-\sigma$.
* Match $h_{0ij}$ to $h_{1,1-i,\bar j}$ by a bare edge.
* For each $(i,j,k)$ with $\max(j,k)\ge2$ add one guard joined bare to $a_{1-i}$. For $u=h_{0ij},w=h_{1ik}$ give $uw,gu,gw$ colours $0,1,0$. There are 24 guards.

The four root triangles split. In one core the remaining triangle types and counts are

| Third vertex or type | Count | Reason for splitting |
|---|---|---|
| $a_i c_j h_{\sigma ij}$ | 8 | Link edge and $c_j$ contact have opposite colours |
| $c_j h_{\sigma 0j}h_{\sigma 1j}$ | 4 | The two $c_j$ contacts differ |
| $g u w$ | 24 | Guard contacts differ |
| $a_i u w$ | 24 | The two $a_i$ contacts differ |

A guard's bare anchor misses both its other neighbours. Matched endpoints have disjoint link contacts, no common guard and no common $h$ neighbour. For the last assertion, a possible common $h$ would use one same-sign edge in a column below two. This puts both matched columns below two, leaving only a matching as cross-sign edges there. Within each fixed first subscript the edges form a matching. A triangle of $h$ points would therefore need a same-sign edge and a common opposite-sign neighbour. Without a matching edge this requires equal indices at both ends of the same-sign edge, which is impossible. These checks exhaust the types. Every coloured edge occurs, including $a_i h_{\sigma ij}$ for $j\ge2$ via a guard's pair. No core point sees both vertices of a shore. No listed triangle has a fourth common neighbour. In particular the common neighbours of a guard pair are the two nonadjacent choices $g,a_i$, and a same-sign pair has only $c_j$. The two cores have no mutual edges at this stage. With the boundary there are 124 triangles and 208 marked edges.

There are eight matched slots and 24 guards, giving cap 32 inside a core. In a full slot $(i,j)$ record which endpoint was selected, naming it by its first subscript. With its guard present, a zero in $(i,j)$ forces zero in a filled slot $(1-i,\bar k)$ for $\max(j,k)\ge2$. These arcs are bidirectional in the full system. The four slots in columns two and three induce a bidirected four-cycle. Every other slot is attached in both directions to both opposite-index cycle slots. Losing one slot preserves connectivity of this bidirected graph. Losing one guard removes one arc, with a directed bypass along the rest of the cycle or through the second attachment. Thus at losses zero and one the selected states are uniform. At 32 both $c_j$ are prohibited by the two same-sign pairs. At 31 at most one of the pairs can be lost. At larger losses the number of $c_j$ is trivially at most the loss.

In sign $\sigma$ use all guards and the eight $h_{\sigma ij}$. The edges between these points have colour $1-\sigma$, and each selected point belongs to an $a$ row in sign $\sigma$. This proves independence and membership separately in each sign. The two witnesses use different $h$ labels.

### Path and bulk

Use a bare path $Q$ on $0,\ldots,2s-1$ and independent bulk classes $X_+,X_-$ of size $n$ each, with no path contacts. In each bulk class designate four distinct points, one bare neighbour of each link vertex. A bulk class and either parity of $Q$ give $b$ points independent in both signs.

Each core heads a path-forcing class. For every path nonedge $ij$ insert a fresh bare pair, with ends attached respectively to $i,a_0$ and $j,a_1$. The number of pairs is $q=(2s-1)(s-1)$. Add $b-33-q$ fillers split as equally as possible between the two anchors by single bare contacts. For $k$ selected path points in a safe set, the path edges force independence. At least $\binom{k}{2}$ slots lose both ends. With $f$ missing fillers and core loss $\delta$, this class and the path contribute at most

$$
 b-1+k-\binom{k}{2}-f-\delta \le b-f-\delta .
$$

For any one path point use the core witness of the chosen sign, all fillers and one compatible end per pair. Every other point of this witness lies in the union of this shore's two original rows.

### Targets

Partition the $n-4$ ordinary points of each bulk class into nonempty groups of size at most $t$, using $O(h^2)$ groups in total. For each group of $\ell$ leaves use a fresh class with $b-\ell$ fillers and one adjacent pair per internal vertex of a balanced full binary tree on the group. Join its ends to all leaves on the respective child sides. With $k>0$ selected leaves exactly $k-1$ pairs lose both ends from leaf contacts. Indeed the subtree of root-to-selected-leaf paths becomes a full binary tree with $k$ leaves after suppressing unary vertices. Thus at most

$$
 b-\ell+(\ell-1)-(k-1)+k=b
$$

points occur with the target. At zero leaves the bound is $b-1$. This includes $\ell=1$. Each specified singleton leaf attains $b$ together with all fillers and one compatible end from every pair. Within each bulk class biject the two designated points of one shore with the two of the other. Each of the four resulting pairs has its own class of $b-2$ fillers and no tree. Both target points and all fillers are needed for $b$. Missing fillers subtract from every bound.

In every target class give the four link vertices one different filler each. Give all class members path contacts $2j,2((j+1)\bmod s)+1$, cycling through $0\le j<s$ on fillers first, then consecutive mates. The pairs partition $Q$ and their distances are $3$ or $2s-3$, odd and at least three for $s\ge3$. Mates receive disjoint pairs. Every path point sees at least $\lfloor(b-t)/s\rfloor$ fillers per class.

All these new edges are bare. Mates share no neighbour, the neighbours on the path of any one point are independent, and no path point sees a link or bulk vertex. Among the bulk points, only ordinary leaves have tree contacts and they have no link contacts. No new point has two link contacts. This also excludes new K₄s. The path and all targets give independent witnesses of the claimed sizes because the only interior conflicts are the slots and the sign-dependent core edges already checked. The next two sections show that no selected edge spoils them and that these sizes are maximum.

## 4. Independent derivation of separation

Let $P_*=P\setminus Q$, $\eta=10^{-3}$ and $r=\lceil\eta n\rceil$. Use $G_0$ for the prescribed graph and $H_0=G_0[P_*]$. For each class $i$ let $D_i$ be its filler pool, taking the entire class in the bulk. Let $E_i$ contain all of $P_*$ outside class $i$, omitting its target if any. Only cross-class nonedges with no common neighbour anywhere in $G_0$ qualify. Also forbid every additional edge from a targeting class to its target. In particular the ban is symmetric as an edge prohibition, while the omissions in the $E_i$ are directional.

### Verifying the hypotheses

There are $O(h^2)$ classes of size $O(n)$, with $|P_*|=O(h^{22})$. Original pools have size $n+o(n)$, hence at most $2n$. Ordinary leaves see $O(\log h)$ ancestors, one endpoint each. A tree endpoint sees at most $t$ leaves and its mate. The other internal degrees are bounded. This gives $\Delta(H_0)=O(h^{18})$ and $e(H_0)=O(h^{22}\log h)$. More importantly, the one- and two-step neighbourhood inside $P_*$ has size $O(t\log h)=o(n)$ from **either** a leaf or an endpoint. A leaf reaches at most $O(\log h)$ sets of at most $t$ leaves and the mates. An endpoint reaches at most $t$ lists of ancestors and the leaves of its mate. Squaring the maximum degree would be insufficient.

A point of $P_*$ has at most two path contacts. Each path point sees $O(h^2 n/s+s)=O(h^{18})$ points of $P_*$, by cycling and the nonedge slots. Common path neighbours therefore cost $o(n)$ per point. Neither the root nor $p$ contributes at selection time.

* For two $r$-sets using disjoint collections of classes, the internal and path exclusions cost $o(n^2)$. For each fixed link vertex only its own path-forcing class can have many contacts. There are $O(h^2)$ contacts elsewhere, including only constantly many across the two cores. At least one of the two sets misses that entire exceptional class. The common-link cost per link vertex is therefore $O(rh^2)$. Charge each target ban from the endpoint in the targeting class. The two directions together cost at most $2rt$, even though a single targeted leaf can lose a whole class. Total cost is $o(n^2)$, leaving at least $r^2/2$ eligible pairs.
* For $x\in E_i$ going into a bulk pool, at most $t$ targets are forbidden and at most four designations are lost to common link neighbours. Going into a targeting class, its target is already omitted from $E_i$, and at most four fillers touch the link. Into a path-forcing class an external point sees at most one vertex of that shore, so at most $\lceil |D_i|/2\rceil$ fillers are lost this way. After the other $o(n)$ exclusions every required list has at least $n/3$ partners. In particular a tree endpoint still has to expand into the **rest** of its target's bulk class.

### Before deletion

Independently sample eligible edges with probability $\rho=h^{-19}$, obtaining $R$. For a sum of independent Bernoulli variables of mean $\mu$, Markov on $2^{-X}$ gives a lower half-tail at most $\exp(-(1-\log 2)\mu/2)\le e^{-\mu/8}$. Counting $a$-subsets and using $a!\ge(a/e)^a$ gives the upper tail $(e\mu/a)^a$ for $a\ge1$.

* The degree mean is $O(h^3)$ and the mean into any $D_i$ is at most $2h$. Choose a sufficiently large constant multiple of $h^3$ and threshold $10h$ respectively. The upper tails are exponentially small against $O(h^{22})$ vertices and $O(h^{24})$ vertex-pool tests.
* Each large pair has mean at least $\eta^2nh/2$. There are at most $|P_*|^{2r}=\exp(O(n\log h))$ choices. Failure to have at least $\eta^2nh/4$ edges anywhere costs at most $\exp(O(n\log h)-\eta^2nh/16)=o(1)$.
* Fix $S\subseteq E_i$, $1\le k=|S|\le3\eta n$, and exclude any $B\subseteq D_i$ of size at most $10k$. There are at least $k(n/3-10k)\ge kn/4$ eligible pairs remaining. This uses $10k\le0.03n$. The mean is at least $kh/4$. The test count at $k$ is at most $O(h^2)|P_*|^k(10k+1)(2n)^{10k}$. Thus the probability of any such count below $kh/8$ is bounded by $\sum_{k\ge1}\exp(O(k\log h)-kh/32)=o(1)$ with a uniform constant.

### Conditional exposure and deletion

Delete every sampled edge in a triangle of $G_0\cup R$. Eligibility excludes a triangle with exactly one sampled edge, so all triangles involved lie in $P_*$. For fixed $v$ write $S_v=N_R(v)$ and $B_v=N_{H_0}(v)$. These sets are disjoint. **Expose only the star at this $v$** for the conditional estimates. Use them uniformly for stars satisfying the local degree bounds, then average and add the probability of a bad star. Conditioning on the global degree, separation or expansion events would require a different argument.

1. An all-sampled triangle uses a sampled edge inside $S_v$. The conditional mean for these edges is $O(h^6\rho)=O(h^{-13})$. Four or more at some vertex cost $O(h^{22-52})=O(h^{-30})$. The loss is at most six incident edges per vertex.
2. A prescribed edge opposite $v$ lies in $H_0[S_v]$. Use **unconditional** bounds here. Two disjoint such edges require four distinct sampled spokes. The union bound is $O(h^{22}(h^{22}\log h)^2\rho^4)=O(h^{-10}\log^2 h)$. For any ordered $v,u$, the mean of $|S_v\cap N_{H_0}(u)|$ is $O(h^{18}\rho)=O(h^{-1})$. The cost of 61 or more anywhere is $O(h^{44-61})=O(h^{-17})$. If the induced graph has an edge, its two ends cover all its edges in the absence of a disjoint pair. The incident loss is at most $2+2\cdot60=122$.
3. A prescribed edge incident to $v$ requires a sampled edge between $S_v\cap D_i$ and $B_v$ to remove a spoke into $D_i$. These two sets are disjoint and neither contains $v$. Conditional on its star, the eligible cross edges are distinct unexposed independent trials. Their mean is at most $10h\cdot O(h^{18})\rho=O(1)$. With $a=\lceil\sqrt h\rceil$, a union bound costs $O(h^{24})(O(1)/a)^a=o(1)$. Each such cross edge costs at most one spoke into this pool by this mechanism.

Consequently every vertex loses at most $128+\lceil\sqrt h\rceil=o(h)$ edges into each pool, allowing overcounts. After deletion at least $kh/8-k(128+\lceil\sqrt h\rceil)\ge kh/10$ edges survive beyond every excluded $B$ for large $h$. If the whole surviving neighbourhood in the pool had size at most $10k$, take it as $B$ to contradict this. For $k=1$ take $B=\varnothing$ to obtain degree at least $h/10$ as well.

Large-set tests can use points outside every pool. The expected **global** number of new triangles is at most

$$
 O(h^{66}\rho^3+h^{22}\log h\cdot h^{22}\rho^2)
 =O(h^9+h^6\log h).
$$

Markov at $h^{12}$ costs $O(h^{-3}+h^{-6}\log h)$. At most $3h^{12}=o(nh)$ edges then disappear, leaving every large pair joined. A union bound combines all failures. Fix one good outcome $G_+$ after deletion. No new triangle survives, and no old triangle was changed. Every selected edge is bare. No planted witness contains such an edge, since it uses just one class together with path points or its protected target. This proves existence independently of any script.

### Concentration and connectivity

If a set in $P_*$ of size at least $4r$ contains no selected edge, a class containing at least $r$ of its points leaves fewer than $r$ outside, by large-set separation. If every class contributes less than $r$, accumulate whole class contributions until first reaching $r$. The accumulation has size less than $2r$ and leaves at least $r$ in disjoint classes, impossible. The dominant class is unique.

Between the two bulk classes every nonempty subset on one shore of size $k\le r$ has at least $10k$ neighbours in the other, as $r\le3\eta n$ eventually. Even after removing two designations from each side, at least $10k-2>k$ remain. In any component the larger of two sides below $r$ would expand past the smaller. If one side reaches $r$, an $r$-subset forces the other to reach $r$ too. Two components now violate large-set separation across opposite bulk sides. Thus the bulk is connected both before and after these exclusions. In the full exterior every other vertex of $P_*$ has selected neighbours in both bulk classes, and path points see fillers. These connections occur on both signs.

## 5. Mixed cases, exact cap and uniqueness

Here is a version of the counting argument that also covers restoration. Allow an extra class $D$ with empty pool and empty list, included in every original $E_i$. Suppose it cannot be dominant in the high range below. For a set of labels require only that it contains **no** edge of $G_+$ and that its restriction outside $D$, boundary included, is ambient-safe. The ordinary construction takes $D=\varnothing$. Write $I$ for the exterior part of the set including any selected labels of $D$.

If $|I|\le b-5$, the cardinality bound follows even on counting all six boundary labels. For $|I|\ge b-4$, the path contributes at most $s$, so $|I\setminus Q|\ge n-4\ge4r$. Use the dominant class above. All exceptional points counted by $j$ below lie in its list, and $j<r$ is within the expansion range.

* **Bulk.** Write $j$ for the number outside the dominant class in $I\setminus Q$. At least $10j$ points of that class are missing, so $|I|\le n-10j+j+s=b-9j$. Hence $j=0$. Every selected link vertex costs a distinct absent designation.
* **Path-forcing class.** The same $j$ costs at least $10j$ missing fillers. The path-slot inequality gives $|I|\le b-9j-\delta$, so $j=0$. Each selected link vertex on the class's shore costs a distinct missing filler. The number on the opposite shore is at most $\delta$ by the core calculation. These charges are disjoint.
* **Tree or designated target class.** Exclude the target itself as well as the dominant class when counting $j$ in $I\setminus Q$. Write $k=|I\cap Q|$. Expansion costs $10j$ missing fillers. The path costs at least $k\lfloor(b-t)/s\rfloor/2\ge10k$, because each filler is counted at most twice. These losses **may coincide**. The target bounds give
  $$
  |I|\le b+j+k-10\max(j,k)\le b-8\max(j,k).
  $$
  Thus $j=k=0$. All target points are already accounted for, including the case of neither or just one designated point. Each selected link vertex costs a separate missing filler.

After ruling out the exceptional points we charge boundary vertices against the actual losses, with no double counting. In all cases at most one of $v_0,p$ can be present. This proves $|I|\le b$ and total size at most $b+1$. In particular **no** label of $D$ occurs in the high range. Adjoining $v_0$ to a planted witness gives a safe set of size $b+1$. Thus the ambient cap is exact, and each original side has independence number $C$ with exterior independence number $b$.

For any trace of size $b-e$, $0\le e\le2$, at most $e$ points of the dominant pool are missing, by the same inequalities with actual losses. Equality at size $b$ requires a full bulk class, at least one path point in the path-forcing case, a nonempty ordinary target selection, or both designated targets, according to the dominant class. This covers traces beyond the explicitly planted lists.

### The forced set

Use $\mathcal X=Q\cup X_+\cup X_-$ to avoid confusing it with the row $X$. For either original shore of either sign put $L_*=\mathcal X\cap Z$. The path and all but two vertices of each bulk side give $|L_*|=2s+2(n-2)=2m$. It is bipartite and meets all tops by the preceding alternatives. In a designated pair exactly one member is outside the chosen rows.

Let $L\subseteq Z$ be any bipartite top transversal. Each singleton path projection forces its vertex into $L$. Every member of a target **class** sees two opposite parity path points. Including it creates an odd cycle along their path segment. Thus the witness with a single ordinary leaf forces that leaf, and the designated-pair witness forces its unique outside member. This proves $L_*\subseteq L$. Both parts of any bipartition of $L$ have size at most $m$ by §2, hence $L=L_*$. Since $Q$ has an edge, no independent outside transversal exists. This is a consequence on all four orientations, with no extra blockage hypothesis.

For original anchors the triangle and top tests alone force $Y\cup V=L_*$. The size bound on $Z$ implies $|Y|=|V|=m$ with empty intersection. In fact §4 shows there are exactly two components in $J[L_*]$, the path and the remaining bulk. There are four ordered proper two-colourings, irrespective of whether further rows have been fitted. For every such split $V$ is a lower trace avoiding $K=U\cup W$ and both anchors. Thus $V\cup\{x,z,u,w\}$ is independent of size $m+4=C+1$. This is the obstruction even if all upper tests are met.

## 6. Checking the proposed rows at every rank

For the greedy choices, the original bulk points and original fillers have no prescribed edges among themselves. The only possible edges in this pool are selected edges. There are $O(h^2)$ previous choices and each forbids $O(h^3)$ candidates, so $O(h^5)=o(n)$ candidates are lost. Every original pool has $n+o(n)$ points, even a prescribed half of a path filler pool has $n/2+o(n)$, and constantly many exclusions per pool do no harm. Fixed designations are chosen first. Distinctness between two rows suffices where required by a site edge.

### Keeping both original rows

Take $V$ to be the even path points and $X_+\cap Z$, and $Y=L_*\setminus V$. For $U=W=K$ choose both anchor-shore designations in $X_+$, two ordinary points in $X_-$ missing both, and two fillers in each original nonbulk class, greedily independent. For $T$ take one anchor-shore designation in $X_-$ and one filler per original nonbulk class, independent within $T$ and avoiding $K$. The anchor rows are independent. Both $Y,V$ miss them, $K$ misses $V$ and $T$ misses $Y\cup K$. These are all nine edge tests.

For the pairs in §2, any anchor suffices when present. Of the other pairs, $uw,yu,yw$ use $K$, which hits all tops and near sets by having two points in every dominant pool. The pair $yv$ uses $L_*$. For $vt$, a top missing $V$ cannot be dominated by $X_+$ and contains the $T$ point in its dominant pool. Of the six triples, three contain both anchors and the other three contain $K$. This proves every upper test. The four-set fails as above. There is no conflict with the neighbourhood bound at $v$, which requires full cap.

### Changing a single incidence

Take an independent $L'$ with one ordinary bulk point per side and one filler from each original nonbulk class. Avoid the four link-attached fillers in every target class. In the chosen shore's path-forcing class take a filler $o$ attached to the first anchor. The opposite path class uses only its own shore for filler contacts. Therefore $L'\cap(A\cup A')=\{o\}$ and $o\notin A'$. Set $X=A\setminus\{o\}$ and $X'=A'$.

Any affected top or near set contains $o$. The mixed-case classification forces its dominant class to be this path-forcing class, since $o$ belongs to neither the path nor a target nor a bulk class. At most one filler is missing and each anchor has many others. Thus the changed anchors still pass their individual top and joint near tests. This verifies those tests anew.

Use $Y=V=L'$, $T=\varnothing$, and $U=W=M$, where $M$ is independent, disjoint from $L'$ and contains three further points of each original pool. Greedy selection applies. The nine disjointness conditions now follow from the two intersections just checked and emptiness of $T$. The row $L'$ meets every top. The row $M$ meets every top, near and lower trace by the pool losses. Pairs containing neither anchor use $L'$ or $M$ including $vt$, triples use both anchors or $M$, and $xzuw$ uses $M$. This is the full occupation test on the changed graph. The minimum cost is one **anchor-to-exterior incidence** with the other rows free.

For an independent $C$-set of a whole original side, the boundary contributes at most three by $v_0p$ and the two retained matching edges of the link. The exterior therefore has at least $C-3=m$ points and contains a lower trace. It meets $M$. Adding one vertex with neighbourhood $M$ gives a triangle-free extension at cap $C$ preserving all old pairs. In particular neither side in this construction is blocked against simple extension.

## 7. Live routes, signings and restoration

The source proves the following order of choices.

$$
 \forall d\ge1\ \exists h_0(d)\ \forall h\ge h_0(d)\
 \exists G_{d,h}\ \forall\text{ live routes to colourability}\
 \forall\text{ good terminal signings}\
 \forall\text{ four orientations}.
$$

For each such choice the claims in the ledger hold. The bare selection is fixed before the route and signing. The witnesses and repaired rows can depend on the orientation. Without senders, O alone fixes a signing. A live step chooses a vertex of a remaining inclusion-minimal noncolourable marked witness and the route stops at colourability.

### External inputs and the sender proof

1. Jon Folkman, [Graphs with Monochromatic Complete Subgraphs in Every Edge Coloring](https://doi.org/10.1137/0118004), SIAM J. Appl. Math. **18** (1970), 19–24. The primary abstract gives $f(r,s)=\max(r,s)$, where $f$ minimises the clique number for red $K_r$ or blue $K_s$ arrowing. At $(3,3)$ this supplies a finite K₄-free seed. Minimise by vertices. Removing all edges in no triangle preserves both arrowing and colourability after any one vertex deletion. This checks the input quoted through [Lange, Radziszowski and Xu](https://arxiv.org/abs/1207.3750).
2. D. H. J. Polymath, [A new proof of the density Hales–Jewett theorem](https://annals.math.princeton.edu/2012/175-3/p06), Annals of Mathematics **175** (2012), 1283–1327, [§1.1, Theorems 1.3–1.4](https://arxiv.org/pdf/0910.3926#page=2). The required finite form is Theorem 1.3 with two colours, also implied by the proved density version at density $1/2$. The alphabet is the finite nonempty edge set of the current bipartite fibre graph. A combinatorial line must have a nonempty variable set.

Here is a check of the intervening argument, since the existence of a Ramsey seed alone does not furnish a distant sender.

* Let $U$ be the vertex-minimal seed minus a vertex $a$. In any good edge colouring of $U$ the spoke constraints at $a$ are inconsistent. Each link edge $ij$ of colour $s$ gives implications $(i,s)\to(j,1-s)$ and $(j,s)\to(i,1-s)$. If complementary literals were in distinct strong components at every vertex, choose the later component in a topological order for each pair. A violated implication and its reversed complement would give a cyclic chain of inequalities with a strict step. Thus some complementary literals over $z$ are mutually reachable. The two paths give odd walks from $z$ to itself with alternating edge colours and opposite first colours. Their lengths are at least five by simplicity and triangle-freeness of the link.
* Use separate edge and triangle copies for $U$, and for **each** good colouring unroll its two walks into two chordless cycles meeting only at a fresh copy of $z$. This graph maps to $U$. Process each edge of $U$ in turn on its two fibres. In a sufficiently long bipartite power, edges are words in the current fibre edges. For each combinatorial line embed the current fibre graph by its fixed edge endpoints and by repeating a vertex on every variable coordinate. A variable coordinate ensures injectivity on each shore and preserves nonedges, so this copy is induced, including any isolated vertices. Glue in the whole current graph for every line, with fresh vertices off those two fibres. Other attachments add no edges inside it. Projection to $U$ persists, so the base remains K₄-free and colourable by pullback. Working backwards picks nested copies monochromatic over each processed edge, preserving the later restrictions. The triangle copies then ensure that any good colouring on a homogeneous copy induces a good colouring of $U$.
* In each specified copy attach two independent centres per cycle pair, one per cycle. Before merging, a good colouring extends by alternating spokes except at the closing edge, where equal spoke colours oppose that edge. All centres remain mutually nonadjacent. Merging a pair preserves K₄-freeness because the union of its two neighbourhoods induces just the two cycles. After all merges the homogeneous copy gives a colouring whose own two walks force contradictory values at the common spoke. Just before the first failed merge the two spokes to $z$ must always differ. Equality would let the colouring descend since no triangle mixes the two cycles away from $z$. This yields adjacent negative signals with nonadjacent outer ends.
* Glue copies on consecutive pairs of a path of $\ell$ edges with private interiors. At each step the preceding union meets the new copy along the shared edge. Colour inversion permits both alternating assignments. The end signals agree for odd $\ell$ and disagree for even $\ell$. Give path vertices their indices and each interior vertex the index of its central path vertex. Adjacent indices differ by at most one, since the two outer ends are nonadjacent. End-edge distance is exactly $\ell-2$. Take $\ell=7$ or $6$. A signal must belong to a triangle, since otherwise it could be recoloured freely.

This verifies [F §1](../../DegreeThree/Forced.md) including the induced-copy condition also used in the [partite seed proof](../../DegreeThree/Examples.md#simultaneous-completion-and-liveness).

### Attachment and the empty class

Each core has $16+8+4+24+48=100$ marked edges counting its link contacts. Use 204 senders, for these two sets of 100 and the four cross edges. The four root spokes are excluded. Share one reference edge and implement each required relative colour with a separate sender. The only old vertices in one sender are the ends of its attached edge. Distance forbids an old-to-reference edge or a private vertex adjacent to both signal pairs. Private interiors of distinct senders have no mutual edges. Any triangle or K₄ using a private vertex therefore lies in its own sender. The attachments preserve all old bare statuses, and any new vertex has at most one old contact per shore. The prescribed colouring extends simultaneously by matching the two signals of each sender.

Add $d$ disjoint stripped seeds. Let $D$ consist of all seed, reference and private vertices. At this point no member touches a path vertex, bulk vertex, filler, $p$ or $v_0$. For fixed $d$ this addition has bounded size. Insert $D$ before sampling as one class with empty pool and empty list. Its members are in every old list. The estimates of §4 survive since all internal changes and additional link contacts are bounded and no target contains an added point. In the high range dominance requires at least $n-4-(r-1)=n-r-3$ members, impossible for $D$. Thus the cap proof in §5 works even before any signing of the seeds. Old witnesses with the root still attain it.

The smallest literal problem with copying O §§6–7 word for word would be asking for fillers from **every** nonbulk class including $D$. In $D$ even one such choice is impossible. Use only the original pools throughout §6. Every relevant trace has an original dominant pool and contains no member of $D$, as proved in §5. New anchor contacts into $D$ miss all the chosen rows and planted traces. This supplies the implicit restriction in L without changing any conclusion.

For degree growth include the optional $h$ edges from $p$ to ordinary points of $X_+$ **after** selection. The new neighbours are independent and miss $v_0$, the only previous neighbour of $p$. No triangle is created and the old witnesses avoid $p$. This option is needed for the unbounded off-root minimum degree at $p$.

### Every route and every signing

No triangle crosses a seed boundary, since all edges crossing it are selected bare edges. The remaining part outside the seeds has a simultaneous signing. On a restricted label set the colouring conditions still separate by seed, even when there are edges whose former triangle witnesses have been deleted. Hence every minimal noncolourable marked witness lies in one intact seed and must use its entire vertex set, by vertex minimality. Conversely each intact seed contains such a minimal witness by finiteness. One arbitrary live deletion disables that copy permanently and leaves every other intact one untouched. Induction gives precisely $d$ steps for every adaptive choice, with no sender damaged.

Marking always refers to the ambient graph. A surviving ambient marked edge that lost its last triangle is still assigned one colour, freely if unconstrained. The original bare edges survive on both sides when both endpoints remain. To apply the sender theorem extend colours arbitrarily to bare edges, which participate in no triangle. The intact senders fix all 204 old colours relative to the reference. At the root, a spoke of colour $s$ forces the other spoke on the incident colour-$s$ link edge to have colour $1-s$. The propagation continues around the alternating cycle. These are precisely the two opposite constant shore patterns and both work. No rigidity of the damaged seeds or of sender interiors is required.

In either terminal sign, independent sets are ambient-safe and the old planted witnesses survive with the appropriate choice of core sign. The link matching, original-row tests, upper solution, lower obstruction, one-contact solution and whole-side extension all follow again. The signed exteriors remain connected by §4. Every surviving point of $P_*$ has at least $h/10$ selected neighbours in an undeleted bulk class, using the opposite one for bulk vertices. Each path point has at least $\lfloor(b-t)/s\rfloor$ filler neighbours, and link vertices see their own path-class fillers. Together with the optional contacts at $p$ these prove both minimum degree claims off the root. They also connect the entire host. There are at least $2\lceil(n-4)/t\rceil$ and at most $O(h^2)$ ordinary target classes, each of order $\Theta(n)$. Thus $N/C=\Theta(h^2)$.

### Restoring all $d$ labels on either side

Fix a terminal side and preserve every old pair. Reinsert each deleted vertex with precisely its incident $G_+$ edges. There are no edges among these new vertices since $D$ was one class. Two selected neighbours of a restored vertex cannot be adjacent even in the ambient host, by bareness. This proves triangle-freeness. Every selected edge of the original construction is present again, and the restriction of an independent set to the old labels outside $D$ is safe by the terminal signing. These are exactly the two conditions of §5, so the cap is at most $C$. It is attained already on the terminal side. This restores all $d$ at once, including for $d>1$, without using any safety implication for arbitrary rewirings or seeking a good signing of the noncolourable host.

### A bounded uniform strengthening proved here

Fix the senders and one stripped seed once. Let $a$ be the number of private and reference vertices and $q_0$ the seed order. For every sufficiently large $h$ put

$$
 d_{\max}(h)=\left\lfloor\frac{n-r-4-a}{q_0}\right\rfloor .
$$

Build once with $d_{\max}$ copies. Then $|D|\le n-r-4$, strictly below the necessary dominance size $n-r-3$. The extra prescribed edges cost $O(n)$ with bounded induced degree since the seeds are disjoint copies of one fixed graph. Only the fixed sender portion contributes old link contacts. All §4 estimates, including the individual lists from $D$, therefore hold with uniform constants. Choose the selection once. For each $1\le d\le d_{\max}$ drop any $d_{\max}-d$ entire seed copies **before** considering routes. No triangle straddled the removed copies. On retained vertices large-set separation restricts, and every required small-set test still has the same destination pool and only a smaller source list. All witnesses and the proof above apply.

This gives a family of different hosts at the same $h$ with compatible choices of selected edges. L states the fixed-$d$ version. No single host has several different compulsory route lengths. Unrestricted $d$ at fixed $h$ would also fail for this restoration rule, since the $d$ restored vertices themselves form an independent set and hence $d\le C$.

## 8. Reproduction and independent finite tests

Use the repository root at the audit revision, with the paper inputs and their dependencies unchanged from the base. I used Python 3.12.16 with assertions enabled and no third-party packages. All scripts use their built-in inputs. The original scripts import from `Bipartite/example_host.py`, `Private/{pivot,seven,centres}.py`, `Alternating/split.py`, `Folding/critical.py` and `glue.py` under `RamseyRelative/`. The audit script [referee.py](referee.py) imports only the standard library.

~~~sh
set -eu
log=$(mktemp)
python3 --version
{
  for script in forcing plant flips gadget rank; do
    echo "python3 -B RamseyRelative/Components/$script.py"
    python3 -B "RamseyRelative/Components/$script.py"
  done
} > "$log"
cmp "$log" RamseyRelative/Components/Checks.txt
wc -cl < "$log"
sha256sum < "$log"
cat "$log"
python3 -B RamseyRelative/Parallel/10-audit/referee.py
~~~

Both runs of the five original scripts exited successfully. `cmp` returned 0 with no output. Each transcript was 32 lines and 2,330 bytes with SHA-256 `14e3e56b03c910133d5465c190097095e6c2835109e4da5389bef1075a8a2635`. The counts include 3,272 planted tests and 340,520 single deletions. The four triples at the start of the skeleton rows are the input values $(n,s,t)$. These models omit the probabilistic separation step. Neither a full trace list nor a cap certificate for those finite skeletons follows from this replay.

### Actual combined transcript

~~~text
python3 -B RamseyRelative/Components/forcing.py
Original core states at losses zero and one 2 64
Path half-sizes 2..7, forbidden neighbour pairs, rejected extensions 91 364
Split sizes 1..14, target subsets, singleton cases 32766 105
Two signs, two shores, all flips blocked, n=5..10, s=3..6 384
python3 -B RamseyRelative/Components/plant.py
Skeleton n,s,t, vertices, edges, marked, planted top tests, single deletions 64 3 12 1338 3228 208 560 37520
Skeleton n,s,t, vertices, edges, marked, planted top tests, single deletions 81 4 11 2050 4776 208 712 60520
Skeleton n,s,t, vertices, edges, marked, planted top tests, single deletions 100 5 16 2352 5614 208 880 92400
Skeleton n,s,t, vertices, edges, marked, planted top tests, single deletions 128 6 19 3290 7796 208 1120 150080
python3 -B RamseyRelative/Components/flips.py
Systems, reducible, zero deficiency, unsatisfiable, maximizing subfamilies 79157 74245 72895 862 249900
N=198 C=86 edges=2891 triangles=124 anchor choices=4 tops=12 lower=12 projections=[12, 24, 0]
Bag size, orientation/support tests, feasible 2 4096 340
N=209 C=90 edges=3135 triangles=124 anchor choices=4 tops=12 lower=12 projections=[12, 36, 36]
Bag size, orientation/support tests, feasible 3 4096 340
python3 -B RamseyRelative/Components/gadget.py
Order, graphs, maximizers, matchings, traces 4 64 208 240 1985
Order, unions, blocked, minimal, splits, outputs, nonempty lower 4 88 6 6 12 0 0
Order, graphs, maximizers, matchings, traces 5 1024 2104 3309 43990
Order, unions, blocked, minimal, splits, outputs, nonempty lower 5 1785 220 220 440 60 0
Order, graphs, maximizers, matchings, traces 6 32768 115098 158282 2908496
Order, unions, blocked, minimal, splits, outputs, nonempty lower 6 76181 2895 3255 6510 4260 1440
Connected family: exterior, cap, output order 6 5 13
Connected family: exterior, cap, output order 8 6 15
Connected family: exterior, cap, output order 10 7 17
python3 -B RamseyRelative/Components/rank.py
Order, auxiliary tests, passed, smaller witnesses 3 56 40 31
Order, auxiliary tests, passed, smaller witnesses 4 656 461 437
Order, auxiliary tests, passed, smaller witnesses 5 12416 10243 9333
Signed hosts, directions, near, lower, lower needing a centre 2906 23248 248 912 328
Abstract example tops, near, lower, witness ['01248', '12478'] ['0356'] ['036', '367'] 36
~~~

### New tests and interpretation

* Enumerate all 128 subsets of the site graph. Check the neighbourhoods and the entire list in §2.
* Reconstruct the common boundary and both cores directly. Compute triangles, bare edges and common neighbours from the graph. At each core enumerate all $2^{16}$ subsets of its $h$ points, excluding forbidden edges and triples. Guards have no mutual edges and each becomes unavailable exactly when both its $h$ neighbours are selected. Count all compatible guard subsets by binomial coefficients. Count prohibited opposite vertices using actual triangles. This checks the loss argument without importing the implication system or taking uniform states as input. The twelve safe size-30 sets with zero prohibitions per core illustrate the need to allow both opposite vertices at loss two.
* For the deletion proof take **every** graph on five prescribed labels, and every subset of eligible edges. Run once with singleton classes and pool $\{4\}$. Repeat with an external vertex 5 seeing 0 and 2, class and pool $\{3,4\}$ targeting $\{2\}$, and remaining classes singletons. The outside neighbour matters even for the empty graph on the five labels. Ignoring it would admit edge $02$, making a one-sampled-edge triangle. The tests concern the deletion mechanism independent of the large-size assumptions.
* Scan the triangles directly and compare the actual lost spokes at each vertex with the union of the three local causes of §4. Check the local loss inequality, allowing overlaps, and recheck the triangle set after deletion. The last output number counts excess cause memberships over the cardinality of the union. Group samples by the exact prescribed graph, vertex and exposed star. Partition the unexposed eligible edges into those internal to the star neighbourhood, those from its pool portion to prescribed neighbours, and all others. For respective family sizes $a,b',c$ and sampled counts $i,j,k$, check every coefficient $\binom ai\binom{b'}j\binom ck$ against the observed joint histogram. Weighting by $\rho^{i+j+k}(1-\rho)^{a+b'+c-i-j-k}$ gives the conditional product law on these instances for any $0<\rho<1$.

Actual output for 28,442 prescribed-graph/sample combinations, 142,210 star checks and 23,436 conditional tables follows.

~~~text
Independent site sets by size 0..4 1 7 12 6 1
Boundary plus cores: edges, bare, marked, triangles 273 65 208 124
Core (2, 3) safe counts by 0/1/2 prohibited opposite vertices at sizes 32,31,30 (0, 0, 2) (0, 8, 56) (12, 260, 756)
Core (4, 5) safe counts by 0/1/2 prohibited opposite vertices at sizes 32,31,30 (0, 0, 2) (0, 8, 56) (12, 260, 756)
Unrestricted samples, stars, conditional tables, losses by cause, excess counts 23352 116760 14200 (50880, 43480, 43480) 27000
External pin samples, stars, conditional tables, losses by cause, excess counts 5090 25450 9236 (1732, 3910, 3910) 760
~~~

## 9. Consequences for the parallel work

* **Usable as proved.** The fixed-anchor obstruction is genuine on all four orientations and persists for every live route and every terminal signing of the live construction. Even the upper solution with independent $K$ fails at the last rank. The invariant in §2 remains applicable when both anchors change. The bounded simultaneous range in §7 is an additional consequence.
* **Limits of this example.** Deleting one suitable filler contact already works with the original site edges. A single independent row also extends either whole side. These hosts cannot establish resistance to every deletion, failure with free anchors, failure for other site graphs, or simultaneous blockage of simple whole-side extension. They have no asserted extremality, criticality or completion property.
* **Residual questions.** No unresolved proof gap remains in the three audited statements under the hypotheses above. Whether one contact always suffices in the general four-orientation problem, and the uniform Ramsey-relative comparison, remain outside what this family proves. The finite checks supply no conjectural step in the existence argument.
