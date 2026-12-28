# One erased anchor contact cannot suffice in general

**Theorem.** For arbitrarily large $C$ there is a finite K₄-free host of exact safe cap $C$ with a good signing and the one-bare alternating root, such that on **both shores of both signs** the minimum number of anchor incidences that must be erased for the direct seven sites is **two**. All the original outside bipartite hypotheses hold, with no independent outside transversal. The other five rows are unrestricted.

There are two stronger properties. Fix an orientation, write $B=A\cup A'$ for the old anchor union, $Z=P\setminus B$, $b=C-1$ and $m=b-2$. A top is any independent $b$-set in the chosen signed exterior $J$.

* There is a bipartite top transversal $L_*\subseteq Z$ of size $2m$. **Every** bipartite top transversal $L$ with $|L\cap B|\le1$ contains this same $L_*$. Hence the unique minimum stays unchanged in every region $Z\cup\{r\}$ for $r\in B$. Larger transversals can exist. Even arbitrary additions or transfers at the anchors cannot work if their new union loses at most one old label.
* One fixed choice of the five free rows per orientation passes every triangle, top and near test both initially and after **every** single erasure. The obstruction remains solely at the lower rank once those tests pass.

### Provenance

The negative answer already appears in the parallel [02-resilient construction](https://github.com/Drefetr/open-math-agents/blob/b12181d511ad2f6cf0fd398d184e2b2915a74de4/RamseyRelative/Parallel/02-resilient/README.md), whose block argument I checked. Other constructions are [01-release](https://github.com/Drefetr/open-math-agents/blob/c466ea112152736e3243215b1c2aea0410df1c11/RamseyRelative/Parallel/01-release/README.md) and [05-free](https://github.com/Drefetr/open-math-agents/blob/d94f64daa44176a1e20a841d37a1109aca40dbdd/RamseyRelative/Parallel/05-free/Two.md). Here I protect the path pairs themselves, use all four cross-shore designation pairs in each bulk class, and give an upper solution that survives every single erasure. These changes remove the need to count a substitute for a missing path or bulk label.

This proof uses the [audited core](README.md#3-reconstruction-of-the-deterministic-part) and the original [Separation lemma](../../Components/Separation.md) with its original constants. The refreshed research base is [abf2f98c4966e44b27619648dad3607abbbc4330](https://github.com/Drefetr/open-math-agents/commit/abf2f98c4966e44b27619648dad3607abbbc4330), unchanged from the reference. This follow-up on `research/rr-10-audit` starts at [cee3b4c6](https://github.com/Drefetr/open-math-agents/commit/cee3b4c6db17fd2e4060c1205bc0c77377472b7f).

## 1. Reduction valid after arbitrary edits

Take $F$ to be the entire host. A safe set avoids bare edges and triangles. Both signed sides contain all bare edges and retain their respective colour on the marked edges. Each is triangle-free and its independent sets are ambient-safe. The root $v_0$ has one bare neighbour $p$ and four marked neighbours inducing an alternating four-cycle. Remove these six boundary vertices to get $P$. On each sign separately, adding $v_0$ gives $\alpha(J)\le b$. Each original anchor row hits every top and the two on one shore jointly hit every independent $(b-1)$-set, by [the original safe insertions](README.md#2-which-tests-are-exact).

The direct sites $x,y,z,u,v,w,t$ have rows $X,Y,X',U,V,W,T$ and edges $xy,yz,xv,zv,yt,uv,vw,wt,tu$. For independent rows disjoint along site edges, a successful repair must satisfy

$$
 |Y|\le C-3=m,\qquad |V|\le C-4=m-1 .
$$

Indeed $Y\cup\{x,z,t\}$ and $V\cup\{x,z,u,w\}$ are independent. Since $y,v$ are nonadjacent, $L=Y\cup V$ hits every top. It is bipartite and avoids $X\cup X'$. If $|B\setminus(X\cup X')|\le1$, then $|L\cap B|\le1$. The claimed containment would give $2m\le |L|\le2m-1$. The proof needs no safety assertion after editing and no inherited top or near test for a changed anchor.

## 2. A protected collection of slots

Work on a shore $a_0,a_1$ with opposite shore $c_0,c_1$. A slot is one vertex or two joined by a bare edge. Each slot label sees exactly one $a_i$ in the host. Start with slots having a specified independent selection of one label per slot in the two chosen signed anchor rows. In a path block this choice will depend on a specified path point. A block can contain extra prescribed edges among its slot labels.

Give each slot its own disjoint bare five-cycle of new vertices, called decoys, with no link contacts. Within the block add a separate **penalty pair** for each of the following unordered pairs of triggers.

* Two different nonadjacent decoys, including those from different cycles.
* A decoy and any label of its own slot.

A penalty pair consists of two fresh adjacent vertices, one seeing each trigger, attached one to each $a_i$. When one trigger is a slot label, give its endpoint the anchor missed by that label. The decoy sees no anchor. All new edges are bare. In particular the two fresh endpoints have no common neighbour, and neither has adjacent neighbours.

Write $M$ for the number of slots plus the number of penalty pairs. A safe selection missing $e$ slots and using $k$ decoys has size in the block at most

$$
 M-e+k-\binom{k}{2}-f ,
$$

where $f$ counts chosen decoys whose own slot is occupied. The selected decoys are pairwise nonadjacent and each corresponding penalty pair loses both ends. The $f$ further losses occur in different pairs. For $e=0$ we have $f=k$, while for $e>0$ the gain $k-\binom{k}{2}$ is at most one. Thus the bound is $M$ and at least $\max(0,e-1)$ is lost.

**Replacement property.** With the specified slot selection, no decoys and one available end of each pair we attain $M$ entirely in the old anchor union. Fix any one old anchor label $r$ to avoid. If a completion omits it, use that completion. The only other possibilities are a selected slot label or the compulsory endpoint of a penalty pair whose mate sees a selected slot label. In either case empty that slot. Insert **any one** of its five decoys. No penalty pair now has both triggers present, so complete to $M$ again. In the compulsory-endpoint case take the mate, now available even when the inserted decoy sees $r$. This yields five witnesses avoiding $r$, each with only the corresponding decoy outside the old union. Removing a slot label also preserves compatibility with any fixed path point.

## 3. The signed host before separation

Take $h$ sufficiently large and divisible by four. Set

$$
 n=h^{20},\quad s=h^4,\quad t_0=h^{18},\quad b=n+s,\quad C=b+1 .
$$

Use the boundary of [Bipartite/Example §1](../../Bipartite/Example.md). Spokes to shore $d$ have colour $d$ and the cross edge at indices $i,j$ has colour $1\oplus i\oplus j$. Only $v_0p$ is bare there. Give $p,v_0$ no further contacts. In the exterior place a bare path $Q$ of order $2s$ and two independent classes $X_+,X_-$ each of size $n$ with no path contacts. In each designate a distinct point for each of the four link vertices and join it bare to that vertex. The remaining bulk points are ordinary.

### A path class for each shore

In each path class use the following disjoint blocks. Only the imported cores have marked edges at this stage outside the boundary.

1. **Core block.** Use two copies of the same shore's 40-point core from [Example §§1–2](../../Bipartite/Example.md), with the same contacts to the boundary. In each use the eight bare matching edges and 24 singleton guards as slots. The 32-set on sign $\sigma$ uses all guards and the eight $h_{\sigma ij}$. These labels lie in the union of that sign's two anchor rows and the edges among them have opposite colour. The [core rigidity proof](README.md#3-reconstruction-of-the-deterministic-part) shows that if $u$ opposite link vertices occur in a safe set, each copy misses at least $u$ slots. Protect all 64 slots **together**. The budget is $M_c=64+\binom{320}{2}-320+5\cdot80=51184$. For $u=1,2$ we lose at least $2u-1\ge u$.
2. **Path block.** For every nonedge $ij$ of $Q$ on distinct vertices use two disjoint adjacent pairs as two slots in one block. In each pair one end sees $i,a_0$ and the other $j,a_1$. Its budget after protection is $2+\binom{10}{2}-10+5\cdot4=57$. Any single specified path point permits a choice from each slot. If both $i,j$ are present, both slots are missed, costing at least one even after replacements.
3. **Leaf block of type $i$.** Take two singleton slots both attached bare to $a_i$. The budget after protection is $2+\binom{10}{2}-10+5\cdot2=47$. Missing both leaves loses at least one.

With $q=(2s-1)(s-1)$ path nonedges write

$$
 b-1-M_c-57q=47D+\ell,\qquad 0\le\ell<47 .
$$

Use $D\sim n/47$ leaf blocks with types split equally up to rounding. Finish with $\ell$ separate bare pairs having opposite anchor contacts and no triggers. The class budget is $b-1$. For $k$ selected path points, at least $\binom{k}{2}$ path blocks lose one each, so this class and $Q$ contribute at most

$$
 b-1+k-\binom{k}{2}\le b
$$

before any core or leaf losses. For a specified $\xi\in Q$ use just $\xi$ from the path and attain every block budget. This gives a signed independent $b$-set whose original outside projection is $\{\xi\}$. The replacement property applies even if a released point is in a path block. A released endpoint in a final pair is avoided just by choosing its mate.

### Target classes

Partition the ordinary points in each bulk class into groups of size at most $t_0$ using $O(h^2)$ groups. Also use **all four pairs** consisting of one designation of each shore in each bulk class, for eight designated targets in total. Each target $D'$ of size $l$ has its own class with $b-l$ independent fillers, four distinct ones attached bare to the four link vertices.

For an ordinary group add the balanced binary tree pairs of [Obstruction §2](../../Components/Obstruction.md). Each internal node has one fresh adjacent pair whose two ends see the leaves under its respective children. For $k>0$ selected leaves, $k-1$ pairs are empty, by counting the branching nodes of the subtree spanning those leaves. The class and target therefore give at most $(b-l)+(l-1)-(k-1)+k=b$, and at most $b-1$ for zero leaves. Each singleton leaf attains $b$ with the fillers and compatible pair ends. For a designated target use no tree. Both target points and every filler are required for $b$. Missing fillers subtract from all these bounds.

Label $Q$ from 0 to $2s-1$. Give each member of each such class two path contacts $2j,2((j+1)\bmod s)+1$, cycling through $0\le j<s$ with fillers first and pair mates consecutive. These pairs of contacts partition the path and span odd subpaths of length at least three. Each path point sees at least $\lfloor(b-t_0)/s\rfloor$ fillers per target class.

**Marking.** The only triangles are the split root and core triangles of [the audit](README.md#3-reconstruction-of-the-deterministic-part). Each original slot pair in a path block has different anchors and distinct path contacts at its two ends. Parallel copies are disjoint with no edges between them. Every penalty endpoint has independent neighbours, and the decoy cycles are chordless. Tree mates have disjoint path and leaf contacts, the ordinary leaves have no path or link contacts, and target fillers see one link vertex at most. The extra designated targets add no edges between the designated points. Hence all the asserted bare edges are bare, the signing is good and there is no K₄.

## 4. Separation with the original constants

For selecting added edges only, contract the two singleton leaves in each leaf block to one point. Take the simple quotient with adjacency if any representatives were adjacent. Each fibre is independent and has at most two vertices. Apply [Separation](../../Components/Separation.md) to the quotient outside $Q$ and the boundary. The classes are the two bulk classes, the two path classes and the individual target classes.

Use the lemma at parameter $g=h/2$, with $n_0=g^{20}=n/2^{20}$ and $H=\lceil n_0/1000\rceil$. This fixed rescaling allows the original numerical hypotheses. In each class take a destination list of just $n_0$ points.

| Class | Destination list | External source list |
|---|---|---|
| Bulk | Ordinary points | All other classes |
| Path | Contracted leaf blocks, half of each type | All other classes |
| Target | Fillers with no link contact | All other classes except its target |

In the path row the list contains $n_0/2$ points of each type, available because $D\sim n/47$. Forbid all additional edges between a target class and its own target. Otherwise allow cross-class nonedges without a common neighbour anywhere in the prescribed quotient.

* There are $O(g^2)$ classes and $O(g^{22})$ points. Inside the sampled vertex set each block is bounded, an ordinary leaf sees $O(\log h)$ ancestors and a tree endpoint at most $t_0$ leaves and its mate. Repetition of designated targets introduces no prescribed tree edges. The maximum degree is $O(g^{18})$, the edge count $O(g^{22}\log g)$, and the one- and two-step exclusion at a vertex is $O(t_0\log h)=o(n_0)$. The last bound follows by alternating leaves and ancestor endpoints.
* Each sampled point sees at most two path vertices. Each path vertex sees $O(h^2 n/s+s)=o(n_0)$ sampled points by cycling and the two slots per nonedge. The high link degrees cost little between $H$-sets using disjoint collections of classes. For each link vertex all but $O(h^2)$ contacts lie in a single path class, so the loss is $O(Hh^2)$ per link vertex. Target exclusions cost at most $2Ht_0$ pairs by charging from the targeting endpoint. Together all losses are $o(H^2)$, leaving at least half the pairs eligible.
* For an individual source going into the bulk at most $t_0$ targets are forbidden. For expansion into a target class the exempt target has already been omitted. Neither destination list has link contacts. For a path class an external quotient vertex sees at most one member of its shore. At least half the destination list survives this restriction. After all other losses each required source has at least $n_0/2-o(n_0)\ge n_0/3$ eligible destinations.

Thus we may fix one selection from the lemma. Lift each chosen edge to all edges between its two fibres. A triangle using a lifted edge projects injectively to a triangle using a chosen edge, impossible. All added edges are bare and the maximum added degree is $O(h^3)$. The top witnesses use one class together with its protected target or path points, so they remain independent. Contracted points are used only to select edges. All counts and tests below concern actual vertices.

## 5. Exact safe cap

Let $I$ be the exterior part of an ambient-safe set. If $|I|\le b-5$ even counting the six boundary labels gives at most $b+1$. Otherwise $|I\setminus Q|\ge n-4$ since the path has independence number $s$. Its image has at least $(n-4)/2\ge4H$ points and contains no selected edge because we lifted the complete joins. By separation all but fewer than $H$ image points are in one dominant class.

Write $k$ for the number of **distinct images** of selected external points on that class's source list. These account for at most $2k$ actual outsiders. Since $k<H$, the lemma excludes $10k$ destinations if $k>0$. A lost destination in a path class means both leaves of a separate block are missing and costs at least one.

* Under bulk or path dominance we thus have $|I|\le b+2k-10k=b-8k$, so $k=0$. In the bulk each selected link vertex costs a distinct missing designation. In a path class each selected anchor costs both leaves of a separate block of its type. Opposite link vertices are paid for by the core loss in §3, independently of the leaf blocks.
* Under target dominance its own target was counted already in §3. Write $j=|I\cap Q|$. Path contacts cost at least $j\lfloor(b-t_0)/s\rfloor/2\ge10j$ fillers, possibly overlapping the expansion losses. Thus $|I|\le b+2k+j-10\max(k,j)\le b-7\max(k,j)$. Hence $k=j=0$. Each selected link vertex costs a different filler.

At most one of $v_0,p$ can occur. This proves both $|I|\le b$ and the ambient bound $b+1$. The planted witnesses extend by $v_0$ on their own sign, proving equality and $\alpha(J)=b$ on both signs.

Call an individual bulk point, a pair of leaves of one leaf block, or a target filler a unit of its class. A trace misses a unit if it contains none of its points. The estimates show that every independent trace of size $b-i$, $0\le i\le2$, misses at most $i$ units of its dominant class. Equality at $b$ requires the whole bulk class, some path point, at least one ordinary target leaf, or both designated target points, respectively.

## 6. Every old forced point remains compulsory

Fix the sign and shore arbitrarily. Put

$$
 L_* = Q\cup ((X_+\cup X_-)\setminus B).
$$

It is bipartite and has size $2s+2(n-2)=2m$. Each designated target has one member in each shore's rows, and hence one outside this shore. The equality cases of §5 give a hit on every top.

Now let $L$ be any bipartite top transversal with $|L\cap B|\le1$. If there is a label in this intersection call it $r$.

1. For every $\xi\in Q$, use the witness from the chosen shore's path class. If there is no such $r$ or a completion avoids $r$, the only possible hit is $\xi$. Otherwise replace the affected slot as in §2, retaining the same $\xi$. The five resulting tops have projections outside $B$ equal to $\{\xi,d\}$ for the five successive decoys $d$ of one cycle, and all avoid $r$. Omitting $\xi$ would force a bare odd cycle inside $L$. Thus **the entire path is forced**, including when $r$ lies in a path block.
2. Every member of every target class sees the endpoints of an odd subpath of $Q$. Its inclusion would create an odd cycle. This excludes even a released target filler. The top through each single ordinary leaf therefore forces the leaf itself.
3. For each outside designation $w$ in a bulk class, use the two designated targets pairing it with the two anchor-shore designations there. At least one of those two partners is absent from $L$. The top on that pair consequently forces $w$.

This proves $L_*\subseteq L$ and the contradiction of §1. It also proves absence of independent outside transversals directly, since $Q$ contains edges. In particular the four bipartite hypotheses hold simultaneously in one genuine host. Each sign uses its own core witnesses throughout.

## 7. Sharpness and the surviving upper tests

In all the selections below a bounded number of units per class can be chosen greedily to form an independent row. They have no prescribed edges between prospective units. Choose any required designations first within a single bulk class. The $O(h^2)$ previous choices forbid $O(h^5)=o(n)$ prospective units by added edges, and each available pool has size $\Omega(n)$ even after prescribing a leaf type or excluding all link-attached target fillers. For a second row, disjointness from the first costs only constantly many units per class.

**Zero or one erasure.** Put the even path vertices and $X_+\setminus B$ in $V$ and the rest of $L_*$ in $Y$. Choose two disjoint independent rows $K,T$ by the table.

| Pool | $K$ | $T$ |
|---|---|---|
| $X_+$ | Both anchor-shore designations | Two ordinary points |
| $X_-$ | Two ordinary points | Both anchor-shore designations |
| Each other class | Two units | Two different units |

Set $U=W=K$. Then $K$ misses $V$, $T$ misses $Y\cup K$ and the anchors miss $Y\cup V$. All triangle tests pass even after any erasure. Both $K,T$ meet every top and every near set by §5. The only independent pairs without $u,w,t$ are $yv$ and $xz$. The former uses $L_*$ and the latter still has an untouched original anchor. Every independent triple uses at least one of $u,w,t$. Thus these same rows work through the upper two ranks for **every** single erasure. The sole independent four-set $xzuw$ can take $V$, an independent $m$-set, giving $C+1$. Section 6 excludes every other choice of the five free rows too.

**Two erasures.** Choose an independent row $L'$ consisting of one unit per class, using ordinary bulk points and avoiding link-attached target fillers. In the chosen shore's path class take a leaf block of type zero. Only its two leaves meet $B$. Erase their two incidences at $a_0$. A top or near set containing either leaf must be dominated by this path class, since elsewhere the leaves are listed outsiders. Such a trace misses at most one leaf unit, leaving many contacts to both anchors. Hence the trimmed anchors still hit the tops individually and near sets jointly.

Take $Y=V=L'$, $T=\varnothing$, and $U=W$ equal to an independent row of three further units per class disjoint from $L'$. The latter row meets every top, near and lower trace. The row $L'$ meets all tops. Adjacent rows are disjoint. Every independent set of sites using $u$ or $w$ passes by the three-unit row. Of the others every pair uses an anchor or $L'$, and the only triple is $xzt$. There is no other four-set. This verifies the exact occupation bound and proves minimum cost two. This is a statement about the fixed nine site edges. It supplies no obstruction to arbitrary whole-side extension or to the Ramsey-relative comparison.

### Optional lift to every terminal signing

The signed host already answers the question. For the stronger version, fix $d\ge0$ first. Apply the [audited sender and seed construction](README.md#7-live-routes-signings-and-restoration) **before** contraction and separation. There are $4+4\cdot100=404$ old marked edges away from the root. Attach private distant senders to those edges and a common reference, then add $d$ disjoint stripped vertex-minimal seeds. All new vertices form one bounded class with empty destination and source lists. Include them in every old source list. They see at most one member of each link shore and have no prescribed path, leaf-block or bulk contacts. They leave all the estimates of §4 unchanged. Their class cannot dominate, so §5 still proves the ambient cap and excludes them from every high trace. Choose units only in the original classes.

Every live route deletes one vertex of each seed, since no triangle crosses the boundary of any seed and the rest is colourable. All senders survive, fixing the prescribed colours up to global interchange, with either constant-opposite spoke pattern. Retain the ambient marking, including on edges that lost their last triangle. All planted tops survive on the appropriate sign. New anchor contacts occur in none of them and in none of the chosen free rows. Thus §§6–7 apply after every route and every good signing for sufficiently large $h$ depending on $d$. For $d=0$ this also gives a colourable example resistant under every good signing.

## 8. Finite checks

The local checks support the proof and do not certify the separation outcome. From the repository root on Python 3.12.16 with assertions enabled, run

~~~sh
python3 -B RamseyRelative/Parallel/10-audit/referee.py
python3 -B RamseyRelative/Parallel/10-audit/one_contact.py
~~~

The first output and core counts are [recorded in the audit](README.md#8-reproduction-and-independent-finite-tests). The [new check](one_contact.py) builds a leaf block and a doubled path block with actual penalty edges. It enumerates every independent subset of the slot and decoy vertices, maximises over the separate pairs, and identifies the points common to all pair completions for each pattern. For each possible release it checks for an avoiding original completion or all five avoiding replacement projections. For a path block this is repeated with neither trigger or either one selected. Both triggers together empty the two slots. The designation check tests all subsets on four labels, in both shore orders. The site check tests all 128 subsets. The output is

~~~text
Leaf block maxima at 0,1,2 slots occupied [46, 47, 47] avoided, replaced 80 12
Path block maxima at 0,1,2 slots occupied [56, 57, 57] avoided, replaced 318 24
Admissible designated hitting sets across two shores 6
Independent site sets by size [1, 7, 12, 6, 1]
~~~

I also ran the [02-resilient control](https://github.com/Drefetr/open-math-agents/blob/b12181d511ad2f6cf0fd398d184e2b2915a74de4/RamseyRelative/Parallel/02-resilient/check.py) at its pinned revision with `python3 -B`. Its output matched that branch's §9. That control uses three copies in the core block and unprotected path pairs. The present two-copy calculation uses the loss-one core lemma and the new protected path check above.
