# 88 · Six crossing constraints on the original blocks

**Paper theorem.** Under [65 §1][65], a failure now requires

$$
\boxed{p\ge11,\qquad 5\le \Delta(p)\le p-4.}
$$

In particular the six-constraint comparison holds through **cap 22**, and at every remaining equal-rank candidate with $\Delta(p)\ge p-3$. The conclusion is $|G|\le M(C)$, allowing arbitrary relabelling and rewiring. Neither block is assumed signable. The general case is open.

[Four forced labels at rank eleven](Four.md) excludes $p=10$ by counting repeated contacts on one restriction. [The preceding gap](Gap.md) excludes the upper range of $\Delta(p)$ by making two disjoint edges bare after deleting a common triangle witness. [Exterior tests](Exterior.md) give further comparison cases at **every** remaining gap, including both seven-vertex patterns. They use the other block and the spare vertices even when additional crossing constraints are present.

## 1. Hypotheses and prior inputs

Let $G$ be finite, simple and $K_4$-free. An edge in no triangle is bare. All other edges are marked. Safety excludes bare edges and triangles. Write $S$ for maximum safe size and $\rho(D)$ for maximum size in $D$ with the original ambient prohibitions. A top attains the indicated rank. Intrinsic safety in an induced subgraph implies ambient safety. We recompute the markings in any new graph.

Write $M(r)=R(3,r+1)-1$, $M(0)=0$, $\Delta(r)=M(r)-M(r-1)$. Assume $S(G)\le C$ and order comparison for **all** $K_4$-free hosts of safe cap $t<C$. Partition the vertices into $U,V,D$ with $\rho(U)=a,\rho(V)=b$, $a,b\ge2$, $a+b=C+1$, $|D|=s\le\min(a,b)-2$. Six listed bare pairs or triangles each meet both blocks, lie in $U\cup V$, and witness a prohibition in the union of every pair of block tops. A trace counts a part only if **all** its vertices are included. No further crossing restriction, deletion hypothesis or edge optimization is imposed.

Assume failure. Use [52 §§1–4][52], [60 §5](../60-synthesis/Bridge.md), [65 §§1–6][65] and [77 §1](../77-synthesis/Bridge.md). These give, after exchanging blocks if necessary,

$$
\begin{gathered}
 a=b=p+1\ge11,\quad C=2p+1,\quad s=p-1,\quad m=M(p),\\
 |U|=m+3,\qquad |V|=m+4=M(p+1),\qquad \delta=\Delta(p)\ge5,\\
 M(2p)=2m+p+1,\qquad |G|=2m+p+6=M(C)+1.
\end{gathered}
$$

The list is vertex-disjoint. All $V$ parts are singletons. At most one $U$ part is double. Every top uses at least four whole parts in $U$, three in $V$. Every minimum trace occurs. Each block stays unsignable after one deletion. Here a signing must split every triangle between the two signs. The earlier reductions include the paper recurrence of 65. No gap of five at arbitrary ranks is assumed.

## 2. A common family of restrictions

Choose one representative per part in each block, in **every** possible way. Let $F$ be the set of six representatives on the side in use and $W$ the remainder of that block. On $U$ the unused endpoint of a double belongs to $W$. Put $k=4$ on $U$, $k=3$ on $V$. Then $|W|=m+1-k$. For each $J\subseteq F$,

* If $|J|=k-1$, $W\cup J$ has order $m$ and rank at most $p$ by the trace minimum.
* If $|J|=k$, $H=G[W\cup J]$ has order $m+1$. Smaller-cap comparison forces an intrinsically safe $(p+1)$-set. **Every** ambient top of size $p+1$ there contains $J$ and indeed the corresponding whole parts. Thus $G[F]$ is triangle-free and all its edges are ambient marked. A triangle witness in $H$ of an edge of $J$ lies in $W$, so it survives **all** other complementary representative deletions retaining the pair for the fixed choice of $F$.

On $U$ there is no partition of $F$ into two independent triples. Otherwise add two adjacent sites with these disjoint rows. All new edges are bare, the old intrinsic markings persist, and either triple hits every old top. At most one site can be used, giving order $m+5$ at cap $p+1$. On $V$ an independent four-set is similarly impossible by adding a single site.

For a forced edge $xy$ in $J$, $H$ is unsignable. Otherwise keep all bare edges and the sign containing $xy$. Every independent set of this triangle-free graph is safe in $H$, and no such set of size $p+1$ can contain the required pair. This contradicts the definition of $m$. More locally, the component of $y$ in the link at $x$ must be nonbipartite by [65 §6][65]. We give the deletion argument again in [Gap.md](Gap.md) because we apply it twice in succession.

## 3. Scope and hand-off to 94

Use $a=b\ge12$, $C\ge23$ and $\delta\le p-4$ in place of the corresponding bounds in the synthesis. The forced-four estimate is a standalone lemma for an unsignable rank-eleven domain with four compulsory labels inducing at least two edges and at most one vertex of internal degree eleven. It needs no six-part list. The gap proof needs only the six representatives on the cost-three block and the order and trace conditions above.

The first unresolved step in the gap proof is to control the marked neighbours of a degree-two representative when $\delta=p-4$. Their exterior can now have independence three. The short path or pentagon classification no longer follows. The exterior tests leave open the case where every allowed row misses a suitable near-top and there are enough additional crossings on both exteriors. No general six-constraint theorem, arbitrary-cap comparison or result for hosts containing a $K_4$ is claimed.

## 4. Checks and provenance

Run from the repository root with Python 3.12 and Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). Only the standard libraries are needed.

~~~sh
d=RamseyRelative/Parallel/88-six
python3 -B "$d/check.py"
lean "$d/Trace88.lean"
~~~

[Trace88.lean](Trace88.lean) proves the local score, overlap estimate, summation and order conclusion from explicit integer inputs. The graph reductions, older inputs and gap argument are paper proofs. The four axiom reports use only `propext`, `Classical.choice` and `Quot.sound`, or a subset.

[check.py](check.py) checks the small graphs and arithmetic independently of Lean. Edge masks and generation by independent neighbourhoods agree on all 1,683 labelled triangle-free six-point graphs without an independent-triple partition. Respectively 288, 540, 360 and 495 have 10, 12, 13 and 14 eligible four-sets. Direct bipartitions after 170 tip deletions agree with the path criterion. Both counts of cyclic tip sizes leave only five pairs before the sixth-neighbour contradiction. The score maxima at degrees up to ten and at eleven are 92/101 for ordinary, 96/110 for T and 104/122 for R. All finite deductions have direct proofs in the notes.

The refreshed source `research/rr-77-synthesis` was [2769369847204c86047042aa5c5c99864268f210][base], identical to the reference. No later source change was observed on recheck. Git transport failed. Used the GitHub connector to create the previously absent isolated branch `research/rr-88-six` at that exact commit, with a temporary sparse local copy of the requested source and separate historical reads verified by Git blob hash. Work is confined to `RamseyRelative/Parallel/88-six/`.

Reads included [77](../77-synthesis/README.md) and its [Bridge](../77-synthesis/Bridge.md) and [Checks](../77-synthesis/Checks.md), [60 §5](../60-synthesis/Bridge.md), 39 [Interface][interface] and [Balanced][balanced], 52 [README][52] and [TwoCopies][two], 61 [Rank][rank], 63 [Tops][tops], 65 [README][65] and [check.js][js]. The last was rerun with Node.js on the pinned file. No older build or certificate was changed.

[base]: https://github.com/Drefetr/open-math-agents/commit/2769369847204c86047042aa5c5c99864268f210
[interface]: https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Interface.md
[balanced]: https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Balanced.md
[52]: https://github.com/Drefetr/open-math-agents/blob/3f8d148c3f4202e87a932a8b3094289f618b26af/RamseyRelative/Parallel/52-six/README.md
[two]: https://github.com/Drefetr/open-math-agents/blob/3f8d148c3f4202e87a932a8b3094289f618b26af/RamseyRelative/Parallel/52-six/TwoCopies.md
[rank]: https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/Rank.md
[tops]: https://github.com/Drefetr/open-math-agents/blob/d14140d844702593c9aad92b248ca8e4cbdc2b38/RamseyRelative/Parallel/63-cuts/Tops.md
[65]: https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/README.md
[js]: https://github.com/Drefetr/open-math-agents/blob/47b01e6018049cb6ee91ef9fcd12f11a4a6ed8eb/RamseyRelative/Parallel/65-six/check.js
