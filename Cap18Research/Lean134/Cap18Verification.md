# Erdős 151 · Literal cap 18 at order 134

**26 December 2026** · Separate verification project based on [general-n-parametric-theorem at c7df1b3](https://github.com/Drefetr/open-math-agents/tree/c7df1b3482c18f81d5db02a44ba843aacfda61af)

## Result

**Lean verified that every K₄-free graph on at least 134 vertices has a safe set of size at least 19.** The vertices in this set span no triangle, and each edge between them belongs to a triangle in the ambient graph.

The declaration `Erdos151.Cap18.no_cap18_134` excludes a host of literal cap 18 at order 134. The proof in `Lift.lean` transfers a putative cap to any induced 134-set. A triangle in the restriction remains a triangle in the original graph, and an edge bare in the original graph remains bare in the restriction. Thus a set safe in the restriction remains safe in the host. The declaration `Erdos151.Cap18.nineteen` states the hereditary result with both conditions expanded.

The order-134 argument uses the literal safe-set cap. It needs no value of \(H(134)\) and no order-93 premise. Its hereditary consequence guarantees 19 vertices even when \(H(n)>19\). A proof of the full K₄-free target for such orders would have to guarantee the larger set.

## What generalises

In a K₄-free graph \(G\), mark the edges lying in an ambient triangle. A witness \(Q\) is a subgraph of the marked graph that is minimal under edge deletion among those without a two-colouring avoiding monochromatic triangles. Its order counts supported vertices. Its excess is \(2|E(Q)|-8|\operatorname{supp} Q|\).

**General adaptive deletion theorem.** In `AdaptiveCap.lean`, `Erdos151.Adaptive.adaptive_walk` allows arbitrary ambient order \(n\), natural cap \(C\ge8\), natural witness order floor \(q\ge2\) and integer excess floor \(\beta\ge8\). Assume literal cap \(C\), a noncolourable marked graph and both floors on every witness of this one host. Starting with \(s\) active vertices, energy \(E\) and reserve \(M\), it returns a walk of \(k+1\) deletions ending in a good colouring. Its total payment \(P\) satisfies

\[
q+k\le s,\qquad \beta+8k\le E,\qquad
\operatorname{payment}(C,q,\beta,s,k)
\le (k+q)P+2(k+1)M+2(q-1)E .
\]

For a remainder \(R\), let \(U\) be the union of the supports of witnesses contained in \(R\). With \(d_x\) counting marked neighbours in \(U\) and \(b_x\) bare neighbours in \(R\), write \(e_x=d_x-8\), \(D_x=C-8-b_x\), and \(t_x=2D_x-e_x\). The energy is \(\sum_U e_x\). The reserve is \(2\sum_U D_x\) plus twice the number of bare edges inside \(U\). Erasing \(x\) pays \(4b_x+2d_x=4C-16-2t_x\). All marks come from \(G\).

Choose a minimiser of \(t_x\). If its deletion leaves a colourable remainder, take it and stop. Otherwise minimise \(t_x-2e_x\) and take that vertex. The first trial costs no deletion when the second rule is used. It certifies energy at least \(\beta+8\) immediately before a terminal deletion of the second kind. Ties require no lookahead.

### The strengthened drop

Let \(A\subseteq B\) be successive live sets, \(X=B\setminus A\), \(p=|X|\), and write \(m(X)\) for twice the internal marked-edge count. Then

\[
E(B)-E(A)=8p+2\sum_{y\in X}(d_B(y)-8)-m(X).
\]

For \(1\le p\le11\), the K₄-free bound \(3m(X)\le 2p^2\), the inequality \((p-1)(11-p)\ge0\) and integrality give \(m(X)\le8p-8\). If every lost vertex has old degree at least eight, the drop is at least \(8+2(d_B(x)-8)\) for **any** \(x\in X\). This is `Erdos151.Cap18.energy_drop_small` in `Energy.lean`. It has no witness, cap or order assumption.

For a larger loss, a witness through the erasure that still meets the new live set pays the eight-edge cut plus \(e_x\). If the entire witness disappears, charge \(f=\min(e_x,\beta-8)\). This costs at most \(\delta=\max(0,C-\beta)\) units of excess and requires losing at least \(q\) vertices. In the other cases take \(f=e_x\).

### Integer recurrence

Put \(\ell=k+q,\ A_0=4C-16,\ a=q-1,\ c=C-8\). The two initial branches are

\[
B_\beta(s,0)=qA_0+2q\beta,\qquad
B_{\beta+8}(s,0)=qA_0+(2q+2)(\beta+8)-4qc+
\left\lfloor\frac{2q(\beta+8)}{s}\right\rfloor .
\]

For \(k\ge1\), \(b\in\{\beta,\beta+8\}\) and \(F=b+8k\), use

\[
B_b(s,k)=A_0\ell+
\left\lfloor\frac{\ell B_b(s-1,k-1)+
\left\lfloor 2a((s+\ell)F+8\ell s)/s\right\rfloor}{\ell-1}\right\rfloor .
\]

With \(z=s-\ell\), the payment is

\[
\min_b B_b(s,k)
-2ac\min(k,\lfloor z/11\rfloor)
-4\ell\delta\min(k,\lfloor z/a\rfloor).
\]

`Recurrence.lean` proves each rounded step. Its invariant keeps the true live count \(r\) separate from the decreasing upper bound \(s\). If \(U_f\) sums the credited excesses before the terminal deletion, \(L\) counts losses of at least 12 and \(T\) counts the exceptional whole-witness charges, then
\(11L+\ell\le r,\ aT+\ell\le r,\ F+U_f\le E,\ 2U_f\le E-F+cL\).
The branch bound is \(\ell P+2(k+1)M+4aU_f+4\ell\delta T+2aF\). Eliminating the counters and \(U_f\) proves the displayed payment inequality. All rounding is downward. The inequality can be weaker than a single rounding after an exact rational sum.

## How the order-134 proof closes

| Component | Checked content |
|---|---|
| `Witness.lean` and `WitnessProject.lean` | The witness premises are \(q=19,\ \beta=16\). Order 19 and the bound \(\Delta+10\le q_{\rm actual}\) follow from the critical-core argument. At orders 19 and 20 use the sharp density inequality. At 21 through 26 use small density, with a slack contradiction for degree 16 at 26. At larger orders, relabel a putative low-excess witness on 67 labels. Pressure reduces it to order 27 and maximum degree 11, where small density applies. |
| `Adaptive19.lean` | The evaluator used for the certificate is equal to the general recurrence at \((18,19,16)\). The two base values are \(1672\) and \(1264+\lfloor912/s\rfloor\). The discounts are \(360L\) and \(8\ell T\) at their allowed maxima. |
| `CompareGraph.lean` | The ordinary cap-13 edge floor seeds the proofs through cap 17. A strict deficiency bound excludes a colourable host at 134. On the terminal remainder, both triangle-free sides give the mixed degree estimate with tagged active vertices. |
| `GeneralWalkRank.lean` and `HostBound.lean` | Triangle growth, the contact bounds and the two cancelling flows give the graph-level price bound. The repair formula is compared with the envelope on every \(0\le b\le d\le18\). |
| `PriceInterpolation19.lean`, `PriceTable19.lean` and `PriceClosure19.lean` | 22 blocks cover 1,001 active and 6,973 inactive local patterns per block. Kernel checks and interpolation prove the price inequalities for all \(19\le s\le134,\ 0\le k\le s-19\). |
| `Cap18Gate.lean`, `Endpoint.lean` and `Audit.lean` | Combine the graph inequalities, discharge the witness premises and lift by induced restriction. The audit states the result directly in graph adjacency. |

The independent integer replay checks **6,786** support and length pairs. Its minimum scaled margin occurs at \(s=52,\ k=20\), block 3. The lower expression is 15,277,608,000 and the upper expression is 15,277,575,144, a difference of **32,856**. This margin belongs to the integer scaling of the certificate. It gives no uniform price guarantee at other caps.

## Rebuild

This is a standalone development. The verified repository branch was left unchanged. The archive contains the transitive Lean sources used for the audit, including narrowed baseline modules under their original import names. Keep it in its own directory to avoid collisions with the full project. The snapshot source manifest is `SOURCES.tsv`. The original-label definitions and order-67 safety predicate are in `Baseline.lean` and `Order67Reduction.lean`. The final expanded theorem can be read without either project abbreviation.

Use Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Python 3.10 or newer. In a fresh checkout with elan and Git, run from the extracted directory

```bash
lake update
lake exe cache get
lake env python3 rebuild.py
```

With a prepared Mathlib environment, use the same Lean toolchain and run `python3 rebuild.py` with Mathlib and its dependencies on `LEAN_PATH`. The build is serial to limit peak memory. Finite checks can take several minutes each. Successful modules can be reused with `--resume` in the same environment. For the general walk alone use `--target AdaptiveCap`. For the arithmetic replay alone use `python3 -B ReplayPrices19.py`. That replay needs no solver and checks the numbers independently of Lean. The graph proof is in Lean.

## Verification record

The standalone dependency graph contains 389 Lean modules, with 301 unchanged baseline sources, 24 adapted sources at existing module paths and 64 additional modules. The 389 sources compiled in the pinned environment. A second run using only the selected dependencies and packaged sources rebuilt `WitnessProject`, `Cap18Gate`, `Endpoint` and `Audit` to byte-identical objects. The toolchain’s `leanchecker` also replayed 11 key modules from their imports, including the general recurrence, the host and comparison estimates, the witness instance, the price closure and the endpoint. The invocation list and the final Lean output are in `Cap18Audit.txt`.

The endpoint uses only `propext`, `Classical.choice` and `Quot.sound`. In particular, the witness instance has no undischarged fields and the final theorem has no external certificate assumption. This verification uses the standalone import path. The full repository and its CI were outside the build.

### Using the Git patch

The optional `Cap18Lean.patch` adds a separate workstream under `Cap18Research/Lean134` without modifying existing files. In a clean checkout at the baseline, apply it with `git apply Cap18Lean.patch`, then run `python3 Cap18Research/Lean134/prepare.py`. This checks the source hashes and assembles the same project as the ZIP in `Cap18Research/Lean134/project`. Run the build commands there. A descendant with changes to any reused source will require the original baseline or the standalone ZIP.
