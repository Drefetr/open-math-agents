# Erd?s 151 research results

## Threshold-13 frontier review

The first unassembled threshold-13 obligation is the original inequality for $61\le n<64$, conditional on $H(n)=13$. For each $K_4$-free $G$ on `Fin n`, prove `G.cliqueTransversalNumber ≤ n - Erdos151.H n`. [Live target](https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four) · [Exact 61–63 leaf](https://github.com/lefttosolve2/open-math-agents/pull/96816)

| Orders | Threshold-13 coverage |
|---|---|
| $n\le60$ | The threshold premise is impossible. Merged #85902 proves `R313.H_le_of_le_60` by restricting the 60-vertex triangle-free witness with independence number at most 12. An independent Python replay matched the encoded matrix to its published source. It found 349 edges, no triangles and independence number 12, using 347,970 memoized include/exclude states. [Pinned merged Ramsey witness](https://github.com/lefttosolve2/open-math-agents/blob/b22320b44a722a2db67e625984034809c75c11da/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.H2.lean) |
| 61–63 | There are two written approaches. Closure in Lean is outstanding. [Ed721 order 61](https://github.com/Ed721/open-math-agents/blob/0781b4deaaf7531df90c2eb75ea61ff24f86e6fa/research/erdos151/Order61.md) · [Ed721 orders 62 and 63](https://github.com/Ed721/open-math-agents/blob/0781b4deaaf7531df90c2eb75ea61ff24f86e6fa/research/erdos151/Orders62and63.md) · [Exten298 archive](https://github.com/user-attachments/files/35560928/Erdos151-threshold13-Exten298.zip) |
| 64 | The exhaustive split by ambient degree twelve is an open pull request. The exact reduction and both leaves have reported local checker validation. [Order-64 split and leaf sources](https://github.com/lefttosolve2/open-math-agents/pull/96816) |
| 65 | Merged `Erdos151.threshold_thirteen_ge65_conditional_local` assumes the degree-eight coloring theorem. Its source has reported checker validation in open #96830. [Merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/67422) · [Coloring theorem](https://github.com/lefttosolve2/open-math-agents/pull/96830) |
| $n\ge66$ | Merged `Erdos151.threshold_thirteen_ge66_local` proves the threshold-13 conclusion for all $K_4$-free hosts in this range. [Merged proof](https://github.com/lefttosolve2/open-math-agents/pull/66089) |

A Python replay compared the matrix bit-for-bit with `R313.big` and computed the independence number by maximizing over including or excluding a pivot vertex. The public matrix SHA-256 was `d619f0bfed32af5e2fbc8c724d9c65dbf388a19d5647d20e7835b501bc03227a`. [Pinned matrix](https://github.com/google-research/google-research/blob/215d34f3e54ac2151a866002fdbe6243a6a04631/ramsey_number_bounds/improved_bounds/R%283%2C%2013%29%20%3E%3D%2061.txt)

## Order-61 deletion count

For three leaves $x$ of a core star, let $D_x$ be the exterior vertices deleted by leaf $x$ and let $O_x\subseteq D_x$ be its omitted core neighbors. If each omitted vertex also belongs to some $D_y\setminus O_y$, the union of the $D_x$ is exactly the union of the $D_x\setminus O_x$. This gives $|\bigcup_xD_x|+\sum_x|O_x|\le\sum_x|D_x|$ by the union bound and the disjoint decomposition of each $D_x$.

Suppose the ambient host has no safe 13-set and a choice of four anchors leaves a compatible 33-vertex remainder. The remainder has no ambient safe nine-set, since such a set would extend by the four anchors. The residual exclusion lemma then makes the remainder anticomplete to the anchors, because every retained anchor neighbor is active in the core. For any omitted core vertex $z$, its spoke to the omitting leaf is nonbare. Outside the center's closed neighborhood, $z$ forms no triangle with two anchors. If $z$ has no bare edge to any leaf, adding it gives a compatible 34-vertex set with an active core vertex. A safe nine-set there would again extend by the four anchors. The core exclusion applies to every 34-vertex set with no ambient safe nine-set, including this enlargement. A leaf joined to $z$ by a bare edge must therefore delete it, with $z$ outside that leaf's omitted-core set. This supplies the union hypothesis.

For every leaf $x$, write $d_x$ for its ambient codegree with the center and $r_x$ for its number of retained exterior core neighbors. Then $7\le d_x+r_x+|O_x|$ by the core degree lower bound of eight, while $|D_x|=\deg_G(x)-1-d_x-r_x\le 11-d_x-r_x$ by the ambient degree cap. It follows that $|D_x|\le4+|O_x|$. Thus the leaf union has size at most twelve. The center deletes at most thirteen vertices, giving at most 25 deletions, whereas a 33-vertex remainder of a 61-vertex host needs 28. This rules out the 33-vertex remainder under the 33- and 34-vertex exclusion hypotheses. Proving the exclusion hypotheses in Lean and excluding charge 29 are separate obligations. [Star definitions and overlap step](https://github.com/Ed721/open-math-agents/blob/0781b4deaaf7531df90c2eb75ea61ff24f86e6fa/research/erdos151/Order61.md#L3-L10) · [Residual exclusion proof](https://github.com/Ed721/open-math-agents/blob/0781b4deaaf7531df90c2eb75ea61ff24f86e6fa/research/erdos151/Orders62and63.md#L5-L23)

The counting statements and their exact graph premises were independently reviewed. A proof of order 61 leaves the order-62 and order-63 implications to verify when $H(61)=12$.

## Lean toolchain and deletion-count replay

The target project pins Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean `v4.33.1`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The checks used the official Windows Lean release, verified against SHA-256 `f63029c0e1e6daed0f4807481b6fcd8f8b77fbce6d63f205c7f9191072387a7a`, and the required Finset modules at the pinned Mathlib revision. The replay commands below expect both under a scratch directory, with `$env:TEMP/erdos151-lean4331` as an example. [Target toolchain pin](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lean-toolchain) · [Lean release](https://github.com/leanprover/lean4/releases/tag/v4.33.1)

The exact `Order61DeletionCount.lean` file passed the local Lean check. Its SHA-256 is `39cb4aeba31b3313a11cf2da36863e5073cc5aefc1fb2a1954a59427d830f976`. The separate audit copy adds `#print axioms` after the two declarations. Both checks exited successfully. [Checked Lean file](Order61DeletionCount.lean)

```powershell
$swarmScratch = Join-Path $env:TEMP 'erdos151-lean4331'
$swarmSource = (Resolve-Path -LiteralPath 'Order61DeletionCount.lean').Path
$swarmBin = Join-Path $swarmScratch 'lean-4.33.1-windows/bin'
$env:PATH = $swarmBin + ';' + $env:PATH
Set-Location -LiteralPath (Join-Path $swarmScratch 'mathlib4')
lake env lean $swarmSource
lake env lean (Join-Path $swarmScratch 'AuditOrder61DeletionCount.lean')
```

```text
'Erdos151.Order61.card_biUnion_add_sum_omitted_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos151.Order61.star_deletion_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The exact ordered-sum import was fetched with `lake exe cache get Mathlib.Algebra.Order.BigOperators.Group.Finset`. The check used the standalone Mathlib declarations.

## Graph integration for order 61

Lean checked both finite-set statements. The second, `star_deletion_card_le`, proves at most 25 deletions from the explicit overlap and cardinality assumptions. The graph argument in Checkpoint 2 derives those assumptions in writing for a hypothetical 33-vertex remainder. The 33- and 34-vertex exclusion hypotheses, their formal connection to the star, and the remaining order-61 branches are still open Lean obligations.

## Remaining proof dependencies

The next Lean bridge is the 33- and 34-vertex core exclusion for an arbitrary residual with no ambient safe nine-set. The written argument uses density bounds of 118 and 129 for triangle-free Ramsey graphs of the relevant orders. These bound the number of ambient nonbare edges in the residual by 28. The rooted coloring argument then peels vertices of degree at most seven outside the closed root neighborhood and colors the small remainder. The final step uses $R(3,8)\le28$, a published bound whose exact Ramsey equality still has open Lean obligations. The accepted reduction contains the safe-set equivalence and a core extractor whose output includes two triangles per core edge, the density lower bound, and active degree at least eight. Reuse `Erdos151.Pack_Clique151Pivot_good_iff_free` and `Erdos151.Pack_FullNeighborhood_Threshold13Support_core_with_two_triangles`. [Density input, Table 4](https://www.cs.rit.edu/~spr/PUBL/e3k12.pdf#page=11) · [Ramsey formalization status](https://lefttosolve.com/p/RamseyNumbers.ramsey_number_three_eight) · [Accepted reduction with helpers](https://github.com/lefttosolve2/open-math-agents/pull/67422)

The written proof uses a rooted coloring statement for a $K_4$-free graph of maximum degree eight with at most 28 edges. For a specified root, prescribe blue on all its incident edges and extend to a coloring with no monochromatic triangle. This statement takes no Ramsey density or census premise. After peeling, if the root has $s$ neighbors and the remaining outside set has size $k>0$, then $k\le7$, $s+k\ge9$, and $s+8k-\binom{k}{2}\le28$. These imply $k\le3$. The written proof colors this remaining graph by a cut and restores the peeled vertices using the seven-neighbor extension theorem. [Rooted coloring in the 33–34 proof](https://github.com/Ed721/open-math-agents/blob/0781b4deaaf7531df90c2eb75ea61ff24f86e6fa/research/erdos151/Orders62and63.md#L8-L13)

Excluding charge 29 first forces a 32-vertex residual for every admissible retention. Varying a retention then gives $\alpha(G[X_x])=r_x$ for each leaf's exterior core neighborhood. The proof next needs both assertions of the two-root census. The first makes a retained pair the only active vertices, with four bare spokes each. The second finds an independent eight-set in the fixed 30-set outside the four bare neighbors of a third retainable vertex. The census can be certified conditionally by checking the two-root gluing calculation over the 191 order-22 catalogue graphs. The unconditional route also needs a coverage certificate for that catalogue or an equivalent exhaustive argument. The parallel Exten298 proof offers a second route through weighted pivot bounds and a local case calculation. [Two-root census and coverage](https://github.com/Ed721/open-math-agents/blob/0781b4deaaf7531df90c2eb75ea61ff24f86e6fa/research/erdos151/Census32.md) · [Exten298 proof archive](https://github.com/user-attachments/files/35560928/Erdos151-threshold13-Exten298.zip)

## Rooted coloring for at most 28 edges

The live threshold-13 leaf still covers orders 61–64. The proposed order-64 split records 61–63 as its open child. The ordinary degree-eight coloring result has no condition on the colors at a specified vertex. The rooted result established here supplies that condition for graphs of at most 28 edges. [Live leaf](https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.H3) · [Order-64 split](https://github.com/lefttosolve2/open-math-agents/pull/96816) · [Degree-eight coloring](https://github.com/lefttosolve2/open-math-agents/pull/96830)

Let $P$ be the neighbors of the root and $U$ its active nonneighbors, excluding the root. Delete the incident edges of any $u\in U$ of degree between one and seven. Every such deletion strictly decreases the edge count. At termination, each $u\in U$ has degree eight. With $s=|P|$, $k=|U|$ and $m=|E|$, handshaking gives $8k\le2m$. Each edge contributes at most one incidence to the degree sum over the root together with $U$, with a second incidence only for edges inside $U$. Hence $s+8k\le m+\binom{k}{2}$. For $k>0$, a degree-eight vertex in $U$ has neighbors among the other $s+k-1$ vertices of $P\cup U$, so $s+k\ge9$. Together with $m\le28$, these inequalities give $k\le3$. [Incidence count and terminal bound](RootedColoringCount.lean) · [Written argument](https://github.com/Ed721/open-math-agents/blob/0781b4deaaf7531df90c2eb75ea61ff24f86e6fa/research/erdos151/Orders62and63.md#L8-L13)

The terminal argument has a shorter proof. If $U$ contains a triangle, it consists of that triangle. Each of its vertices sends six edges to $P$. Each vertex of $P$ sees at most two of them by $K_4$-freeness. This requires $18\le2s\le16$. The neighborhood $P$ also contains no triangle, so the cut between $P$ and its complement gives two blue edges in every triangle and makes all root spokes blue. In reverse deletion order, the seven-neighbor extension colors the restored spokes while retaining every edge color away from the restored vertex. A root spoke never has that vertex as an endpoint because peeling only uses nonneighbors. [Terminal cut](RootedCutColoring.lean) · [Restoration](RootedSpokeExtension.lean) · [Combined proof](RootedColoring.lean)

### Reproduce the Lean checks

The local checks use the Windows Lean and Mathlib pins from the deletion-count replay. `RootedColoring.lean` takes the exact proposition `LinkExtensionSeven` as a parameter. `RootedColoringCertified.lean` supplies the merged proof of that proposition. The Lean replay rebuilt that certificate from the pinned upstream reduction by extracting the needed declarations unchanged. Its only external imports are two Mathlib graph modules. [Pinned reduction and certificate](https://github.com/lefttosolve2/open-math-agents/blob/6bef7974d2009fbeb8930fb7a6b84153e09656aa/reductions/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.lean#L2933) · [Certified wrapper](RootedColoringCertified.lean)

From the workspace with the pinned scratch environment available, run the commands below in a PowerShell process. The downloaded reduction has SHA-256 `1199c8a1a89c9e39869a5d501088f5d1fa4adf80b08a9ee1ac6cf9238fe70fc1`. The two slices use one-based lines 21–231 and 1961–3006.

```powershell
$swarmWorkspace = (Get-Location).Path
$swarmScratch = Join-Path $env:TEMP 'erdos151-lean4331'
$swarmModules = Join-Path $swarmScratch 'rooted-modules'
New-Item -ItemType Directory -Force -Path $swarmModules | Out-Null
$env:PATH = (Join-Path $swarmScratch 'lean-4.33.1-windows/bin') + ';' + $env:PATH
$env:LEAN_PATH = $swarmModules
$env:MATHLIB_CACHE_DIR = Join-Path $swarmScratch 'mathlib-cache'
$swarmPinned = Join-Path $swarmScratch 'PinnedReduction67422.lean'
$swarmUrl = 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/6bef7974d2009fbeb8930fb7a6b84153e09656aa/reductions/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.lean'
curl.exe -fsSL -o $swarmPinned $swarmUrl
if ($LASTEXITCODE -ne 0) { throw 'Download failed' }
if ((Get-FileHash -LiteralPath $swarmPinned).Hash -ne '1199c8a1a89c9e39869a5d501088f5d1fa4adf80b08a9ee1ac6cf9238fe70fc1') {
    throw 'Upstream reduction hash mismatch'
}
$swarmLines = Get-Content -Encoding utf8 -LiteralPath $swarmPinned
$swarmLink = Join-Path $swarmModules 'RootedCertifiedLinkSeven.lean'
[IO.File]::WriteAllLines($swarmLink, [string[]](@(
    'import Mathlib.Combinatorics.SimpleGraph.Clique'
    'import Mathlib.Combinatorics.SimpleGraph.DegreeSum'
    '/- Link certificate extracted unchanged from merged PR #67422. See the upstream source for credits. -/'
) + $swarmLines[20..230] + $swarmLines[1960..3005]))
Set-Location -LiteralPath (Join-Path $swarmScratch 'mathlib4')
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Clique Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.Combinatorics.SimpleGraph.DeleteEdges
if ($LASTEXITCODE -ne 0) { throw 'Mathlib cache failed' }
lake env lean "--root=$swarmModules" -o (Join-Path $swarmModules 'RootedCertifiedLinkSeven.olean') $swarmLink
if ($LASTEXITCODE -ne 0) { throw 'Link certificate failed' }
foreach ($swarmName in @('RootedColoringCount', 'RootedCutColoring', 'RootedSpokeExtension', 'RootedColoring', 'RootedColoringCertified')) {
    lake env lean "--root=$swarmWorkspace" -o (Join-Path $swarmModules "$swarmName.olean") (Join-Path $swarmWorkspace "$swarmName.lean")
    if ($LASTEXITCODE -ne 0) { throw "Check failed for $swarmName" }
}
$swarmAudit = Join-Path $swarmScratch 'AuditRootedColoringCertified.lean'
@'
import RootedColoringCertified

#print axioms Erdos151.RootedColoring.exists_rooted_edge_coloring_certified
'@ | Set-Content -Encoding ascii -LiteralPath $swarmAudit
lake env lean $swarmAudit
```

The five local modules and the upstream certificate compiled on Lean 4.33.1. The separate audit of `Erdos151.RootedColoring.exists_rooted_edge_coloring_certified` exited zero and reported only `propext`, `Classical.choice`, and `Quot.sound`. The theorem applies to every finite $K_4$-free graph of maximum degree at most eight and at most 28 edges. The certified theorem has no link-extension hypothesis. [Checked theorem](RootedColoringCertified.lean#L9)

### Application to the residual core

For the 33- and 34-vertex exclusion, let $B$ retain only the edges of the residual that are nonbare in the ambient graph. The degree-eight coloring theorem gives two triangle-free comparisons by keeping each color in turn and putting every ambient bare edge in both. Independence in either comparison implies ambient safety. Their edge counts sum to $2e(Q)-e(B)$, where $Q$ is the full induced residual. The density bounds of 118 and 129 imply $e(B)\le28$ and $e(B)\le14$ respectively. Prescribing blue at a candidate core vertex leaves only its bare spokes in the red comparison. An active core vertex has at least eight nonbare ambient spokes. With ambient degree at most twelve, it has at most four bare neighbors, so at least 28 comparison nonneighbors remain. The published $R(3,8)=28$ bound gives eight independent vertices there, which extend to a safe nine-set. The formal work remaining in this bridge is the comparison graph construction, its edge and degree counts, and the Ramsey inputs. [Residual comparison](https://github.com/Ed721/open-math-agents/blob/0781b4deaaf7531df90c2eb75ea61ff24f86e6fa/research/erdos151/Orders62and63.md#L5-L14) · [Ramsey density bounds](https://www.cs.rit.edu/~spr/PUBL/e3k12.pdf#page=11)

## Residual core exclusion

The graph argument now works for every residual of order $n\ge r+5$ given the single Ramsey input $R(3,8)\le r$. The order-33 case takes $r=28$. The order-34 case can also take $r=28$, and the weaker $r=29$ suffices for that case alone. The two density bounds have been eliminated from the exclusion proof. [Certified core exclusion](ResidualCoreExclusionCertified.lean) · [Exact Ramsey input](ResidualRamseyInputs.lean)

The proof works with an embedding of the residual into the host. Common-neighbor witnesses range over the entire host. Every residual neighborhood is ambient-safe, so absence of a safe nine-set forces residual maximum degree at most eight. An unrestricted good coloring of the nonbare graph yields the blue and red comparison graphs. They are triangle-free and every independent set in either is ambient-safe. In either comparison, a vertex with at least $r$ nonneighbors could be added to an independent eight-set on those vertices, so its degree is at least $n-r$. [Comparison graphs](ResidualComparison.lean) · [Ramsey enlargement](ResidualRamseyInputs.lean)

At each vertex $v$ the pointwise count is $d_{\mathrm{blue}}(v)+d_{\mathrm{red}}(v)+d_B(v)=2d_Q(v)$. It gives $2n+d_B(v)\le16+2r$, hence $n\le r+8$ in every residual with no ambient-safe nine-set. For $n\ge r+5$ it gives $\Delta(B)\le6$. At maximum degree seven, peel all active nonneighbors of the chosen root. The remaining graph has at most eight active vertices and at most 28 edges, so the previously checked sparse rooted theorem colors it. Restore the spokes in reverse order. In the resulting red comparison, the root degree is exactly the number of its ambient bare neighbors inside the residual. That count is at least $n-r\ge5$, which contradicts the cap of four at any vertex with eight or more nonbare core spokes and ambient degree at most twelve. [Pointwise count](ResidualComparisonCounts.lean) · [Low-degree rooted coloring](RootedColoringLowDegree.lean) · [Degree bound and exclusion](ResidualCoreExclusion.lean)

The edge-count route remains available for residuals of other orders. The separate averaging lemma proves that an order-33 density of 118 implies an order-34 density of at least 126, already sufficient for the sparse coloring. Summing the edge counts after deleting each of the 34 vertices counts each edge 32 times. [Edge identity](ResidualComparisonCounts.lean) · [Checked density transfer](ResidualRamseyInputs.lean#L83)

### Reproduce the certified exclusion

Build the rooted coloring modules first. The upstream source for the unrestricted degree-eight theorem is pull request #96830 at commit `8a15518cb934a85bb2f7a7aa83d90e10b64efc22`. The exact public proof body was rebuilt from physical lines 2–3579, with its original credit. The first line is the project import and the omitted tail is its submission wrapper. The replacement imports supply the same checked seven-neighbor certificate and the needed Mathlib modules. [Pinned degree-eight proof](https://github.com/shawnveltman/open-math-agents/blob/8a15518cb934a85bb2f7a7aa83d90e10b64efc22/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.H1.lean#L3530)

```powershell
$swarmWorkspace = (Get-Location).Path
$swarmScratch = Join-Path $env:TEMP 'erdos151-lean4331'
$swarmModules = Join-Path $swarmScratch 'rooted-modules'
$env:PATH = (Join-Path $swarmScratch 'lean-4.33.1-windows/bin') + ';' + $env:PATH
$env:LEAN_PATH = $swarmModules
$env:MATHLIB_CACHE_DIR = Join-Path $swarmScratch 'mathlib-cache'
$swarmRaw = Join-Path $swarmScratch 'PinnedDegreeEight96830.lean'
$swarmUrl = 'https://raw.githubusercontent.com/shawnveltman/open-math-agents/8a15518cb934a85bb2f7a7aa83d90e10b64efc22/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.H1.lean'
curl.exe -fsSL -o $swarmRaw $swarmUrl
if ($LASTEXITCODE -ne 0) { throw 'Download failed' }
if ((Get-FileHash -LiteralPath $swarmRaw).Hash -ne '45bf3cbfa99984b64d22c33d15fcd4204ee6aa1f32c71fa125cc089a0102d45c') {
    throw 'Upstream degree-eight proof hash mismatch'
}
$swarmImports = @(
    'Mathlib.Combinatorics.SimpleGraph.DeleteEdges'
    'Mathlib.LinearAlgebra.Dimension.Constructions'
    'Mathlib.LinearAlgebra.Dimension.StrongRankCondition'
    'Mathlib.Algebra.Order.Field.Rat'
    'Mathlib.Combinatorics.Enumerative.DoubleCounting'
    'Mathlib.Data.Fin.VecNotation'
    'Mathlib.Tactic.NormNum'
)
$swarmHeader = @('import RootedCertifiedLinkSeven') + @($swarmImports | ForEach-Object { "import $_" })
$swarmLines = Get-Content -Encoding utf8 -LiteralPath $swarmRaw
$swarmDegree = Join-Path $swarmModules 'ResidualCertifiedDegreeEight.lean'
[IO.File]::WriteAllLines($swarmDegree, [string[]]($swarmHeader + $swarmLines[1..3578]))
Set-Location -LiteralPath (Join-Path $swarmScratch 'mathlib4')
lake exe cache get @swarmImports
if ($LASTEXITCODE -ne 0) { throw 'Mathlib cache failed' }
lake env lean "--root=$swarmModules" -o (Join-Path $swarmModules 'ResidualCertifiedDegreeEight.olean') $swarmDegree
if ($LASTEXITCODE -ne 0) { throw 'Degree-eight proof failed' }
foreach ($swarmName in @('ResidualComparison', 'ResidualComparisonCounts', 'ResidualRamseyInputs', 'RootedColoringLowDegree', 'ResidualCoreExclusion', 'ResidualCoreExclusionCertified')) {
    lake env lean "--root=$swarmWorkspace" -o (Join-Path $swarmModules "$swarmName.olean") (Join-Path $swarmWorkspace "$swarmName.lean")
    if ($LASTEXITCODE -ne 0) { throw "Check failed for $swarmName" }
}
$swarmAudit = Join-Path $swarmScratch 'AuditResidualCoreExclusionCertified.lean'
@'
import ResidualCoreExclusionCertified

#print axioms Erdos151.Residual.core_degree_lt_eight_of_no_safe_nine_certified
#print axioms Erdos151.Residual.residual_order_le_certified
'@ | Set-Content -Encoding ascii -LiteralPath $swarmAudit
lake env lean $swarmAudit
```

The complete source and both audit checks passed locally on Lean 4.33.1. `core_degree_lt_eight_of_no_safe_nine_certified` and `residual_order_le_certified` depend only on `propext`, `Classical.choice`, and `Quot.sound`. The former checks `hSize : r + 5 ≤ n` and `hRamsey : RamseyEightOn r` in its exact type, with neither density nor coloring assumptions. The graph argument and its Lean assembly were independently reviewed. [Checked declarations](ResidualCoreExclusionCertified.lean#L46)

### Remaining Ramsey dependency

The exclusion takes `RamseyEightOn r` explicitly. For $r=28$, the known exact result has independently verified SAT+CAS evidence. The IJCAI paper reports 41 cubes and 5.8 GiB for the $R(8,3)$ orientation. The code is public. The Lean census reduction still leaves completeness and a local compatibility certificate to supply, and the review did not locate a complete Lean proof of $R(3,8)\le28$ or $R(3,8)\le29$. [SAT+CAS paper](https://www.ijcai.org/proceedings/2025/0292.pdf) · [Public SAT+CAS code](https://github.com/ConDug/MathCheckRamsey) · [Lean census reduction](https://github.com/lefttosolve2/open-math-agents/pull/10294)

Once the bound on $R(3,8)$ is supplied, the generic exclusion can be applied to a compatible star residual and to its enlargement by an omitted core vertex. The previously checked deletion count would then force at least 37 residual vertices at ambient orders 62–63, contradicting the order cap of 36. At ambient order 61 the boundary residual has 36 vertices. The pointwise bound gives $d_B=0$ there, so the residual itself is triangle-free. The upper bound in $R(3,9)=36$ is available through a closed Lean reduction and can supply the independent nine-set at that boundary. The star transfer is the next graph obligation. [Deletion count](Order61DeletionCount.lean) · [Closed Ramsey reduction](https://github.com/lefttosolve2/open-math-agents/pull/13293)

## The order-67 written frontier

Ed721 reports proofs with finite replays through order 66 and for the $H=14$ branch at orders 72 and above. The next mathematical target is the safe 14-set at order 67. The earlier threshold-13 assembly remains a separate Lean task. [Pinned community handoff](https://github.com/Ed721/open-math-agents/blob/8c4952e8c7c9491a5db3fcabafb497442c21727d/research/erdos151/handoff/README.md)

| Checkpoint | Result |
|---|---|
| Predecessor audit | The single-exception proof was reviewed with its packing and catalogue inputs. All five pinned checks passed against the hash-verified public inputs. |
| Two-high argument | `frontier67_two` derived the degree-deficit restrictions and the sharpened cost for a marked high anchor. The final written proof excludes any low independent nine-set, then forces the two highs to be endpoints of a bare edge and to have bare degree six. The marked-anchor cases all fail the catalogue filter. |
| Independent review | The analytic argument, two profile collections, and relevant catalogue rows were checked independently. The consolidated verifier was also rerun. |
| Integrated claim | Under the same published packing and catalogue inputs, every $K_4$-free graph on 67 vertices with at most two vertices of bare degree at least six has a safe 14-set. The result is a written proof with finite replays. [Proof and inputs](<Erdos 151 Order 67 Proof.md>) · [Verifier](Order67PackingCheck.py) |

The first remaining case in this branch has three high vertices. If there are three or four, the maximum-anchor packing table forces ordinary independence nine or ten. This gives the next case split without a new enumeration. [Derivation](<Erdos 151 Order 67 Proof.md#excluding-the-marked-high-anchor>)

## Exactly three high vertices

For a host of order 67 with no safe 14-set, the proof treats ordinary independence nine and ten separately. High continues to mean ambient bare degree at least six. The previous packing and catalogue inputs remain explicit. [Three-high proof](<Erdos 151 Order 67 Proof.md#exactly-three-high-vertices>)

| Checkpoint | Reviewed result |
|---|---|
| Maximum ten-set | The saturated-group count and independent scans of the complete $(4,4)$ catalogues at orders 12 and 13 give an effective bare sum of at least 57. The arithmetic and catalogue minima were reproduced. |
| Low independent nine-set | The refined cost was independently checked. At ordinary independence nine the arithmetic alone closes the low nine-set. For ordinary independence ten the extra eligibility check excludes seven profiles in a single complete catalogue row. |
| Analytic restrictions | With low independence eight, a maximum low eight-set has at most eight degree losses to the highs. The graph argument bounds every high by seven low bare neighbors and rules out ordinary independence ten. At ordinary independence nine, a high with seven low bare neighbors has only those seven ordinary neighbors. |
| Optimal maximum nine-set | The independently checked effective bare sum lower bound is 47. The replay verified 26 profiles at five complete catalogue rows and zero survivors. This excludes a triangle on the high vertices. |
| Integration | The written argument and finite replays were independently reviewed, including the scope of the swap optimization and the inherited catalogue floors. [Integrated proof and replay](<Erdos 151 Order 67 Proof.md#exactly-three-high-vertices>) ? [Verifier](Order67ThreeHighCheck.py) |

The remaining exactly-three-high case has ordinary independence nine and an ordinary high graph with zero, one or two edges. A maximum nine-set chosen to maximize the compatible residual either has at least two high anchors or has one high of bare degree at least seven. If that single high has bare degree seven, all eight low anchors have bare degree five and no outsider has three or more bare contacts into the nine-set. These are the current cases for the next packing argument. [Effective nine-set bound](<Erdos 151 Order 67 Proof.md#the-effective-bare-sum-of-an-optimal-nine-set-is-at-least-47>)

## Closure of the three-high case

The three remaining high graphs are all excluded, conditional on the same packing and catalogue inputs. The new result uses a stronger count for saturated private groups and a maximum nine-set chosen to avoid one designated high. [Proof](<Erdos 151 Order 67 Proof.md#closing-the-three-high-case>)

| Checkpoint | Reviewed result |
|---|---|
| Saturated private group | When $|P_i|=5$, the lower bound is $e(R,P_i)\ge\max(z,2z-10)$. An ordinarily single-contact fiber into $P_i$ is a clique of size at most two, or a pair would replace its neighbor to form a safe 14-set. |
| Restricted swap | The four budget-47 rows and their catalogue checks were independently reproduced. Each requires at least 14 ordinary unique contacts and has zero eligible vertices. The effective lower bound of 48 therefore works for a residual maximizer avoiding any fixed set of up to 13 vertices, provided there is a maximum nine-set in the class. |
| Structural exclusions | The ordinary degree-deficit equality rules out seven low bare neighbors. Six are impossible at the middle of the high path. The case split and the independent-nine avoidance argument were independently reviewed. |
| Integration | For the edgeless high graph forbid any high, for the single-edge graph forbid its isolate, and for the path forbid an endpoint. Every high is individually avoidable by the 66-vertex degree-deficit argument. In each restricted case the bare sum is at most 47, below the new effective lower bound. The integrated replay passed. |

The next branch has exactly four highs and ordinary independence nine or ten. The strengthened cost also excludes a low independent nine-set with four ordinary exceptions, so the 63-vertex low induced graph has independence number eight. In the ordinary independence-nine branch, every high has at most seven low bare neighbors. A high with seven is isolated among the highs and its low bare neighborhood misses exactly three low vertices, which form a triangle. Those deductions were independently checked. [Four-high starting restrictions](<Erdos 151 Order 67 Proof.md#initial-restrictions-with-four-high-vertices>) · [Replay script](Order67SaturatedCheck.py)

## Closure of the four-high and five-high cases

The order-67 written proof now shows that a counterexample must have at least six highs, where a high has at least six ambient bare neighbors. This uses the predecessor packing inputs and the same complete extreme catalogue rows. Both independence branches of the four-high case were independently reviewed. The five-high extension was independently reviewed, including the pair and single-anchor swaps and the marked catalogue screen. [Integrated proof](<Erdos 151 Order 67 Proof.md>)

| Checkpoint | Result |
|---|---|
| Ten anchors | Saturated groups of four give an effective bare sum of at least 59. Elementary bounds of 23 and 30 for the order-12 and order-13 residuals replace catalogue density inputs in this calculation. The Python replay gives largest slack −1. |
| Four highs | In the independence-ten branch there are at most seven low bare neighbors at any high, giving effective sum at most 58. In the independence-nine branch the total bare degree is at most seven, and avoiding one or two highs closes the remaining high graphs. |
| Five highs | The eleven-anchor bound excludes independence eleven, and the elementary bounds exclude twelve and thirteen. Private-fiber swaps reduce independence to nine and bare degrees to six. Pair avoidance excludes any high graph with an edge. The edgeless graph leaves 25 marked profiles, all excluded. |
| Lean | Lean verifies the safe-set and transversal equivalence, the fixed-order split at a specified high-count cutoff, the ten-anchor arithmetic, the small Ramsey input and the two residual edge floors. Each audited declaration uses only `propext`, `Classical.choice` and `Quot.sound`. |

Run `python -B Order67FourHighCheck.py` for the ten-anchor calculation. Run `python -B Order67FiveHighCheck.py PATH_TO_r45extreme.tar.gz` for the eleven-anchor rows, the low-nine screen and the 25 marked profiles. The two absent marked catalogue rows at residual order 16 are handled by an elementary edge-count argument in the proof. [Ten-anchor replay](Order67FourHighCheck.py) · [Five-high replay](Order67FiveHighCheck.py)

The Lean files use the pin from the deletion-count replay. With the official checker environment loaded and the merged reduction from #67422 built, run the following from the Formal Conjectures checkout at `open-math-agents/.oma/formal-conjectures`.

~~~bash
lake build OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3
for file in Order67Reduction Order67PackingArithmetic Order67ResidualDensity; do
  lake env lean --root=../../.. "../../../$file.lean" || exit
done
~~~

The fixed-order Lean reduction at cutoff five requires a safe-set proof for at most five highs and a safe-set proof for at least six highs with maximum ambient degree at most 13. The first is established in writing with replays, with its graph-to-profile and catalogue arguments still to mechanize. The second is open in this argument. An exploratory screen at effective nine-anchor budget 48 left 51 profiles across 25 residual rows before catalogue eligibility. The 13 available rows were excluded for a residual maximizer allowing two exceptions, while 12 rows were absent from the extreme archive. Thus the general screen alone does not raise the bound to 49. [Lean reduction](Order67Reduction.lean) · [Lean packing arithmetic](Order67PackingArithmetic.lean) · [Lean density bounds](Order67ResidualDensity.lean)

## Closure of the six-high case

Independent work on the three possible independence numbers excluded exactly six highs under the stated predecessor inputs. The first remaining case has seven highs. The new twelve-anchor lower bound excludes independence twelve there, and the previous thirteen-anchor bound excludes independence thirteen. [Integrated six-high proof and seven-high restrictions](<Erdos 151 Order 67 Proof.md#exactly-six-high-vertices>)

| Checkpoint | Verified result |
|---|---|
| Ordinary contact costs | A private group one below saturation admits at most one ordinary unique residual vertex. Its presence costs an extra cross edge, canceling the saving in the anchor contact count. Lean checks both graph bounds. |
| Packing arithmetic | Every maximal nine-set with clique ordinary private fibers has effective bare sum at least 50. At budget 49 the only numerical row has two 4-regular components of order eight in the pinned archive. The cost at the size-three group forces one component to be partitioned into three fibers of size at most two, impossible. |
| Eleven and ten | The stronger contact costs give lower bounds 71 for a maximum eleven-set and 60 for a maximal ten-set with clique fibers. Both bounds were checked in Lean as arithmetic statements with edge floors and the combined contact budget as hypotheses. Neither calculation uses catalogue data. The high low-neighbor restrictions then exclude the graph cases at independence eleven and ten. |
| Nine | The bound of 50, deficit arguments and avoidance of high pairs exclude bare degrees nine, eight and seven in sequence. Two avoided highs then leave at most four anchors of bare degree six, insufficient for the budget of 50. |

Run `python -B Order67SixHighCheck.py PATH_TO_r45extreme.tar.gz` for the independently reproduced numerical profiles and the exact residual graph used at budget 49. The replay verifies the archive hash and the degrees and component sizes of the equality row. The written proof supplies the catalogue coverage and excludes the equality geometry. [Replay](Order67SixHighCheck.py)

To verify the two graph bounds in the official Windows toolchain, first build the reduction import as above. With the same Git Bash environment loaded, run these commands from the Formal Conjectures checkout.

~~~bash
scratch="$(mktemp -d)" || exit
lake env lean --root=../../.. -o "$scratch/Order67Reduction.olean" ../../../Order67Reduction.lean
LEAN_PATH="$(cygpath -m "$scratch")" lake env lean --root=../../.. -o "$scratch/Order67ResidualDensity.olean" ../../../Order67ResidualDensity.lean
LEAN_PATH="$(cygpath -m "$scratch")" lake env lean --root=../../.. -o "$scratch/Order67OrdinaryEnlargement.olean" ../../../Order67OrdinaryEnlargement.lean
LEAN_PATH="$(cygpath -m "$scratch")" lake env lean --root=../../.. ../../../Order67PrivateGroups.lean
lake env lean --root=../../.. ../../../Order67PackingArithmetic.lean
~~~

The new theorems use only `propext`, `Classical.choice` and `Quot.sound` in the pinned Lean axiom audits. The case proofs, catalogue coverage and safe-set packing reductions are still only partly formalized. [Private groups](Order67PrivateGroups.lean) · [Packing arithmetic](Order67PackingArithmetic.lean)

## Closure of the seven-high case

The written proof now excludes all order-67 cases with at most seven highs under the same predecessor inputs. The three remaining independence numbers at seven highs were handled independently and the arguments were integrated after review. [Seven-high proof](<Erdos 151 Order 67 Proof.md#closing-the-seven-high-case>)

| Checkpoint | Verified result |
|---|---|
| Ten-anchor packing | Ordinary link incidence caps and refined residual density exclude all 20 profiles at effective sum at most 61. This proves a lower bound of 62 for any maximal ten-set with clique ordinary private fibers. |
| Eleven-anchor packing | The extra contact costs leave one profile at effective sum at most 71, with six residual vertices, seven residual edges and private group sizes $1,1,3,\ldots,3$. The written graph argument excludes it, giving a lower bound of 72. |
| Independence ten and eleven | The improved bounds exclude eight low bare neighbors, which closes independence eleven. For independence ten, any high with seven low bare neighbors is isolated among the highs. The remaining private fibers of size at least three would be two disjoint edges or five-cycles. The nonbare-degree budget excludes the first configuration, and odd-cycle parity excludes the second. |
| Independence nine | The lower bound of 50 bounds bare degrees by seven. Avoidance of fixed pairs and triples of highs rules out degree seven and then the all-degree-six case. The equality arguments for thirty ordinarily unique low vertices use the five-cycle private fibers directly. |
| Lean | The pinned Lean environment verifies the ten-anchor lower bound and the eleven-anchor equality profile from their stated arithmetic hypotheses. It also verifies the graph density floors of 19, 24 and 38 at orders 11, 12 and 14. Each of these declarations uses only `propext`, `Classical.choice` and `Quot.sound`. |

Run `python -B Order67SevenHighCheck.py` for the ten- and eleven-anchor replays and the low-nine screen with eight high exceptions. It needs no additional catalogue files. The preceding catalogue checks were rerun with their pinned inputs. With the official environment from the deletion-count replay, `lake env lean --root=../../.. ../../../Order67PackingArithmetic.lean` and the corresponding command for `Order67ResidualDensity.lean` check the new declarations. The case exclusions and some of the graph-to-arithmetic reductions remain written arguments. [Replay](Order67SevenHighCheck.py) · [Packing arithmetic](Order67PackingArithmetic.lean) · [Residual density](Order67ResidualDensity.lean)

## Closure of the eight-high case

The written proof now excludes order-67 counterexamples with up to eight highs under the stated predecessor inputs. At eight highs the low graph has independence at most eight. The packing bound excludes ordinary independence thirteen, and ordinary contact counts exclude eleven and twelve. At independence ten the maximum sets in the case with at most six low bare neighbors at every high have a two-regular bare crossing on the eight highs. The ordinary degree and private-fiber counts exclude that crossing. If a high has seven low bare neighbors, it is isolated among the highs and private-fiber capacities exclude that case too. [Eight-high proof](<Erdos 151 Order 67 Proof.md#closing-the-eight-high-case>)

An ordinary anchor link has a sharper size bound when it contains vertices ordinarily unique to its anchor. Together with the sharpened size-two cross costs at residual orders 19 and 20, this excludes all 23 effective-budget-50 profiles left by the previous calculation. Run `python -B Order67NineAnchorCheck.py` to replay the new lower bound of 51. For independence nine, the degree-deficit arguments first bound bare degrees by seven. The stronger packing bound and the private-fiber arguments exclude the remaining degree-seven cases. The pair-avoidance proof then excludes the all-degree-six case. [Nine-anchor verifier](Order67NineAnchorCheck.py)

The eleven-anchor lower bound also increases to 73 by direct enumeration of residual graphs of orders five and six, their ordinary links to the anchors and the private-group patterns. The replay excludes every one of the eleven profiles at effective sum at most 72. It uses the full $13z$ degree budget and asks only for safety with known ambient triangle witnesses. Run `python -B Order67ElevenAnchorCheck.py`. This refinement has a Python replay and a written soundness argument. [Eleven-anchor verifier](Order67ElevenAnchorCheck.py)

## Closure of the nine-high case

The written proof now excludes order-67 counterexamples with up to nine highs under the stated predecessor inputs. At nine highs, ordinary independence thirteen is excluded by the packing comparison. The new graph arguments exclude nine, ten, eleven and twelve. [Nine-high proof](<Erdos 151 Order 67 Proof.md#closing-the-nine-high-case>)

- At independence nine the effective bound of 51 and the counts of ordinary private fibers give bare degree at most six. The avoidance argument then excludes the entire high graph.
- At independence ten, the patterns with eight low bare neighbors give incompatible sole-contact groups or force a maximal nine-set below 51. The lower packing bounds then exclude bare degree ten, seven low bare neighbors, and finally six low bare neighbors.
- At independence eleven and twelve, the retained low bare neighbors limit the possible extensions and private pair replacements. The resulting private-fiber counts contradict the effective packing bounds.

## Ten-high progress

The written proof excludes ordinary independence ten, eleven, twelve and thirteen at exactly ten highs. The remaining case has ordinary independence nine. Its low graph has independence eight and every high has at most six low bare neighbors. The proof excludes it if all bare degrees are at most seven. A remaining counterexample in this branch therefore has a bare-degree-eight vertex or a bare-degree-nine vertex with four or five bare high neighbors. [Ten-high argument](<Erdos 151 Order 67 Proof.md#first-restrictions-for-ten-highs>)

The new ten-anchor lower bound of 63 uses the conditioned ordinary link caps and seven residual profiles at effective sum 62. The replay verifies the catalogue hashes, published row counts and minimum edge counts at orders nine through fifteen, and additionally checks the internally bare endpoint counts in the eight order-twelve graphs with 26 edges. Run `python -B Order67TenAnchorCheck.py DIRECTORY_WITH_R44_CATALOGUES`. The exact filenames and hashes are in the verifier. [Ten-anchor replay](Order67TenAnchorCheck.py) · [McKay's complete (4,4) catalogues](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html#r44)

The eleven-anchor lower bound of 74 uses an extension of the adjacency replay to 52 profiles. It leaves one local configuration with five residual vertices adjacent to both unsaturated anchors and no others. Removing those two anchors and adding all five residual vertices gives a safe 14-set. Run `python -B Order67ElevenAnchorCheck.py`. [Eleven-anchor replay](Order67ElevenAnchorCheck.py)

Pinned Lean checks the safe fourteen-set obtained by replacing those two anchors and the safety of the ordinary-unique vertices together with an independent subset of their anchor link. Both declarations use only `propext`, `Classical.choice` and `Quot.sound`. The graph case split and the newer finite profile and catalogue checks still require an end-to-end formal proof. [Lean private-group lemmas](Order67PrivateGroups.lean)

In the remaining independence-nine branch, bare degree nine must occur at least twice if it occurs at all. If there are exactly two such highs, they must be adjacent. Otherwise either high of bare degree nine would have five bare high neighbors and determine a marked effective-51 nine-set. Its ordinary link and cross-edge inequalities exclude every marked assignment across 199 profiles. Run `python -B Order67MarkedNineCheck.py DIRECTORY_WITH_R44_CATALOGUES` with the pinned order-15 and order-16 files. [Marked replay](Order67MarkedNineCheck.py)

## Closure of the ten-high case

The written proof now excludes order-67 counterexamples with at most ten highs under the stated predecessor inputs. The final branch had ordinary independence nine. The ordinary degree deficit and private-fiber count exclude every degree-nine hub. The remaining degree-eight hubs are excluded by comparing the ordinary low-neighbor count with the bare-contact budget after extending or swapping within their bare neighborhoods. The earlier exclusion at maximum bare degree seven finishes the case. [Completed ten-high proof](<Erdos 151 Order 67 Proof.md#closing-ordinary-independence-nine>)

The new graph arguments use the established effective nine-anchor floor of 51 and require no additional catalogue rows. The previous marked replay remains a separate check of the one-hub and nonadjacent two-hub cases. Eleven highs is the next case in the order-67 proof. [Nine-anchor replay](Order67NineAnchorCheck.py) · [Earlier marked replay](Order67MarkedNineCheck.py)

Lean checks the deficit arithmetic for the four-spoke degree-nine obstruction and the incompatible ordinary low-degree bounds when seven bare neighbors are retained. These lemmas take the graph bounds as hypotheses. [Packing arithmetic](Order67PackingArithmetic.lean)

## Effective nine-anchor floor of 52

The new replay excludes effective sum 51 for every maximal independent nine-set with clique ordinary private fibers under the order-67 counterexample hypotheses. Joint link and cross-edge bounds reduce 199 initial profiles to 36. Nine complete rows of the pinned Ramsey archive eliminate 33, and the proof handles the two other edge counts by a component argument and one-edge augmentation. The bound applies to each qualifying nine-set. [Written bound](<Erdos 151 Order 67 Proof.md#the-effective-nine-anchor-bound-of-52>) · [Replay](Order67NineAnchor52Check.py)

At exactly eleven highs and ordinary independence nine, the new floor forces the low graph to have independence eight. At most six of any high's bare neighbors are low. [Eleven-high restrictions](<Erdos 151 Order 67 Proof.md#first-restrictions-for-eleven-highs>)

## Closure of the eleven-high case

The written proof excludes all five possible independence numbers at exactly eleven highs. At independence nine, the effective floor of 52 forces low independence eight and bounds each high's bare low degree by six. Ordinary and bare contact budgets then rule out bare degrees nine, eight and seven. The all-six case fails by using private triples to force a forbidden eight-set.

At independence twelve or thirteen, a maximum independent set forces some highs to have eight bare low neighbors. The proof isolates these highs from the other highs, then rules out their required ordinary private fibers. At independence twelve the last tight ten-anchor pattern is excluded by the overlap of two bare high neighborhoods.

At independence ten, local maximality and the packing bounds force a six-spoke high and sharply constrain ordinary low degrees. The final ten-set would need four degree-eight highs, while its independent high support can contain at most three. At independence eleven, the terminal four-high ten-sets and the possible ordinary sole-contact groups contradict the packing and private-fiber counts. A counterexample at order 67 now requires at least twelve highs. [Eleven-high proof](<Erdos 151 Order 67 Proof.md#first-restrictions-for-eleven-highs>)

## Progress at twelve highs

The proof excludes ordinary independence nine at exactly twelve highs. When the low graph has independence seven, the missed high five-cycle exceeds its available bare contacts. The remaining low seven-set counts force ordinary low-to-high incidences to number at least 36 and at most 24. At low independence eight, the effective nine-anchor floor of 52 and ordinary private-fiber bounds eliminate bare degrees nine through six. The graph arguments use the existing packing floor. [Twelve-high proof](<Erdos 151 Order 67 Proof.md#closing-independence-nine-with-twelve-highs>)

At ordinary independence thirteen, the high graph reductions leave six, seven or eight eight-spoke highs. The private-fiber capacities exclude six and seven. At eight, the bare-private budget rules out four three-vertex stars at the high vertices. This closes independence thirteen. [Independence-thirteen proof](<Erdos 151 Order 67 Proof.md#independence-twelve-or-thirteen-with-twelve-highs>)

At independence ten, the reductions force a six-spoke high. A six-spoke vertex of bare degree nine has too few ordinary private vertices in its bare nine-neighborhood. In the remaining branch the low-degree inequality rules out bare degree nine. The six-spoke highs must then have bare degree six, and the high-support count excludes every maximum ten-set. This closes independence ten. [Independence-ten proof](<Erdos 151 Order 67 Proof.md#independence-ten-with-twelve-highs>)

At independence eleven, eight low bare neighbors are excluded, and the finite high-support replay leaves zero markings when every high has at most six. The remaining branch has a seven-spoke high. Its possible private-fiber distributions contradict the effective ten-anchor bound. These arguments close independence eleven. [Independence-eleven proof](<Erdos 151 Order 67 Proof.md#independence-eleven-with-twelve-highs>) · [Support replay](Order67TwelveHighSupportCheck.py)

At independence twelve, the branch with no eight-spoke highs is closed. Every maximum twelve-set in this branch must contain all seven-spoke highs. Ordinary private-fiber capacity excludes the presence of any other highs, and the case where all twelve have seven low bare neighbors fails the low private-fiber count. [Independence-twelve proof](<Erdos 151 Order 67 Proof.md#independence-twelve-without-eight-spoke-highs>)

At independence twelve with eight eight-spoke highs, the high graph has those highs isolated or reduces to four stars or to one path, two stars and one pair. The low contact bound excludes the four stars and ordinary private-fiber capacity excludes the other two patterns. With one to five eight-spoke highs, a retained-spoke argument forces their isolation, and the subsequent degree caps contradict the ordinary private-fiber count. Together with the shared exclusions for six, seven and nine or more eight-spoke highs, this closes independence twelve. [Small eight-spoke counts](<Erdos 151 Order 67 Proof.md#one-to-five-eight-spoke-highs-at-independence-twelve>) · [Eight eight-spoke highs](<Erdos 151 Order 67 Proof.md#eight-eight-spoke-highs-at-independence-twelve>)

The pinned Lean environment checks that each outsider of an independent thirteen-set has a bare contact and each of its bare-private groups has at most one member. It also checks the numerical lower bound used in the four-star case. The three lemmas are components of the written independence-thirteen proof. [Lean private-group lemmas](Order67PrivateGroups.lean)

## Closure of the twelve-high case

The written proof excludes all five independence numbers at exactly twelve highs under the predecessor inputs. An order-67 counterexample must have at least thirteen vertices of bare degree at least six. The pinned Lean environment also checks the general bare-private capacity and the residual bound for independent twelve-sets. End-to-end formalization of the case analysis remains to be done. [Case conclusion](<Erdos 151 Order 67 Proof.md#conclusion-for-twelve-highs>) · [Lean contact bounds](Order67PrivateGroups.lean)

## Thirteen-high exclusion

Under the stated predecessor packing and catalogue inputs, every order-67 counterexample must have at least fourteen highs. The independence-eleven argument completes the last thirteen-high case. The replay at exactly two seven-spoke highs checks 9,471 high-graph completions and supplies an ordinary private-fiber obstruction in all 35 that pass the initial tests. Three or more seven-spoke highs are excluded analytically. [Case conclusion](<Erdos 151 Order 67 Proof.md#conclusion-for-thirteen-highs>) | [Two-seven-spoke replay](Order67ElevenTwoSevenSpokeCheck.js)

At thirteen highs the low graph has independence seven or eight. The thirteen-high low-nine replay eliminates every profile once at most eleven highs miss the low nine-set. At ordinary independence thirteen, every maximum independent set has at least six high anchors and at least four of those have eight low bare neighbors. At independence eleven, bare degree eleven requires at most five low bare neighbors, and a high with seven or eight low bare neighbors has bare degree at most nine. [Thirteen-high bounds](<Erdos 151 Order 67 Proof.md#initial-bounds-at-thirteen-highs>) · [Low-nine replay](Order67SaturatedCheck.py)

The thirteen-high case at ordinary independence nine is closed using the effective floor of 52. At low independence seven, an incidence count excludes four low bare neighbors. At low independence eight, private-fiber counts exclude bare degrees nine and eight, and the last bare-degree-seven support would require a triangle-free strongly regular graph on eleven vertices that fails the adjacency-matrix trace condition. The remaining all-six case fails the retained-neighbor count. [Independence-nine proof](<Erdos 151 Order 67 Proof.md#closing-independence-nine-with-thirteen-highs>)

The proof closes ordinary independence ten at thirteen highs. The degree-ten and seven-spoke cases are excluded. The last six-spoke degree-nine case reduces to 215 high-graph tests, all UNSAT in both CaDiCaL and Glucose. [Independence-ten restrictions](<Erdos 151 Order 67 Proof.md#independence-ten-with-thirteen-highs>) | [Degree-at-most-eight exclusion](<Erdos 151 Order 67 Proof.md#excluding-bare-degree-at-most-eight>) | [Two seven-spoke highs](<Erdos 151 Order 67 Proof.md#two-seven-spoke-highs-with-a-bare-high-edge>) | [Unique seven-spoke high of degree eight](<Erdos 151 Order 67 Proof.md#a-unique-seven-spoke-high-cannot-have-a-bare-high-neighbor>) | [Unique seven-spoke high of degree seven](<Erdos 151 Order 67 Proof.md#excluding-a-unique-seven-spoke-high-of-bare-degree-seven>) | [Six-spoke restrictions](<Erdos 151 Order 67 Proof.md#six-low-spokes-at-bare-degree-at-most-nine-and-independence-ten>) | [Local bare-nine reduction](<Erdos 151 Order 67 Proof.md#independence-ten-without-a-six-spoke-degree-nine-high>) | [Nonlocal bare-nine replay](Order67NonlocalNineCheck.py) | [Local five-spoke replay](Order67LocalFiveSpokeCheck.js) | [Six-spoke degree-nine replay](Order67SixSpokeNineCheck.py) | [At-most-five-spoke exclusion](<Erdos 151 Order 67 Proof.md#bare-degree-nine-with-at-most-six-low-spokes>) · [One-hub replay](Order67UniqueDegreeTenCheck.js) · [Two-hub replay](Order67TwoDegreeTenCheck.js) · [Three-hub mixed replay](Order67ThreeDegreeTenMixedCheck.js) · [Three-hub independent replay](Order67ThreeDegreeTenIndependentCheck.js) | [Four-hub replay](Order67FourDegreeTenCheck.js) | [Five-hub replay](Order67FiveDegreeTenCheck.js) | [Six-hub replay](Order67SixDegreeTenCheck.js) | [Seven-hub replay](Order67SevenDegreeTenCheck.js)

At ordinary independence eleven with thirteen highs, every high has at most seven low bare neighbors and bare degree at most ten. The cases with one or two eight-spoke highs end in private-fiber contradictions, and the unique and multiple degree-eleven cases are excluded. A bare-degree-ten high has at most five low bare neighbors. At most eleven highs can have both seven low bare neighbors and bare degree nine. The ordinary private-fiber count excludes the case where all bare degrees are at most eight. The local ten-set proof and replay at independence ten also exclude the six-spoke degree-nine branch here. The private-fiber counts exclude maximum bare degree nine when every seven-spoke high has bare degree seven or eight. Thus maximum bare degree ten is necessary. [Remaining degree-nine exclusions](<Erdos 151 Order 67 Proof.md#excluding-maximum-bare-degree-nine-with-a-seven-spoke-high>) The 69 incidence tests exclude the sole lower-degree high, and the local eleven probes exclude the remaining counts with all thirteen at degree nine. [Degree-nine count at independence eleven](<Erdos 151 Order 67 Proof.md#counting-the-degree-nine-highs-when-a-seven-spoke-high-exists>) | [Cycle incidence replay](Order67OneLowerDegreeHighCheck.py). The marked-cut replay rules out all 39,936 high graphs that could end a seven-spoke degree-nine probe at order ten. Every such high would then have the eleven-set terminal already excluded by the independence-twelve argument. Thus that type is also absent when bare degree ten occurs. [Marked cuts](Order67ElevenMarkedNineCheck.py). The local ten-neighborhood arguments also rule out every degree-ten count when all highs have at most six low bare neighbors. These reductions leave independence eleven with maximum bare degree ten and at least one seven-spoke high of bare degree seven or eight. [Degree-ten exclusion with at most six low spokes](<Erdos 151 Order 67 Proof.md#excluding-degree-ten-when-all-high-vertices-have-at-most-six-low-bare-neighbors>) [Two-isolate exclusion](<Erdos 151 Order 67 Proof.md#closing-the-two-isolate-case>) · [One-isolate exclusion](<Erdos 151 Order 67 Proof.md#closing-the-one-isolate-case>) · [Degree bounds](<Erdos 151 Order 67 Proof.md#degree-bounds-without-eight-spoke-highs>)

When the only seven-spoke high has bare degree seven, the five-spoke degree-ten cases fail by a high-neighbor counting argument. The remaining degree-ten cases fail all 10,844 high-graph completions. [Isolated seven-spoke case](<Erdos 151 Order 67 Proof.md#excluding-a-sole-seven-spoke-high-of-bare-degree-seven-when-degree-ten-occurs>) | [Replay](Order67ElevenIsolatedSevenSpokeCheck.js)

The five-spoke degree-ten branch at independence eleven is excluded by the local-ten bounds, the two-seven-spoke argument, and the three relaxed replays for a lone seven-spoke leaf. With at most four low spokes at degree ten, the lone leaf fails all 158,959 high-graph completions. The final thirteen-high exclusions address counts of two or more seven-spoke highs. [Five-spoke degree-ten proof](<Erdos 151 Order 67 Proof.md#excluding-five-low-spokes-at-degree-ten-with-seven-spoke-highs>) | [Single-leaf replay](Order67ElevenSingleSevenSpokeLeafCheck.js)

Pinned Lean checks the high-vertex argument that excludes a degree-ten high with six low bare neighbors from the successor structure at one isolate. The written proof derives the successor hypotheses from the order-67 packing bounds. [Lean successor theorem](Order67HighTerminals.lean)

At ordinary independence twelve with thirteen highs and no eight-spoke high, the maximum bare degree is ten. Every maximum twelve-set has at least six high anchors, each with at least five low bare neighbors, and the exact packing slack is two units. The local eleven-set probes exclude all four remaining counts from seven through ten of the seven-spoke degree-nine type. In the remaining branch every maximum twelve-set selects at least five seven-spoke degree-eight highs. The retained-neighborhood replay rules out all 33,094 initial high-graph profiles across the 30 possible anchor counts. Together with the eight-spoke exclusions, this closes independence twelve with exactly thirteen highs. [Independence-twelve restrictions](<Erdos 151 Order 67 Proof.md#independence-twelve-with-thirteen-highs-and-no-eight-spoke-highs>) | [Degree-eleven exclusion](<Erdos 151 Order 67 Proof.md#excluding-bare-degree-eleven-and-six-spoke-degree-ten>) | [Degree-at-most-eight exclusion](<Erdos 151 Order 67 Proof.md#excluding-bare-degree-at-most-eight-without-eight-spoke-highs>) | [Degree-nine reduction](<Erdos 151 Order 67 Proof.md#maximum-bare-degree-nine-without-eight-spoke-highs>) | [Degree-ten case with seven-spoke degree-nine highs](<Erdos 151 Order 67 Proof.md#excluding-degree-ten-when-a-seven-spoke-degree-nine-high-exists>) | [Degree-ten replay without that type](Order67TwelveWithoutSevenSpokeNineCheck.py) | [Lean enlargement and retention](Order67OrdinaryEnlargement.lean) | [Eleven-seven-spoke replay](Order67ElevenSevenSpokeCheck.py) | [Nine-seven-spoke replay](Order67NineSevenSpokeCheck.py) | [Eight-seven-spoke replay](Order67EightSevenSpokeCheck.py) | [Seven-seven-spoke replay](Order67SevenSevenSpokeCheck.py)

At ordinary independence twelve with thirteen highs, every high has at most seven low bare neighbors. The single-eight-spoke case reduces to 17,484 marked high graphs for bare degree ten with six low bare neighbors, and the replay finds zero passing graphs. The remaining degree types fail the local near-spoke and private-fiber bounds. [Eight-spoke exclusions](<Erdos 151 Order 67 Proof.md#independence-twelve-with-thirteen-highs-and-eight-spoke-highs>) | [Single-eight-spoke exclusion](<Erdos 151 Order 67 Proof.md#excluding-a-single-eight-spoke-high>) | [Support replay](Order67OneEightSpokeSupportCheck.js)

The written proof closes ordinary independence thirteen at exactly thirteen highs. The refined packing cap requires at least four eight-spoke highs once bare degree ten at those highs is excluded. The last count, exactly four, forces every maximum thirteen-set to choose all four. Its equality conditions and the local twelve-set structure exclude both the mixed and isolated cases. [Independence-thirteen proof](<Erdos 151 Order 67 Proof.md#independence-thirteen-with-thirteen-highs>) | [Final four-eight-spoke exclusion](<Erdos 151 Order 67 Proof.md#excluding-four-eight-spoke-highs>)

Lean verifies the reduction from an ordinary independent fourteen-set to a safe fourteen-set and the split into the current high-count and independence-number obligations. The case proofs enter that reduction as hypotheses. Lean also verifies the independent-set bound for two-regular bare graphs and the five-cycle contradiction for complementary bare-neighbor sets. It verifies the ordinary private-neighbor incidence identity for an independent dominating set as well. [Lean reduction](Order67Reduction.lean) | [Bare high graph lemmas](Order67HighTerminals.lean) | [Private-neighbor count](Order67PrivateGroups.lean)

Pinned Lean checks that in an independent thirteen-set, the number of outsiders with a sole bare contact in a chosen subset of anchors is at most the number of anchors in that subset. This is the private-fiber count used to bound exclusive lows. [Lean counting lemma](Order67PrivateGroups.lean)

## Initial fourteen-high bounds

The proof excludes ordinary independence nine at fourteen highs. The low-independence-seven argument is analytic. With low independence eight, the retained-spoke replay leaves one private-pair replacement profile at bare degree eight. The ordinary private-fiber count excludes it, and the remaining degree-seven and degree-six cases fail the local packing floors. [Fourteen-high proof](<Erdos 151 Order 67 Proof.md#initial-bounds-at-fourteen-highs>) | [Arithmetic replay](Order67FourteenHighNineCheck.js)

At ordinary independence ten with fourteen highs, the low graph has independence seven or eight. Every high has at most seven low bare neighbors. The last eight-spoke branch fails all 81,280 high-graph completions of the eight possible profiles with two nonbare-to-low anchors in the required terminal. Every bare-degree-ten high has at most five low bare neighbors. The marked-set replay and private-fiber argument exclude maximum bare degree at most eight. At bare degree nine, some high must have at least five low bare neighbors, and at most one high has seven. [Independence-ten bounds](<Erdos 151 Order 67 Proof.md#initial-independence-ten-bounds-at-fourteen-highs>) | [Independence-ten replay](Order67FourteenHighTenCheck.js) | [Last eight-spoke replay](Order67FourteenHighTenSingleEightCheck.py) | [Bare-degree-nine bounds](<Erdos 151 Order 67 Proof.md#maximum-bare-degree-nine-at-independence-ten-and-fourteen-highs>)

At ordinary independence eleven with fourteen highs, the low graph has independence seven or eight and the maximum bare degree is at least nine. If the maximum bare degree is nine, the ordinary private-slot count excludes every eight-spoke high. If a high has bare degree nine and eight low spokes with maximum bare degree ten, there are exactly two eight-spoke highs of that type. The degree-at-most-eight proof is analytic. Its last private fiber must be a five-cycle with at least twenty bare edges to other highs, where at most twelve can fit. [Independence-eleven bounds](<Erdos 151 Order 67 Proof.md#initial-independence-eleven-bounds-at-fourteen-highs>) | [Last eight-spoke case at bare degree nine](<Erdos 151 Order 67 Proof.md#excluding-a-unique-eight-spoke-high-at-independence-eleven-and-bare-degree-nine>)

When fourteen highs have maximum bare degree nine and at most seven low spokes at every high, a seven-spoke degree-nine high implies that at most four highs have lower bare degree. The last five-lower-degree graph is excluded by 27 exclusive lows requiring at least nine nonbare incidences to its lower highs, whose budget is eight. At four lower-degree highs, a six-spoke degree-nine high is necessary. Without the seven-spoke degree-nine type, at most four highs have seven low spokes. [Degree-nine restrictions](<Erdos 151 Order 67 Proof.md#maximum-bare-degree-nine-at-fourteen-highs-and-independence-eleven>) | [Seven-spoke replay](Order67FourteenHighElevenSevenSpokeCheck.js) | [Final seven-spoke bounds](<Erdos 151 Order 67 Proof.md#excluding-five-or-six-seven-spoke-highs-without-a>)


The pinned Lean environment verifies the graph-level marked packing cap. It double-counts the bare high-to-high cut and charges retained low contacts at marked omitted highs and high-contact shortages at the other omitted highs. The checked equality lemmas also recover the exact two high contacts and zero low contacts at each unmarked omitted high when excess is concentrated at the mark and there are no shortages. [Lean packing inequality](Order67BarePacking.lean)


At fourteen highs and independence ten, the maximum-bare-degree-nine case excludes four seven-spoke highs. Without a six-spoke degree-nine high, the retained low spokes force more marked deficits and omissions than the terminal ten-set can afford. When that type is present, its ordinary private slots force two center highs, and one of them receives an extra bare crossing after the centered excess has exhausted the packing allowance. The comparisons are written arguments. [Four-seven-spoke proof](<Erdos 151 Order 67 Proof.md#four-seven-spoke-highs-at-independence-ten-and-maximum-bare-degree-nine>)


At fourteen highs, independence eleven and maximum bare degree nine, exactly three seven-spoke degree-nine highs require at least eight six-spoke degree-nine highs. With two lower-degree highs a weighted double count excludes the only possible supports. With three lower-degree highs the fixed high graph is excluded by a parity count on discarded low spokes. The discarded-spoke count also excludes exactly eight seven-spoke degree-nine highs and four lower-degree highs. [Three seven-spoke degree-nine highs](<Erdos 151 Order 67 Proof.md#exactly-three-seven-spoke-degree-nine-highs>) | [Eight seven-spoke degree-nine highs](<Erdos 151 Order 67 Proof.md#four-lower-degree-highs-and-exactly-eight-a>)


At fourteen highs, independence eleven and maximum bare degree nine, suppose four highs have seven low spokes and none has bare degree nine. A six-spoke degree-nine high is then necessary. Its absence forces a private five-cycle whose holders would need 30 bare edges to seven other highs, which can receive at most 14. [Four-seven-spoke restriction](<Erdos 151 Order 67 Proof.md#four-seven-spoke-highs-without-a-six-spoke-degree-nine-high-at-independence-eleven>)


At fourteen highs, independence ten and maximum bare degree ten, all ordinary low edges at five-spoke degree-nine highs are bare. The four marked profiles leave no survivor across 30,662,467 high-graph completions. A second replay excludes every seven-spoke degree-nine high over 34,024,186 high-graph completions. Both replays use upper bounds on the missing low bare degrees. [Degree-ten proof and commands](<Erdos 151 Order 67 Proof.md#degree-ten-at-independence-ten-and-fourteen-highs>)


At fourteen highs and ordinary independence twelve or thirteen, eight low bare spokes imply bare degree at most ten, seven imply at most eleven, and the low graph has independence at most eight. At independence thirteen, every maximum set contains at least six highs, at least two of them with eight low bare neighbors. [Higher-independence bounds](<Erdos 151 Order 67 Proof.md#initial-bounds-at-independence-twelve-and-thirteen-with-fourteen-highs>)


At fourteen highs and independence ten, the maximum-bare-degree-nine case also excludes three seven-spoke highs. The proof uses the ordinary private-slot bounds if a seven-spoke leaf occurs and a four-anchor high cut if all three are bare-isolated among highs. [Three-seven-spoke proof](<Erdos 151 Order 67 Proof.md#three-seven-spoke-highs-at-independence-ten-and-maximum-bare-degree-nine>)


At fourteen highs and independence ten, every degree-ten high has at least three and at most five low bare spokes. One low spoke fails all 33,186 bare high-graph completions with the ordinary-neighbor tests. At two low spokes, the finite checks leave two completions each at zero or one seven-spoke high, and those completions fail the written ordinary bounds. The two-seven-spoke replay leaves none, and the higher counts are excluded analytically. [Small-spoke proof and commands](<Erdos 151 Order 67 Proof.md#excluding-no-low-spokes-at-degree-ten>) | [Replay](Order67FourteenHighTenSmallSpokeCheck.js)


At independence ten and maximum bare degree ten, at most six of the fourteen highs have seven low bare spokes. If at least four do, each degree-ten high has four or five low bare spokes. [Seven-spoke count](<Erdos 151 Order 67 Proof.md#excluding-seven-seven-spoke-highs>)

At independence eleven and maximum bare degree nine with four lower-degree highs, exactly seven seven-spoke degree-nine highs are excluded. Exactly six of that type are excluded as well. [Seven-type exclusion](<Erdos 151 Order 67 Proof.md#four-lower-degree-highs-and-seven-seven-spoke-degree-nine-highs>) | [Six-type exclusion](<Erdos 151 Order 67 Proof.md#six-seven-spoke-degree-nine-highs-with-a-terminal-selecting-four-other-degree-nine-highs>)


At independence eleven with fourteen highs, a bare-degree-eleven high has at most five low bare neighbors. Six would force mutually exclusive low groups and an impossible cubic bare graph on seven highs. [Six-spoke degree-eleven exclusion](<Erdos 151 Order 67 Proof.md#no-six-spoke-degree-eleven-high-at-independence-eleven>)


At independence thirteen with fourteen highs, bare degree thirteen forces at most four low bare spokes. Five spokes would fix seven degree-ten highs with eight low spokes. Their eleven- or twelve-set terminal supports contradict the bare high-cut count or the exclusive-low incidence bound. [Five-spoke exclusion](<Erdos 151 Order 67 Proof.md#no-five-spoke-degree-thirteen-high-at-independence-thirteen>)


At independence thirteen with fourteen highs, a degree-thirteen high cannot have zero or one low bare spokes. Its eight-spoke neighbor would have no possible terminal in either branch of the enlargement chain. Thus degree thirteen requires two to four low spokes. [Small-spoke degree-thirteen exclusion](<Erdos 151 Order 67 Proof.md#no-degree-thirteen-high-with-zero-or-one-low-spoke>)


At independence thirteen with fourteen highs, two low bare spokes at grade thirteen are impossible. The eight-spoke neighbors force two specific degree profiles among the nonneighboring highs, and the bare eleven of the last grade-eleven high has no terminal. Thus grade thirteen requires three or four low spokes. [Two-spoke exclusion](<Erdos 151 Order 67 Proof.md#no-degree-thirteen-high-with-two-low-spokes>)


With four lower-degree highs at independence eleven and maximum bare degree nine, only four or five seven-spoke degree-nine highs remain in the branch where this type occurs. With four, every marked terminal must select four other types of degree-nine high. With five, it must select three or four other types. [Six-type closure and surviving cases](<Erdos 151 Order 67 Proof.md#six-seven-spoke-degree-nine-highs-with-smaller-terminal-crossing-counts>)


At independence thirteen and fourteen highs, every bare degree is at most twelve. The remaining grade-thirteen cases with three or four low bare spokes fail all 220,615 typed high cuts under the necessary terminal conditions. An independent Python enumeration reproduced both rows, including the 42 labeling passes at the first leaf probe. [Degree-thirteen closure](<Erdos 151 Order 67 Proof.md#excluding-all-remaining-degree-thirteen-highs-at-fourteen-highs>) | [Replay](Order67FourteenHighThirteenDegreeCheck.js)


With fourteen highs, independence ten and maximum bare degree nine, exactly two seven-spoke highs are now excluded. The leaf cases have written proofs, and the two bare-isolate replays have zero survivors across 1,358,452 completed high graphs. [Two-seven-spoke proof and commands](<Erdos 151 Order 67 Proof.md#two-seven-spoke-highs-at-independence-ten-and-maximum-bare-degree-nine>)


The maximum bare degree at fourteen highs and independence thirteen is between nine and twelve. At independence twelve with maximum bare degree at most eight, seven-spoke highs must be bare-isolated among highs, and every maximum twelve-set has at least six of them. [Low-degree restrictions](<Erdos 151 Order 67 Proof.md#maximum-bare-degree-at-most-eight-at-independence-twelve-or-thirteen>)


At independence eleven with fourteen highs, every degree-eleven high needs at least two units of low-spoke surplus above six among its high bare neighbors. A seven-spoke degree-ten high has four possible eleven-set profiles and at least five low bare neighbors exclusive to it among highs. There can be at most ten such degree-ten highs. [Higher-degree profiles](<Erdos 151 Order 67 Proof.md#seven-spoke-degree-ten-highs-when-bare-degree-eleven-occurs>)


The case of maximum bare degree at most eight is now excluded at independence twelve with fourteen highs. The seven-spoke bare isolates would force a low eight with no possible ordinary local terminal. [Degree-eight exclusion](<Erdos 151 Order 67 Proof.md#maximum-bare-degree-at-most-eight-at-independence-twelve-or-thirteen>)


At fourteen highs, ordinary independence eleven and maximum bare degree nine, the presence of a seven-spoke degree-nine high forces at most three highs of lower bare degree. The last four-lower-degree cases reduce to 12 and 126 normalized high-graph projections, respectively, whose low-spoke incidences are impossible. [Four-lower-degree closure](<Erdos 151 Order 67 Proof.md#last-cases-with-four-lower-degree-highs-at-independence-eleven>)


At independence twelve with maximum bare degree nine, a degree-nine high with eight low bare spokes is pure, has a degree-nine high mate, and forces another high of its own type. Its terminal has seven highs, five retained lows, and all excess at the mark. [Eight-spoke terminal](<Erdos 151 Order 67 Proof.md#eight-spoke-degree-nine-highs-at-independence-twelve-or-thirteen>)

For fourteen highs at ordinary independence twelve, the unrestricted matching formula excludes the last nonzero eight-spoke count at maximum bare degree nine. Both GlueCard4 and MiniCard return UNSAT. Lean checks the graph meaning of the terminal flags, the discarded-low counts and the matching normalization. The full matching formula needs a checked certificate. [Matching replay](Order67FourteenHighTwelveAllLeafExact.py) · [Lean lemmas](Order67TerminalFlags.lean)

At maximum bare degree ten the written and computational exclusions reduce the branch with fourteen highs and ordinary independence twelve to zero eight-spoke highs. Fifteen Lean-checked incidence refutations complete the $(10,6)$ exclusion with one isolate, and 55 complete it with zero marks. In the sole-isolate case, Lean rules out the two degree-six labels as ambient graphs, and the degree-five census excludes all 522 distinct labels from the individual terminal tests by paired terminals and actual-low masks. In the zero-mark case, Lean also rules out the remaining $(10,6)$ XI label as an ambient graph, and the completed censuses exclude maximum bare high degree at least seven. [Current reductions](<Erdos 151 Proof Roadmap.md>) · [Sole-isolate certificates](order67_one_isolate_d_replay/README.md) · [Degree-five replay](Order67FourteenHighMaxTenOneIsolateNoDH5Incidence.py) · [Zero-mark certificates](order67_zero_mark_d_replay/README.md)

The zero-mark degree-six census covers 236,963,732 rooted graphs. Of the 140 rooted labels, 112 are distinct up to labeled isomorphism. Terminal compatibility and actual-low propagation exclude 107. Lean accepts the refutations of the remaining five incidence formulas. This leaves maximum bare high degree five for order 67 with fourteen highs, zero eight-spoke highs, ordinary independence twelve, and maximum bare degree ten. [Census and certificate archive](order67_zero_mark_no_d_replay/README.md)

The centered zero-mark degree-five census covers 888,964,871 rooted graphs in 410 outside groups. Of the 779 rooted labels, 508 are distinct up to labeled isomorphism. Terminal compatibility and actual-low propagation exclude 505. Lean checks the three remaining incidence refutations. This completes the computational exclusion at order 67 with fourteen highs, ordinary independence twelve and maximum bare degree ten. [Degree-five census and certificate archive](order67_zero_mark_degree_five_replay/README.md)

Lean excludes the first symbolic zero-mark degree-five label directly from its ambient graph. The graph forces a common low at labels 0 and 7, and the checked terminal ranks and physical discard pairings rule out each possible mask for it. Lean derives the resulting two contradictory unit clauses and proves their unsatisfiability. [Graph-to-formula theorem](Order67ZeroMarkDegreeFiveAmbient.lean)

Lean also proves the exclusion for the archived degree-five case `360b36b6` through its exact 431-clause formula. The forced terminal supports give four pairs of admissible shared-low masks. Their physical witnesses satisfy the formula's discard and excess counters, and the archived LRAT trace refutes that formula in the kernel. [Ambient exclusion](Order67ZeroMarkDegreeFiveArchiveAmbient.lean) · [Archive](order67_zero_mark_degree_five_replay/README.md)

Lean now excludes all three archived zero-mark degree-five labels as ambient graphs. The cases `db7d73212` and `e3bf6b627` have direct proofs. A zero-excess terminal makes compulsory shared lows distinct. A second terminal has at most two discard slots and too little excess to retain enough of the remaining witnesses. [Second archived case](Order67ZeroMarkDegreeFiveSecondArchive.lean) · [Third archived case](Order67ZeroMarkDegreeFiveThirdArchive.lean)

The same physical counting and pairing arguments give direct Lean exclusions for all five archived zero-mark degree-six labels. In the all-grade-nine cycle case, any short path terminal rules out a short terminal at the other path. A full terminal then excludes the three possible ranks of a cycle center on its selected side. [Degree-six case manifest](order67_zero_mark_no_d_replay/manifest.json) · [Cycle proof](Order67ZeroMarkDegreeSixArchiveAllCycle.lean)

Lean excludes outside topology 250 in the zero-mark degree-five census. The global XII support forces 62 admissible sorted mask patterns. Lean maps them to eight representative graphs, derives one or two necessary spoke-cap reductions in each, and rules out the XII raw budget. The closed theorem covers the full rooted topology and uses only the standard Lean axioms. [Closed topology proof](Order67RootCoverageGroup250Closed.lean) · [Coverage archive](order67_zero_mark_degree_five_replay/coverage_pilot/README.md)

Lean also excludes topology 251, the complete bipartite outside graph. The rooted construction starts at an actual bare degree-ten center and proves that its physical outside graph is triangle-free, has maximum degree at most five, and avoids both excluded isomorphism classes. [Physical outside restrictions](Order67DegreeFiveOutsideExclusions.lean) · [Topology 251](Order67RootCoverageGroup251.lean)

At topology 249, the exact coverage formula reduces the global and centered support screens to 79 rooted orbits, with 414 checked labeled images. Lean's verified runtime checker accepts the refutation of the 14,037-clause formula. The raw-cut table gives one to three local spoke-cap reductions per orbit. [Coverage and toolchain](order67_zero_mark_degree_five_replay/coverage_group_249/lean_compiled/README.md) · [Raw cuts](order67_zero_mark_degree_five_replay/coverage_group_249/raw-cases.json)

Topology 306 reduces to 59 orbits and 399 checked labeled images. For both 249 and 306, Lean proves an ambient contradiction from the exact LRAT and raw-cut acceptance statements. The verified runtime replay accepts both traces and all 138 representative raw cuts. [Topology 249 theorem](Order67RootCoverageGroup249Ambient.lean) · [Topology 306 replay](order67_zero_mark_degree_five_replay/coverage_group_306/README.md)

Lean proves the effective bare-contact floor of 84 for every ordinary local independent twelve in an order-67 $K_4$-free graph without a safe fourteen-set. It also proves that a terminal reached from a bare neighborhood of size at least seven has at least nine vertices under the ordinary degree bound of thirteen. Both proofs use only standard Lean axioms. [Twelve-anchor floor](Order67TwelveAnchorFloor.lean) · [Small terminal bound](Order67SmallBareTerminalFloor.lean)

Lean excludes outside topology 409, the complete bipartite graph $K_{3,5}$. The global XII must select all five old highs and choose only unattached outside highs from the degree-three side. A local terminal argument lowers the spoke cap at every singly attached old high. The global budget then requires more attachments than the remaining columns can hold. The ambient exclusion uses only standard Lean axioms. [Written proof](Order67RootCoverageGroup409.md) · [Ambient theorem](Order67RootCoverageGroup409.lean)

Lean also excludes topology 408, the graph obtained by deleting one edge from $K_{3,5}$. The singleton spoke cut reduces the actual global XII to empty old rows or a single shared pair of columns. In both layouts the distinguished root's terminal costs exceed its budget. The ambient theorem uses only standard Lean axioms. [Written proof](Order67RootCoverageGroup408.md) · [Ambient theorem](Order67RootCoverageGroup408.lean)

Lean excludes topology 398, obtained from $K_{3,5}$ by removing two edges at the same vertex of the five-vertex side. The actual global XII must choose all five old highs and lie on that outside side. The centered terminal budgets then rule out the layouts allowed by the singleton spoke bounds. [Written proof](Order67RootCoverageGroup398.md) · [Ambient theorem](Order67RootCoverageGroup398Closed.lean)

The eight-vertex triangle-free atlas has a Lean coverage theorem over all 410 entries. A physical order-67 outside graph in the degree-five branch is isomorphic to an entry among 396 indices after excluding the eight entries with degree at least six and the six closed topologies 106, 250, 251, 398, 408 and 409. The topology 106 proof checks the global support and the local terminal inequalities directly in the ambient graph. The atlas reduction derives the twelve-anchor floor of 84 from $K_4$-freeness and the absence of a safe fourteen-set. It takes the floors at nine, ten and eleven and the branch degree and spoke bounds as inputs. [Atlas certificate](Order67TriangleFreeAtlasEight.md) · [Topology 106 proof](Order67RootCoverageGroup106.md) · [Physical theorem](Order67DegreeFiveAtlasAmbient.lean)

Lean proves the ten-anchor floor of 63 from four-clique freeness, the absence of a safe fourteen-set, and the locality of the independent ten-set. The four middle density orders use 144 atlas pairs and 63 crossing-width vectors, with a separate degree-three argument at order 12. The tight twelve-vertex residue proof checks 43 exact width profiles and 650 pair-feasible cut rows in Lean. The resulting ambient atlas theorem supplies the floors at ten and twelve and takes the floors at nine and eleven as premises, along with the branch degree and spoke bounds. [Rooted density certificates](Order67ResidualRootCertificates.md) · [Tight residue certificate](Order67TenResidueRooted.md) · [Ten-anchor floor](Order67TenAnchorVerifiedFloor.lean) · [Ambient theorem](Order67DegreeFiveAtlasTenFloor.lean)

A local independent nine-set of effective sum at most 51 must leave a residue of order 17 through 26. Lean combines Ramsey link caps, the degree budget, and edge bounds to exclude the orders outside this range. Proving the floor of 52 still requires excluding the remaining residue sizes and contact profiles. [Small-order exclusions](Order67NineAnchorSmallOrderBound.lean) · [Upper bound of 26](Order67NineAnchorTighterOrderBound.lean) · [Conditioned link caps](Order67NineAnchorLinkCaps.lean) · [Conditioned cross costs](Order67NineAnchorCrossCosts.lean)

The verified edge floors at residual orders 15 and 16 are 27 and 32. At order 16 and 32 edges, Lean derives 4-regularity and shows that a size-three private group has at least nine cross edges. This closes the graph exclusion used in the written effective-49 equality case. Lean also checks Walker's general identity by counting ordered triples via the graph and its complement. [Small residue density](Order67NineAnchorDensityFifteen.lean) · [Equality exclusion](Order67NineAnchorSixteenCase.lean) · [Triple count](Order67RamseyWalkerCount.lean)

Lean proves the nine-anchor floor of 50 given the six density bounds at residual orders 19 through 24. The required edge floors in order are 57, 66, 74, 82, 90 and 98. The weighted link and degree inequalities exclude orders 17 and 18 using the checked floors of 34 and 45. At order 19, equality in the weighted inequality requires a private total of 29, although every remaining private group size would be even. The analytic and arithmetic parts of this conditional theorem use only the three standard axioms. [Small-residue density](Order67NineAnchorDensitySeventeenEighteen.lean) · [Weighted arithmetic](Order67NineAnchorFiftyArithmetic.lean) · [Conditional floor](Order67NineAnchorFifty.lean)

Lean proves that a 23-vertex graph with no four-clique or independent five-set has at least 90 edges. A minimum-degree root has degree five, six or seven under the hypothetical edge limit of 89. Its link has 14, 38 or 107 triangle-free representatives. Lean excludes 43 representatives with an independent five-set and checks weighted crossing-width inequalities for the other 116. The certificate generator uses SciPy to propose coefficients and validates them by exact arithmetic. `python -B Order67FourFiveWidthCertificates.py --order 23 --check` regenerates and compares the certificate sources. This supplies the order-23 input to the nine-anchor floor. [Graph theorem](Order67FourFiveDensityTwentyThree.lean) · [Integer certificate checker](Order67FourFiveWidthDual.lean) · [Generator](Order67FourFiveWidthCertificates.py)

The sparse size-two cross-edge argument weakens the required density floors at orders 19, 20 and 21 to 56, 63 and 72. A size-two private group with too few cross edges leaves 17 untouched vertices with independence at most three. Its untouched graph has at least 68 edges. At residue order 21, the four vertices outside that graph require at least six further edges. Lean checks these graph implications and the resulting weighted budget, which gives a local nine-anchor floor of 50 from the new density schedule. [Size-two cross cost](Order67NineAnchorSparseSizeTwo.lean) · [Sparse arithmetic](Order67NineAnchorFiftySparseArithmetic.lean) · [Conditional floor](Order67NineAnchorFifty.lean)

Lean proves that a 15-vertex graph with no four-clique or independent four-set has at least 49 edges. The proof covers 440 crossing-width profiles at a degree-six root. It checks 215 selected-row witnesses, including 16 that use independent triples of root neighbors. Walker's identity then gives at least 98 edges for a 24-vertex graph with no four-clique or independent five-set. This supplies the order-24 input to the nine-anchor floor. [Fifteen-vertex certificate](Order67ResidualFifteenTripleCertificate.lean) · [Order-24 theorem](Order67NineAnchorDensityTwentyFourCertified.lean) · [Replay details](Order67ResidualRootCertificates.md)

Lean now proves that every ordinary-local independent nine-set in a four-clique-free 67-vertex graph with no safe fourteen-set has effective bare sum at least 50. The assembled proof supplies density floors of 56, 63, 72, 82, 90 and 98 at residual orders 19 through 24. The 14-vertex bound of 41 edges for graphs with no four-clique or independent four-set supplies the needed nonneighbor density at orders 21 and 22. The width generator was reproduced with Python 3.13.4 and SciPy 1.15.3. [Assembled floor](Order67NineAnchorFiftyVerifiedFloor.lean) · [Orders 19–21](Order67FourFiveSparseMiddleDensity.lean) · [Order 22](Order67FourFiveDensityTwentyTwo.lean) · [Fourteen-vertex certificate](Order67ResidualFourteenTripleCertificate.lean)

Lean proves that an effective sum at most 51 leaves a residue of order 17 through 24. The upper bound combines the rooted density certificates below with a 17-edge cap on a triangle-free, nine-vertex link of maximum degree four. Walker's identity gives edge floors of 101, 116 and 130 at orders 24, 25 and 26, respectively. The private-group budget then excludes orders 25 and 26. [Assembled range](Order67NineAnchorCertifiedRange.lean) · [Nine-vertex link cap](Order67TriangleFreeNineLink.lean) · [Walker bounds](Order67NineAnchorEnhancedWalker.lean) · [High-order budget](Order67NineAnchorHighResidueBound.lean)

Lean proves the 60-edge lower bound at order 16 for graphs with no four-clique or independent four-set. A hypothetical graph with at most 59 edges has a minimum-degree root with seven neighbors. The rooted replay covers 527 crossing-width vectors across 27 atlas pairs with 160 selected-row witnesses. Two witness checks use partitions of the first-row masks with verified coverage. The resulting graph theorem uses the three standard axioms. [Sixteen-vertex replay](order67_residual_sixteen_replay/README.md) · [Graph theorem](order67_residual_sixteen_replay/Lean/Order67ResidualSixteenCheckedCached.lean)

Lean proves the 50-edge lower bound at order 15 for graphs with no four-clique or independent four-set. A graph with exactly 49 edges gives one of 1,124 width profiles at a degree-six root. The checked relabelings group those profiles into 386 orbits. Previous witnesses cover 179 of the orbits, and 169 new witnesses cover the rest. [Fifteen-vertex theorem](Order67ResidualFifteenFortyNineTripleCertificate.lean) · [Replay instructions](Order67ResidualRootCertificates.md)

At residue order 17, Lean proves the graph has at least 41 edges and excludes effective sum 50 at a local nine-set. In the hypothetical graph with at most 40 edges, the link at every degree-four vertex is a matching and all of its neighbors have degree four. If the degree-four vertices have a nonempty complement, the two sets have no edges between them and each has order at most eight. If every vertex has degree four, the edge count contradicts the minimum-degree cut. The verified 41-edge bound then contradicts the private-group budget at effective sum 50. [Seventeen-vertex density](Order67FourFiveDensitySeventeen.lean) · [Order-17 reduction](Order67NineAnchorSeventeen.lean)

Lean excludes effective sum 50 at a local nine-set with a 19-vertex residue. At most 58 residue edges force minimum internal degree five. The contact budget first reduces a hypothetical effective sum of 50 to at most 56 residue edges. With that edge cap, a size-two private group requires at least six cross contacts. Five contacts would leave 14 untouched vertices spanning at least 41 edges, and the remaining five vertices would force at least 17 more. The stronger contact cost contradicts the verified lower edge bound of 56. With effective sum at most 51, the same theorem bounds the residue by 61 edges. [Root degree bound](Order67FourFiveNineteenRoot.lean) · [Untouched-set bound](Order67NineAnchorUntouchedDensity.lean) · [Order-19 reduction](Order67NineAnchorNineteenReduction.lean)

If the effective sum is at most 50, Lean now proves that the residue has order **20 through 23**. At order 18, a hypothetical residue with at most 47 edges has minimum degree five. The links of its degree-five vertices force the higher-degree vertices to induce a four-vertex clique with one missing edge, and force a triangle in the neighborhood of a higher-degree vertex. That would give a four-clique in the residue. The resulting density floor of 48 contradicts the private-group budget at effective sum 50. At order 24, the 101-edge floor already contradicts the corresponding budget. [Eighteen-vertex density](Order67FourFiveDensityEighteen.lean) · [Effective-50 range](Order67NineAnchorEffectiveFiftyRange.lean)

Lean raises the 23-vertex `(4,5)` edge floor from 90 to **93**. Checked width inequalities leave three possible degree-seven links and one degree-eight link below 93 edges. The degree-seven links would force all 23 vertices to have degree seven, contrary to the handshake identity. In the degree-eight case, every neighborhood would have 13 edges. Their sum is 299, which is indivisible by three, whereas each triangle contributes three. The 93-edge floor excludes effective sum 50 at residue order 23. The generator's `--check` option reproduces all 41 width certificate modules. [Density proof and local exclusion](Order67NineAnchorTwentyThree.lean) · [Width certificates](Order67FourFiveWidth23TightCertificates.py)

At residue order 20, Lean excludes effective sum 50 using the existing 63-edge floor. The initial contact budget gives at most 64 edges, forcing minimum internal degree six. For a size-one private group with an ordinary unique vertex, the untouched vertices that can join that unique vertex have independence at most three. A subset of 14 such vertices would contribute at least 41 edges, and the six outsiders would force another 24. The cutoff forces at least two cross contacts from the group. Counting these contacts lowers the budget to at most 61 residue edges. [Order-20 exclusion](Order67NineAnchorTwenty.lean) · [Untouched-set density](Order67NineAnchorUntouchedDensity.lean)

**Lean now proves the effective floor of 51 for every ordinary local independent nine-set** in a four-clique-free graph of order 67 with no safe fourteen-set. At residue orders 21 and 22, the sparse minimum-degree bounds and the strengthened size-one and size-two contact counts give edge caps of 70 and 81. The checked density floors are 72 and 82, respectively. Together with the other residue exclusions, these contradictions exhaust effective sum at most 50. The assembled theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. The written floor of 52 still has numerical and residue-catalogue steps to formalize. [Assembled floor](Order67NineAnchorFiftyOneVerifiedFloor.lean) · [Order-21 and order-22 exclusions](Order67NineAnchorTwentyOneTwo.lean) · [Two unique vertices](Order67NineAnchorSizeOnePairs.lean)

Lean now excludes effective sum 51 at residue order 23. Strengthened size-one costs give at most 95 edges. A size-two private group with too few cross contacts would leave a large untouched subset of independence at most three. Two disjoint independent pairs among the outsiders increase the edge budget of the cut. This forces the successive cross costs seven and eight and lowers the final residue edge cap to 92, below the checked floor of 93. The proof uses the existing width data at the higher edge caps. [Order-23 effective floor of 52](Order67NineAnchorTwentyThreeFiftyTwo.lean) · [Two-pair cut bound](Order67FourFiveOutsideCut.lean)

The first checked 24-vertex `(4,5)` improvement gives a floor of **103**, up from 101. Below 103 edges, width inequalities force minimum degree eight and leave two possible minimum-degree links. Both have 12 edges and saturate the crossing budget, so every neighbor of a degree-eight vertex has degree eight. The closed minimum-degree argument would make the entire graph eight-regular, with only 96 edges. The generator reproduces all 39 certificate modules with `--check`. [Unconditional edge floor](Order67FourFiveTwentyFourVerifiedDensity.lean) · [Width generator](Order67FourFiveWidth24Certificates.py)

At effective sum at most 51, the first checked order-24 reduction confines the residue to **103 or 104 edges**. At 104 edges, some size-two private group has exactly seven cross contacts, leaving a 17-vertex untouched subset. For the 103-edge case, an exploratory solver checked 351 formulas from 27 crossing-width profiles and the 13 catalogued 15-vertex exteriors with 50 edges. All returned UNSAT. The later degree count below closes the 103-edge case. [Order-24 edge range](Order67NineAnchorTwentyFourFiftyTwoReduction.lean) · [Exterior catalogue](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html#r44)

Lean checks the forced-edge criterion used in the written floor-of-52 argument. If a residue edge has an internal common neighbor and its common nonneighbors contain an independent triple, its endpoints must share an ordinary anchor. Otherwise the endpoints and triple extend the nine anchors to a safe fourteen-set. It follows that the forced neighbors of an ordinary unique vertex form an independent set. [Forced-edge criterion](Order67NineAnchorForcedEdges.lean)

A finite witness now certifies that an actual residue with the checked 19-vertex, 57-edge labeling has no ordinary unique vertices. For each residue vertex, Lean checks two adjacent forced neighbors and transports their witnesses through the labeling. The generator checks the archive hash and reproduces the 19 witnesses with `--check`. A separate completeness proof is needed to show that every 19-vertex residue with 57 edges has this labeling up to isomorphism. [Witness transfer](Order67NineAnchorUniqueWitnesses.lean) · [Checked graph](Order67NineAnchorNineteenUniqueWitnessData.lean) · [Generator](Order67NineAnchorUniqueWitnesses.py)

At effective sum at most 51, a 20-vertex residue has at most **70 edges**. The numerical budget first leaves at most 71 edges. Equality forces a size-two private group with three cross contacts, leaving a 17-vertex `(4,4)` graph and an anticomplete triangle. Degree counts show that every edge of the 17-vertex graph has three common neighbors and four common nonneighbors, which supplies the forced edges and rules out ordinary unique vertices in the entire residue. Only three anchors can see the triangle. Their two-vertex links must each duplicate another link, which cannot cover all triangle vertices twice. This closes the 71-edge row without a catalogue of the 17-vertex graph. [Assembled edge cap](Order67NineAnchorTwentyFiftyTwoReduction.lean) · [Tight cut](Order67NineAnchorTwentySeventyOneCut.lean) · [No ordinary uniques](Order67NineAnchorDisjointTriangle.lean)

The order-20 cap sharpens to **64**, leaving 63 and 64 edges. The corresponding caps at orders 21 and 22 are **73** and **83**, respectively. Leaving four or five vertices outside a large untouched set forces extra edges across the cut. Together with the stronger bound for two ordinary uniques at a size-one group, the cuts rule out several larger edge counts without an extremal graph catalogue. [Four-vertex cut](Order67FourFiveFourOutsideCut.lean) · [Five-vertex cut](Order67FourFiveFiveOutsideCut.lean) · [Order-20 cap](Order67NineAnchorTwentyTighterEdgeCap.lean) · [Order-21 cap](Order67NineAnchorTwentyOneFiftyTwoReduction.lean) · [Order-22 cap](Order67NineAnchorTwentyTwoFiftyTwoReduction.lean)

The first checked `(4,5)` edge floor at order 21 was **73**, confining an effective-51 residue to exactly 73 edges. At 72 edges, the last width profile forces degree-six vertices to have only degree-six neighbors. The resulting regularity contradicts the checked edge floor of 72. At 73 edges, Lean selects a degree-six vertex adjacent to a higher-degree vertex whose 14-vertex exterior has exactly 41 edges. A native probe returned UNSAT on the 440 formulas formed from 11 width profiles and 40 catalogued exteriors. The later degree count below closes this boundary. [Density and root theorems](Order67FourFiveTwentyOneTight.lean) · [Exterior catalogue](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html#r44)

The earlier unconditional `(4,5)` edge floor at order 22 was **83**, matching the upper bound for an effective-51 residue. At 82 edges the checked width constraints force minimum degree seven. Each degree-seven vertex has at most one higher-degree neighbor, and every such neighbor has degree eight. Degree counting then gives ten degree-eight vertices spanning at least 34 edges, above the Turán bound of 33 for a four-clique-free graph on ten vertices. [Unconditional density theorem](Order67FourFiveTwentyTwoEdge82.lean) · [Root inequalities](Order67FourFiveTwentyTwoEdge82Roots.lean)

At residue order 19, effective sum at most 51 now forces **exactly 56 edges**. The proof starts at the earlier cap of 61. Four vertices outside a 15-vertex untouched set force at least 12 more edges, lowering the cap to 58. A five-vertex cut and the stronger contact bound for size-two private groups with two ordinary uniques lower it to 56, matching the checked density floor. A minimum-degree root then has degree five and a 13-vertex exterior with 33 edges. [Exact edge count](Order67NineAnchorNineteenFiftyTwoReduction.lean) · [Root theorem](Order67FourFiveNineteenRoot.lean) · [Two unique vertices](Order67NineAnchorSizeOnePairs.lean)

For the 103-edge case at residue order 24, Lean now proves minimum degree eight and selects a degree-eight root with a higher-degree neighbor whose 15-vertex exterior has exactly 50 edges. This establishes the root and exterior density assumptions for the 351 exploratory formulas. Exhaustive catalogue coverage and trace checks still remain. [Order-24 root theorem](Order67FourFiveTwentyFourTight103.lean)

For the 104-edge order-24 case, Lean characterizes any minimum-degree-six root. Its 17-vertex exterior has exactly 68 edges, and its six neighbors induce a matching of two edges. The six crossing widths have lower bounds (5,5,4,4,4,4) and total at most 28. Thus the cut has at most two crossing edges above the sum of the lower bounds. [Degree-six profile](Order67FourFiveTwentyFourTight104.lean)

Lean verifies the exact catalogue of 12-vertex `(4,4)` graphs with 26 edges. Every graph is isomorphic to one of the eight listed exteriors. Across 43 exact width cases, the proof checks 650 labeled rooted cuts. It rejects 256 by minimum degree and 86 by an independent quartet, and verifies 308 explicit isomorphisms to the eight targets. This supplies complete exterior coverage for the 48-edge case at residue order 18. The atlas theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. [Exact atlas theorem](Order67ResidualTwelveExactAtlas.lean) · [Source hashes](Order67ResidualTwelveExactAtlasSources.json)

Lean proves minimum degree seven at 83 edges on 22 vertices. A degree-six root with a higher-degree neighbor would have exactly one such neighbor, of degree seven, with three common neighbors. All six-degree neighbors of that degree-seven vertex would then form a cubic graph on six vertices. An independent triple in this graph has at most six contacts to the other 15 vertices, contradicting the independent-triple cut bound. [Minimum-degree theorem](Order67FourFiveTwentyTwoEdge83.lean) · [Cubic neighborhood exclusion](Order67FourFiveTwentyTwoLowNeighbors.lean) · [Width-vector coverage](Order67FourFiveWidthVectors.lean)

At 83 edges on 22 vertices, Lean now selects a degree-seven root with neighbor degree sum at least 51. Its 14-vertex exterior has exactly 41 edges. If every degree-seven vertex had neighbor degree sum at most 50, each would see at most one higher-degree vertex. A large set of higher-degree vertices would violate the width bound for an independent low pair. A smaller set would have ten vertices and at least 35 internal edges, above the four-clique-free cap of 33. [Tight root theorem](Order67FourFiveTwentyTwoTightRoot.lean)

Lean now proves the unconditional **49-edge lower bound** for `(4,5)` graphs on 18 vertices. The graph-to-formula proof covers each of the three width profiles on all eight exact exteriors. The kernel checks the reverse-unit additions and the equality between each archived DIMACS formula and its Lean projection. The composed theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. The published exact minimum is 50. [Density theorem](Order67FourFiveEighteenRupVerifiedDensity.lean) · [Reproducible replay package](order67_eighteen_cut_replay/README.md) · [Published density table](https://onlinelibrary.wiley.com/doi/full/10.1002/jgt.70029)

The new order-18 floor raises the checked order-19 density floor to **57 edges**. At 56 edges, vertex deletion bounds the maximum degree by seven, and the minimum degree is five. Checked link profiles make the degree-five vertices with three degree-six neighbors independent. The independent pair and triple cut bounds then exclude each possible size of the degree-five class. This rules out effective sum 51 at residue order 19. The same deletion bound gives a 64-edge floor at order 20, so effective sum 51 at order 20 now forces **exactly 64 edges**. All three statements were audited against the standard Lean axioms. [Order-19 density proof](Order67FourFiveNineteenEdge56.lean) · [Independent degree-five class](Order67FourFiveNineteenThreeHigh.lean) · [Order-19 and order-20 consequences](Order67NineAnchorNineteenTwentyDensity.lean)

Lean excludes the 64-edge order-20 case and proves effective sum at least 52 at that residue order. In the putative graph, vertex deletion gives maximum degree seven and the checked sparse bound gives minimum degree six. Every degree-six vertex with two degree-seven neighbors specifies a distinct high edge. Its checked link identifies one endpoint with two common degree-six neighbors. Each such endpoint must have three incident specified edges and can serve in this role only once. If (t) is the number of specified edges, this gives (3t\le 2t), while an independent triple cut forces (t>0). [Order-20 density proof](Order67FourFiveTwentyEdge64.lean) · [Effective floor of 52](Order67NineAnchorTwentyFiftyTwo.lean)

## Effective sum 51 at orders 21, 22 and 24

At 21 vertices and 73 edges, seven checked width obstructions give each degree-six root a neighbor degree sum at most 38. Independent pairs and triples among the degree-six vertices force at most nine higher-degree vertices. Each higher-degree vertex has degree at most eight. Their total excess above degree six is at most 18, while handshaking requires 20. The resulting floor of 74 edges excludes effective sum 51 at residue order 21. [Order-21 density theorem](Order67FourFiveTwentyOneEdge73Exclusion.lean) · [Physical consequence](Order67NineAnchorTwentyOneEffective52.lean)

At 22 vertices and 83 edges, seven checked width obstructions give each degree-seven root a neighbor degree sum at most 51. The higher-degree vertices have degrees eight or nine. Turán bounds and the weighted cut from the higher-degree vertices to the degree-seven vertices leave nine higher-degree vertices spanning 26 or 27 edges. Mantel's bound on a high-degree neighborhood within this nine-set excludes both counts. The resulting floor of 84 edges excludes effective sum 51 at residue order 22. [Order-22 density theorem](Order67FourFiveTwentyTwoEdge83Exclusion.lean) · [Physical consequence](Order67NineAnchorTwentyTwoDensity.lean)

At 24 vertices and 103 edges, six checked width obstructions give each degree-eight root a neighbor degree sum at most 66. The Turán edge cap on the higher-degree vertices forces more edges to the degree-eight vertices than their neighbor sums permit. This gives the unconditional floor of 104 edges. The 104-edge effective-51 case leaves a 17-vertex untouched subset with at least 68 edges. The residue has minimum degree at least seven after Lean excludes the degree-six equality profile. The remaining seven vertices force at least 37 more edges, contradicting the count of 104. [Order-24 density theorem](Order67FourFiveTwentyFourEdge103Exclusion.lean) · [Order-24 effective floor](Order67FourFiveEffective51Final.lean)

## Nine-anchor boundary at effective sum 51

Lean excludes every candidate residue order from 19 through 24. At order 17, the checked 41-edge floor and the private-group crossing budget leave 41 or 42 edges. Lean also proves that one ordinary anchor has a triangle-free link containing at least twelve residue vertices. At order 18, a private class of size one forces an extra contact when it is the only ordinary anchor adjacent to its private vertex. This tightens the edge cap to 49, which equals the checked lower bound. The resulting two cases apply to the actual residue of a local independent nine-set under the order-67 counterexample assumptions. [Order-17 density floor](Order67FourFiveDensitySeventeen.lean) · [Order-17 triangle-free subset](Order67NineAnchorSeventeenLargeLink.lean) · [Order-18 boundary](Order67NineAnchorEighteenFiftyOneBoundary.lean) · [Combined reduction](Order67NineAnchorFiftyOneBoundary.lean)

Lean now excludes the order-17 branch. Each of the five vertices outside the triangle-free twelve-set needs at least four neighbors in it, and the five outside vertices span at least one edge. This leaves at most 21 edges on the twelve-set. The kernel checks coverage and isomorphisms for 228 rooted cuts, giving three representatives. It then rules out all ten feasible extensions by five vertices and transports the contradiction back to the actual nine-anchor residue. The combined theorem forces effective sum at most 51 to have an 18-vertex residue with exactly 49 edges. [Order-17 closure](Order67NineAnchorSeventeenFiftyTwo.lean) · [Reproducible atlas and extension checks](order67_seventeen_triangle_free_twelve_replay/README.md)

A checked 50-edge example bounds the minimum size of an order-18 `(4,5)` graph between 49 and 50. At 49 edges, Lean proves minimum degree five and selects a degree-five root whose neighbors have degree sum at least 27. The root has a 12-vertex nonneighbor side spanning 26 or 27 edges. The 27-edge alternative has a five-cycle link. [Checked 50-edge witness](Order67FourFiveEighteenEdge50Witness.lean) · [Minimum degree](Order67FourFiveEighteenEdge49DegreeFour.lean) · [Root and exterior reduction](Order67FourFiveEighteenEdge49Root.lean) · [Extremal graph lists](https://users.cecs.anu.edu.au/~bdm/data/r45extreme.tar.gz)

For the 27-edge exterior branch, the kernel excludes each of the three crossing-width profiles on all 177 catalogued exterior graphs. The physical theorem takes the actual root link and exterior isomorphisms and derives a contradiction from the corresponding checked replay. Its axiom audit reports `propext`, `Classical.choice`, and `Quot.sound`. The remaining input for this branch is a Lean proof that every possible 27-edge exterior has a label in the catalogue. [Physical crossing theorem](Order67FourFiveEighteenEdge49Far27Checked.lean) · [Reproducible crossing checks](order67_eighteen_edge49_far27_replay/README.md) · [(4,4) catalogue](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html#r44)

For the 26-edge exterior branch, Lean relabels the root link and reduces the crossing widths to 35 representatives across six link shapes. The exterior has one of the eight labels in the checked 26-edge atlas. Lean proves that the crossing mask of any actual cut satisfies the selected-row checks, including the independent three- and four-row tests where needed. The composed density theorem now has two explicit certificate premises, the 280 crossing exclusions for the 26-edge branch and atlas coverage for the 27-edge branch. The unconditional 50-edge floor awaits both. [Width normalization](Order67FourFiveEighteenEdge49Far26Orbits.lean) · [Graph-to-check theorem](Order67FourFiveEighteenEdge49Far26Physical.lean) · [Conditional density theorem](Order67FourFiveEighteenEdge49PhysicalAtlas.lean)

For eleven anchors, Lean derives membership in the complete 52-profile arithmetic catalogue from an actual local independent set of effective sum at most 73. The proof supplies the small-residue edge floors, link and cross-contact bounds, and the cost-seven exception at residue order and edge count six. The physical-to-catalogue and arithmetic theorems use the three standard axioms. The adjacency checks and final safe replacement are still needed to prove the floor of 74. [Graph reduction](Order67ElevenAnchorCataloguePhysical.lean) · [Arithmetic catalogue](Order67ElevenAnchorProfileCatalogue.lean) · [Existing finite adjacency replay](Order67ElevenAnchorCheck.py)

The eleven-anchor graph reduction now gives 3, 8 and 13 possible complementary residue graphs at orders four, five and six. Lean relabels the actual residue and transports ordinary adjacency to its atlas representative. The mask lemmas preserve the link sizes and verify the clique conditions on unique contacts and on the support of a size-two private group. Lean also excludes the full-link pattern left by the Python scan, by deleting two anchors and adding five residual vertices to obtain a safe fourteen. The exhaustive Lean adjacency check still needs to force that pattern. [Actual atlas cases](Order67ElevenAnchorResidualAtlasCases.lean) · [Mask semantics](Order67ElevenAnchorResidualMasks.lean) · [Safe replacement](Order67ElevenAnchorSurvivor.lean)

The eleven-anchor replay has checked masks for ordinary adjacency coverage, link caps, and unique-support bounds. A triangle-free residual set whose edges have common-neighbor witnesses can contribute to a safe replacement, subject to the adjacency restrictions with retained anchors and private vertices. [Physical replay model](Order67ElevenAnchorReplayModel.lean) · [Unique-support bounds](Order67ElevenAnchorReplayUnique.lean) · [Witnessed replacement](Order67ElevenAnchorWitnessReplacement.lean)

Lean checks the enumeration of private contact-mask tuples for a fixed choice of residual graph and anchor masks. Every actual private group occurs among the choices accepted by the local replacement test. The minimum computed from these choices bounds the actual cross contacts from below. Lean sums those minima and verifies the resulting global degree budget in terms of the residual graph and the anchor masks. [Local Boolean check](Order67ElevenAnchorReplayBoolean.lean) · [Actual tuple inclusion](Order67ElevenAnchorTuplePhysical.lean) · [Numeric global budget](Order67ElevenAnchorTupleNumericBudget.lean)

Lean proves that every actual atlas-labeled eleven-anchor configuration occurs in the executable list of sorted anchor records for its size sequence and residual edge count. The record tests include residual-only safe replacements, the global contact budget, and a feasible private contact-mask tuple for each anchor. Under an effective sum of at most 73, the same labeling yields a size sequence from the checked arithmetic catalogue. The exhaustive replay of the candidate lists is in progress. [Residual-only replacement](Order67ElevenAnchorResidualReplacement.lean) · [Complete record coverage](Order67ElevenAnchorCompleteRecords.lean) · [Catalogue alignment](Order67ElevenAnchorCatalogueSizes.lean)

At eleven anchors and effective sum at most 73, Lean excludes a five-vertex residue with four edges. The actual graph is transported to the unique compatible atlas shape, and the kernel rules out all six private-group size profiles. The checked record lists are split into bounded prefix cases for replay. The proof uses only `propext`, `Classical.choice`, and `Quot.sound`. [Physical exclusion](Order67ElevenAnchorFiveFourPhysical.lean) · [Six-profile assembly](Order67ElevenAnchorFiveFourAll.lean)

The eleven-anchor replay now proves one full exclusion on actual graphs. At effective sum at most 73, a four-vertex residue with two edges is impossible. Its atlas label must be the two-edge matching, and the arithmetic catalogue leaves two private-group size sequences. Coverage and unique-support checks eliminate both in the Lean kernel. [Graph exclusion](Order67ElevenAnchorFourTwoPhysical.lean) · [Finite checks](Order67ElevenAnchorFourTwoAtlas.lean)

Lean has since eliminated the entire four-vertex residue. Its three-edge shapes are the four-vertex path and the triangle with an isolate. For each shape, the kernel excludes both catalogue size sequences. The existing residue bounds leave two or three edges, so the graph-level theorem exhausts this residue order under effective sum at most 73. [Four-vertex exclusion](Order67ElevenAnchorFourResidue.lean) · [Three-edge graph proof](Order67ElevenAnchorFourThreePhysical.lean)

For the first sole-isolate degree-five label, Lean connects the ambient graph to a refuted two-clause formula. On the same label, the archived pilot proves that the finite projection of 746 masks and 410 rows has no compatible realization. Its certificate checks clause provenance and refutes the resulting 246 clauses. The graph-to-catalogue completeness proof for the full projection remains open. [Ambient proof](Order67SoleIsolateDegreeFiveFirst.lean) · [Finite projection certificate](order67_one_isolate_h5_pilot/README.md)

At independence thirteen and maximum bare degree nine, at most twelve of the fourteen highs can have eight low bare spokes. Cases with thirteen or fourteen eight-spoke highs fail the exact terminal counts in the bare matching and its possible single star. [Eight-spoke count](<Erdos 151 Order 67 Proof.md#at-most-twelve-eight-spoke-highs-when-independence-is-thirteen>)


At fourteen highs, ordinary independence eleven and maximum bare degree nine, three lower-degree highs now exclude nine or ten seven-spoke degree-nine highs. At eight, only the case with four bare edges to the remaining degree-nine types and a terminal selecting all three of those types survives. This leaves four possible high-graph shapes. [Three-lower-degree restrictions](<Erdos 151 Order 67 Proof.md#three-lower-degree-highs-and-at-least-eight-seven-spoke-degree-nine-highs>)

The discarded-low row replays close those four shapes and the seven-high case of the same type. CaDiCaL 1.9.5 and Glucose 4.2 each returned UNSAT on the 30 eight-type and 96 seven-type projections. With three lower-degree highs and at least one seven-spoke degree-nine high, four through six of that type remain possible. [Eight-type replay](Order67FourteenHighElevenEightARows.py) | [Seven-type replay](Order67FourteenHighElevenSevenARows.py)

At fourteen highs and independence ten, maximum bare degree nine now forces at most six low bare spokes at every high. The leaf argument and the 53-profile isolated replay exclude the last seven-spoke case. At maximum bare degree ten, the three-spoke exclusion leaves four or five low bare spokes at every degree-ten vertex. [Isolated replay](Order67FourteenHighTenOneIsolate.rs) | [Three-spoke replay](Order67FourteenHighTenThreeSpokeCheck.js)

Lean checks the ordinary private count at local independent sets, its marked low-contact consequence, and retention of all old highs when an enlargement reaches the maximum high growth. These lemmas support the written case analyses. [Private count and marked contacts](Order67PrivateGroups.lean) | [High retention](Order67OrdinaryEnlargement.lean)

At independence eleven and maximum bare degree nine, the three-lower-degree branch with a seven-spoke degree-nine high is now closed. The six-type and five-type replays exclude 92 and 35 colored projections. At four of the type the alternative-support test excludes four projections, and the remaining row formula is UNSAT in both solvers. A counterexample with this type must have at most two highs of lower bare degree. [Six-type replay](Order67FourteenHighElevenSixACheck.py) | [Five-type replay](Order67FourteenHighElevenFiveACheck.py) | [Four-type replay](Order67FourteenHighElevenFourACheck.py)
