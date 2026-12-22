# Rooted exclusion for the tight twelve-vertex residue

`Erdos151.Order67.twelve_residue_bare_endpoints_le_five` proves that a graph on twelve vertices with 26 edges, no four-clique, and no independent four-set has at most five vertices incident to bare edges. `twelve_residue_no_six_bare` gives the contradiction in terms of the independence bound on finite sets. Both theorems use only `propext`, `Classical.choice`, and `Quot.sound`. [Ambient theorem](Order67TenResidueRooted.lean)

## Finite search

The root has minimum degree $d\in\{3,4\}$. The neighbor graph $N$ and the complement of the graph on nonneighbors $S$ are triangle-free. The existing checked atlas supplies the side labels. For $d=3$ the nonneighbor representatives are 211, 215, and 243 of order eight, and the neighbor representatives are 0, 1, and 2 of order three. For $d=4$ the nonneighbor representatives are 40, 46, 55, 56, 57, 63, 70, 76, and 88 of order seven, and the neighbor representatives are 1 through 6 of order four. [Atlas label transfer](Order67ResidualRootAtlasLabels.lean)

Every crossing row is a bitmask over $S$. Its width is at least $d-1$ minus its degree in $N$. The sum of the widths is exactly $26-d-e(N)-e(S)$, where $e(S)$ counts edges in the actual nonneighbor graph. A nonadjacent pair of root neighbors with widths $w_i,w_j$ must satisfy $w_i+w_j\ge |S|-3$. Each row avoids all triangles in $S$. At an adjacent pair in $N$, the two masks' intersection contains no edge of $S$. At a nonadjacent pair in $N$, their union meets every nonedge of $S$. These are necessary conditions, so the enumeration can include cuts that fail other requirements of the original graph. [Exact width search](Order67TenResidueRootedSearch.lean), [physical edge budget](Order67TenResidueRootedPhysical.lean)

The degree-three cases have five exact width profiles and 136 pair-feasible completions. The degree-four cases have 38 profiles and 514 completions. The checker covers every pair-feasible row tuple with its catalogue. It then checks each listed tuple for at most five bare endpoints or for an independent quartet consisting of neighbor labels 0, 1, and 2 and nonneighbor label 0. In the independent replay, the eight tuples with at least six bare endpoints all occur at outside representative 56 and neighbor representative 2 and have that quartet. The remaining tuples have at most five endpoints. The checker counts bare endpoints by intersecting the packed adjacency masks of the two endpoints of each edge. [Catalogue coverage](Order67TenResidueRootedCaseCheck.lean), [numeric leaf](Order67TenResidueRootedLeafData.lean), [physical leaf](Order67TenResidueRootedLeaf.lean)

## Reproduction

From the repository root, run the standard-library Python generator. The default invocation verifies every checked-in row list, its exact width, and all 24 packed tables against the reconstructed data. It also independently rechecks the bare endpoints and the independent quartet. The JSON invocation emits the catalogue with deterministic keys and row order. The source is the committed triangle-free atlas certificate and the existing rooted width generator. Lean independently verifies the coverage and leaf predicates used in the theorem. Tested with Python 3.13.4 and Lean 4.33.1. [Generator](Order67TenResidueRootedCatalogue.py), [width generation](Order67ResidualRootCertificates.py), [atlas data](Order67TriangleFreeAtlasEightCertificate.json)

```powershell
python -B Order67TenResidueRootedCatalogue.py
python -B Order67TenResidueRootedCatalogue.py --emit-json
```

The atlas certificate has SHA-256 `34af8f1489e88c26150dfe9b5522899722be075e136aaaf44cd0dcbe198104c3`. The UTF-8 catalogue JSON, with its trailing newline removed, has SHA-256 `5b3834495db65026f4d58d61fd3bfa5a53190c8ae3b7131d67a26d2ad4a0836b`.

The following list is the full Lean source manifest and build order for this proof. Start with the upstream Mathlib build and repository dependencies on `LEAN_PATH`, including the existing rooted atlas, widths, pair tables, labeled physical projection, and bare-shape definitions. The additional fresh build directory comes first. The split numeric modules keep each closed reduction within the memory cap.

```powershell
$build = Join-Path ([IO.Path]::GetTempPath()) ([Guid]::NewGuid().ToString())
New-Item -ItemType Directory -Path $build | Out-Null
$env:LEAN_PATH = $build + [IO.Path]::PathSeparator + $env:LEAN_PATH
$modules = @(
  'Order67TenResidueRootedSearch',
  'Order67TenResidueRootedLeafData',
  'Order67TenResidueRootedCaseCheck',
  'Order67TenResidueRootedNumericDegreeThree',
  'Order67TenResidueRootedNumericDegreeFourBase',
  'Order67TenResidueRootedNumeric56A',
  'Order67TenResidueRootedNumeric56B',
  'Order67TenResidueRootedNumeric56C',
  'Order67TenResidueRootedNumeric56D',
  'Order67TenResidueRootedNumeric56E',
  'Order67TenResidueRootedNumeric56F',
  'Order67TenResidueRootedNumericDegreeFour',
  'Order67TenResidueRootedLeaf',
  'Order67TenResidueRootedPhysical',
  'Order67TenResidueRootedDegreeThree',
  'Order67TenResidueRootedDegreeFour',
  'Order67TenResidueRooted'
)
foreach ($module in $modules) {
  lean -j1 -M4000 -o (Join-Path $build "$module.olean") "$module.lean"
  if ($LASTEXITCODE -ne 0) { throw "Lean failed for $module" }
}
@'
import Order67TenResidueRooted

/-! Check the trust boundary of the ambient residue theorems. -/
#print axioms Erdos151.Order67.twelve_residue_bare_endpoints_le_five
#print axioms Erdos151.Order67.twelve_residue_no_six_bare
'@ | Set-Content -Encoding ascii (Join-Path $build 'Audit.lean')
lean -j1 -M4000 (Join-Path $build 'Audit.lean')
```
