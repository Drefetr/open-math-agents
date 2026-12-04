# Lean-compiled coverage for outside topology 250

The Lean formula encodes the global XII and centered five-spoke grade-ten support screens. Each of its 62 blockers comes with a kernel-checked relabeling to one of eight rooted representatives. The satisfying-assignment theorem constructs a model of the exact compiled formula from two admissible supports if none of those representatives applies. [Formula and soundness](../../../Order67RootCoverageGroup250.lean)

The ambient bridge obtains the two supports from a sorted topology-250 labeling, a bare grade-ten root, and an actual independent ordinary local XII. Coverage transports the same physical XII and high set to a representative. For each of the eight representatives, local degree-nine raw budgets lower an optimistic spoke cap at one or two labels. The lowered caps violate the global XII raw budget. Lean composes sorting, coverage, and those eight exclusions in `no_ambient_of_checked_trace`. [Ambient bridge](../../../Order67RootCoverageGroup250Ambient.lean) · [Raw-budget exclusion](../../../Order67RootCoverageGroup250Refinement.lean)

The closed topology theorem uses the global support to derive a small finite partition problem. The kernel checks all 62 admitted mask patterns and applies the eight raw-budget exclusions. The complete theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. [Closed ambient proof](../../../Order67RootCoverageGroup250Closed.lean)

CaDiCaL 2.1.2 refuted the Lean-emitted formula. Lean 4.33.1 ran its verified LRAT checker directly against `formula250` and accepted the trace. `group250_represented_of_checked` composes the checker's soundness theorem with the coverage theorem. The archived trace's acceptance is a runtime check. [Exporter and checker](ExportLeanCoverage.lean)

From the repository root, put the built Mathlib dependencies on `LEAN_PATH`, then build the formula modules and replay the bundled trace. The commands below use PowerShell. The temporary directory holds the new compiled modules and regenerated files.

```powershell
$package = 'order67_zero_mark_degree_five_replay/coverage_pilot/lean_compiled'
$build = Join-Path ([IO.Path]::GetTempPath()) ([Guid]::NewGuid().ToString())
New-Item -ItemType Directory -Path $build | Out-Null
$env:LEAN_PATH = $build + [IO.Path]::PathSeparator + $env:LEAN_PATH
foreach ($module in @('Order67SequentialIds', 'Order67SequentialCNF', 'Order67SequentialBatch',
                      'Order67RootCoverageGates', 'Order67RootMaskOrbit', 'Order67RootCoverageCircuit',
                      'Order67RootCoverageGroup250')) {
    lean -j1 -o "$build/$module.olean" "$module.lean"
    if ($LASTEXITCODE -ne 0) { throw "Build failed for $module" }
}
lean -j1 --run "$package/ExportLeanCoverage.lean" export "$build/lean-coverage.cnf"
if ($LASTEXITCODE -ne 0) { throw 'Export failed' }
$expected = (Get-FileHash "$package/lean-coverage.cnf" -Algorithm SHA256).Hash
$actual = (Get-FileHash "$build/lean-coverage.cnf" -Algorithm SHA256).Hash
if ($actual -ne $expected) { throw 'DIMACS hash mismatch' }
lean -j1 --run "$package/ExportLeanCoverage.lean" check "$package/lean-coverage.lrat"
```

To generate a fresh trace, run `cadical -q --lrat "$build/lean-coverage.cnf" "$build/lean-coverage.lrat"` and give its output to the same checker. CaDiCaL returns exit code 20 for UNSAT. The DIMACS numbering reserves ID 1 so that its signed IDs translate directly back to Lean's natural-number variables. The manifest records the exact 13,695 clauses, 5,892 DIMACS IDs, generator source hashes, and trace bytes. [Manifest](manifest.json)
