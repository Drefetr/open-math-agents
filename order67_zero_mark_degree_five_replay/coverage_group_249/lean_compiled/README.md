# Lean-compiled coverage for outside topology 249

The exact Lean formula encodes the global XII and centered five-spoke grade-ten support screens for the zero-mark degree-five branch. Its 414 blockers have checked relabelings to 79 representatives. Lean also verifies that those 79 labeled graphs agree with the raw-case adjacency masks. [Formula and coverage theorem](../../../Order67RootCoverageGroup249.lean) · [Raw-case catalogue](../raw-cases.json)

Lean 4.33.1 accepted the archived binary LRAT by running its verified `Std` checker directly against `formula249`. The replay module's `group249_represented_of_checked` theorem composes checker soundness with the Lean coverage proof. The archive records a runtime check of the trace. [Exporter and checker](ExportLeanCoverage.lean) · [Manifest](manifest.json)

Run from the repository root with Lean 4.33.1 and the built Mathlib dependencies on `LEAN_PATH`. The PowerShell commands below use a temporary directory for regenerated files.

```powershell
$package = 'order67_zero_mark_degree_five_replay/coverage_group_249/lean_compiled'
$build = Join-Path ([IO.Path]::GetTempPath()) ([Guid]::NewGuid().ToString())
New-Item -ItemType Directory -Path $build | Out-Null
$env:LEAN_PATH = $build + [IO.Path]::PathSeparator + $env:LEAN_PATH

$modules = @('Order67SequentialIds', 'Order67SequentialCNF', 'Order67SequentialBatch',
             'Order67RootCoverageGates', 'Order67RootMaskOrbit', 'Order67RootCoverageCircuit',
             'Order67SoleIsolateDegreeSixRows', 'Order67RootCoverageGroup249RawData',
             'Order67RootCoverageGroup249')
foreach ($module in $modules) {
    lean -j1 -o "$build/$module.olean" "$module.lean"
    if ($LASTEXITCODE -ne 0) { throw "Build failed for $module" }
}

$manifest = Get-Content -LiteralPath "$package/manifest.json" -Raw | ConvertFrom-Json
foreach ($artifact in $manifest.artifacts.PSObject.Properties) {
    $hash = (Get-FileHash -LiteralPath "$package/$($artifact.Name)" -Algorithm SHA256).Hash
    if ($hash -ine $artifact.Value.sha256) { throw "Hash mismatch for $($artifact.Name)" }
}

lean -j1 --run "$package/ExportLeanCoverage.lean" export "$build/coverage.cnf"
if ($LASTEXITCODE -ne 0) { throw 'Export failed' }
$actual = (Get-FileHash -LiteralPath "$build/coverage.cnf" -Algorithm SHA256).Hash
if ($actual -ine $manifest.artifacts.'coverage.cnf'.sha256) { throw 'Regenerated DIMACS differs' }

lean -j1 --run "$package/ExportLeanCoverage.lean" check "$package/coverage.lrat"
if ($LASTEXITCODE -ne 0) { throw 'LRAT replay failed' }
```

CaDiCaL 2.1.2 generated the trace with `cadical -q --lrat coverage.cnf coverage.lrat` and returned exit code 20 for UNSAT. DIMACS IDs are one higher than the corresponding Lean variable numbers. The formula has 14,037 clauses and 5,892 DIMACS IDs, with ID 1 unused. [DIMACS](coverage.cnf) · [Binary LRAT](coverage.lrat)

## Compose with the ambient exclusion

Lean derives the two support witnesses from a physical outside graph, a grade-ten root, and an actual ordinary local XII. The checked coverage transports that graph to a representative. The raw cuts then lower one or more spoke caps and contradict the XII budget. The ambient theorem uses standard axioms and takes the two checker acceptances as premises. The runner accepted the archived trace and all 79 raw cuts at runtime. [Ambient theorem](../../../Order67RootCoverageGroup249Ambient.lean) · [Ambient runner](../CheckAmbientReplay.lean)

Continue the build above with the local dependencies listed in the manifest. The ambient modules also require the built project's order-67 reduction dependencies on `LEAN_PATH`.

```powershell
foreach ($module in $manifest.ambient.build_order) {
    if (!(Test-Path -LiteralPath "$build/$module.olean")) {
        lean -j1 -o "$build/$module.olean" "$module.lean"
        if ($LASTEXITCODE -ne 0) { throw "Build failed for $module" }
    }
}
lean -j1 --run "$package/../CheckAmbientReplay.lean" "$package/coverage.lrat"
if ($LASTEXITCODE -ne 0) { throw 'Ambient replay failed' }
```

Separate kernel proof stages check the raw cuts for representatives 0 and 55. Representative 55 uses the grade-ten cut. [Selected kernel replays](../kernel_raw/README.md)
