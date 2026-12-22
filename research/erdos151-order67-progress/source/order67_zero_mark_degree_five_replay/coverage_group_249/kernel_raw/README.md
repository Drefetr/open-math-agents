# Kernel replay of selected topology-249 raw cuts

The kernel checks the ordered cut sequence for representative 0 and the grade-ten cut for representative 55. Each local cut and the final global XII test have their own proof module. The composition checks that each literal profile is the result of lowering the previous cap and that the first profile is the exact archived representative. Both composition theorems use only `propext` and `Quot.sound`. [Raw cases](../raw-cases.json) · [Proof generator](GenerateProofStages.py) · [Checked cases and hashes](manifest.json)

Use Lean 4.33.1 with the built ambient replay modules on `LEAN_PATH`. From the repository root, generate and compile the modules in the emitted order. The generator also accepts other representative indices from the same raw-case table.

```powershell
$package = 'order67_zero_mark_degree_five_replay/coverage_group_249/kernel_raw'
$build = Join-Path ([IO.Path]::GetTempPath()) ([Guid]::NewGuid().ToString())
$modules = python -B "$package/GenerateProofStages.py" $build 55 0
if ($LASTEXITCODE -ne 0) { throw 'Raw-stage generation failed' }
$env:LEAN_PATH = $build + [IO.Path]::PathSeparator + $env:LEAN_PATH
foreach ($module in $modules) {
    lean -j1 -o "$build/$module.olean" "$build/$module.lean"
    if ($LASTEXITCODE -ne 0) { throw "Kernel replay failed for $module" }
}
```

The all-representative raw table and the separate coverage trace also pass the verified runtime replay. [Ambient and coverage replay](../lean_compiled/README.md#compose-with-the-ambient-exclusion)
