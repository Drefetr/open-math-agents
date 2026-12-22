#requires -Version 5.1
<#
Reproducible bootstrap/verification command for the order-67 25-high endpoint.

All generated objects, logs and extracted reductions are placed under an
external WorkRoot.  The pinned dependency manifest beside this script records
the tested Lean/Formal Conjectures/Mathlib revisions and hashes.
#>
[CmdletBinding()]
param(
    [string]$RepoRoot = '',
    [Parameter(Mandatory = $true)][string]$EnvRoot,
    [Parameter(Mandatory = $true)][string]$WorkRoot,
    [string]$Lean = '',
    [string]$Formal = '',
    [string]$Archive = '',
    [string]$Revision = '',
    [string]$Target = 'Order67G11TwentyFive',
    [int]$Jobs = 5,
    [string]$Python = 'python',
    [switch]$Sequential,
    [switch]$SkipSmoke,
    [switch]$PreflightOnly,
    [switch]$AllowLibraryHashDrift
)

$ErrorActionPreference = 'Stop'

function Require-Exists([string]$Path, [string]$Label) {
    if (-not (Test-Path -LiteralPath $Path)) { throw "Missing $Label at $Path" }
}

function Write-Step([string]$Text) {
    Write-Host "==> $Text"
}

if (-not $RepoRoot) { $RepoRoot = Join-Path $PSScriptRoot '..\..' }
$RepoRoot = (Resolve-Path -LiteralPath $RepoRoot).Path
$EnvRoot = (Resolve-Path -LiteralPath $EnvRoot).Path
$WorkRoot = [IO.Path]::GetFullPath($WorkRoot)
if ($WorkRoot.TrimEnd('\').StartsWith($RepoRoot.TrimEnd('\') + '\', [StringComparison]::OrdinalIgnoreCase)) {
    throw "WorkRoot must be outside the repository: $WorkRoot"
}
New-Item -ItemType Directory -Force -Path $WorkRoot | Out-Null

$depPath = Join-Path $PSScriptRoot 'dependency_manifest.json'
Require-Exists $depPath 'dependency manifest'
$dep = Get-Content -LiteralPath $depPath -Raw -Encoding UTF8 | ConvertFrom-Json

if (-not $Lean) { $Lean = Join-Path $EnvRoot 'toolchain\bin\lean.exe' }
if (-not $Formal) { $Formal = Join-Path $EnvRoot 'formal-conjectures' }
if (-not $Archive) { $Archive = Join-Path $RepoRoot 'Order67G11TwentyFourVerification.tar.gz' }
if (-not $Revision) { $Revision = $dep.repository.tested_source_revision }
$Lean = (Resolve-Path -LiteralPath $Lean).Path
$Formal = (Resolve-Path -LiteralPath $Formal).Path
$Archive = (Resolve-Path -LiteralPath $Archive).Path

$logs = Join-Path $WorkRoot 'logs'
$reductions = Join-Path $WorkRoot 'reductions-round17'
if ($Target -notin @('Order67G11TwentyFive', 'Order67G11Audit')) {
    throw "Unsupported -Target $Target (use Order67G11TwentyFive or Order67G11Audit)"
}
if ($Target -eq 'Order67G11Audit') { $out = Join-Path $WorkRoot 'build-audit' }
else { $out = Join-Path $WorkRoot 'build-25' }
$smokeDir = Join-Path $WorkRoot 'smoke'
$consumerDir = Join-Path $WorkRoot 'consumer'
foreach ($d in @($logs, $smokeDir, $consumerDir)) { New-Item -ItemType Directory -Force -Path $d | Out-Null }
$preflightLog = Join-Path $logs 'preflight.log'
"RepoRoot=$RepoRoot`nEnvRoot=$EnvRoot`nWorkRoot=$WorkRoot`nRevision=$Revision" | Set-Content -LiteralPath $preflightLog -Encoding UTF8

Write-Step 'Checking toolchain and dependency pins'
$leanVersionText = (& $Lean --version | Out-String).Trim()
$pythonText = (& $Python --version 2>&1 | Out-String).Trim()
$gitText = (& git --version | Out-String).Trim()
Add-Content -LiteralPath $preflightLog -Value $leanVersionText
Add-Content -LiteralPath $preflightLog -Value $pythonText
Add-Content -LiteralPath $preflightLog -Value $gitText
if ($leanVersionText -notmatch [regex]::Escape($dep.toolchain.lean_version) -or
    $leanVersionText -notmatch [regex]::Escape($dep.toolchain.lean_commit)) {
    throw "Lean version/commit differs from the pinned manifest: $leanVersionText"
}
$lakeExe = Join-Path $EnvRoot 'toolchain\bin\lake.exe'
if (Test-Path -LiteralPath $lakeExe) {
    Add-Content -LiteralPath $preflightLog -Value ((& $lakeExe --version | Out-String).Trim())
}
if ($pythonText -notmatch [regex]::Escape($dep.toolchain.python)) {
    Write-Warning "Python differs from tested pin: $pythonText (manifest: $($dep.toolchain.python))"
}
if ($gitText -notmatch [regex]::Escape($dep.toolchain.git)) {
    Write-Warning "Git differs from tested pin: $gitText (manifest: $($dep.toolchain.git))"
}

$formalRev = (& git -C $Formal rev-parse HEAD | Out-String).Trim()
if ($formalRev -ne $dep.formal_conjectures.revision) {
    throw "Formal Conjectures revision $formalRev differs from pinned $($dep.formal_conjectures.revision)"
}
Add-Content -LiteralPath $preflightLog -Value "FormalConjectures=$formalRev"
foreach ($pkg in $dep.formal_conjectures.packages.PSObject.Properties) {
    $pkgDir = Join-Path $Formal (Join-Path '.lake\packages' $pkg.Name)
    Require-Exists $pkgDir "Lake package $($pkg.Name)"
    $actual = (& git -C $pkgDir rev-parse HEAD | Out-String).Trim()
    if ($actual -ne $pkg.Value) {
        throw "Lake package $($pkg.Name) is at $actual, expected $($pkg.Value)"
    }
    Add-Content -LiteralPath $preflightLog -Value "package.$($pkg.Name)=$actual"
}

$libDirs = @((Join-Path $Formal '.lake\build\lib\lean'))
$libDirs += Get-ChildItem -LiteralPath (Join-Path $Formal '.lake\packages') -Directory |
    ForEach-Object { Join-Path $_.FullName '.lake\build\lib\lean' } |
    Where-Object { Test-Path -LiteralPath $_ }
$officialPath = Join-Path $Formal $dep.formal_conjectures.official_problem_olean.path
$mathlibPath = Join-Path $Formal $dep.formal_conjectures.mathlib_olean.path
Require-Exists $officialPath 'Formal Conjectures 151.olean'
Require-Exists $mathlibPath 'Mathlib.olean'
$officialLocations = @($libDirs | Where-Object { Test-Path -LiteralPath (Join-Path $_ 'FormalConjectures\ErdosProblems\151.olean') })
$mathlibLocations = @($libDirs | Where-Object { Test-Path -LiteralPath (Join-Path $_ 'Mathlib.olean') })
if ($officialLocations.Count -ne 1 -or $mathlibLocations.Count -ne 1) {
    throw "Ambiguous LEAN_PATH resolution: 151=$($officialLocations.Count) Mathlib=$($mathlibLocations.Count)"
}
$officialHash = (Get-FileHash -LiteralPath $officialPath -Algorithm SHA256).Hash.ToLowerInvariant()
$mathlibHash = (Get-FileHash -LiteralPath $mathlibPath -Algorithm SHA256).Hash.ToLowerInvariant()
Add-Content -LiteralPath $preflightLog -Value "151.olean=$officialHash path=$officialPath"
Add-Content -LiteralPath $preflightLog -Value "Mathlib.olean=$mathlibHash path=$mathlibPath"
if (-not $AllowLibraryHashDrift) {
    if ($officialHash -ne $dep.formal_conjectures.official_problem_olean.sha256) {
        throw "151.olean SHA-256 $officialHash differs from pinned $($dep.formal_conjectures.official_problem_olean.sha256)"
    }
    if ($mathlibHash -ne $dep.formal_conjectures.mathlib_olean.sha256) {
        throw "Mathlib.olean SHA-256 $mathlibHash differs from pinned $($dep.formal_conjectures.mathlib_olean.sha256)"
    }
}

Write-Step 'Validating and extracting archived reductions'
$extractScript = Join-Path $PSScriptRoot 'ExtractReductions.py'
& $Python -B $extractScript --archive $Archive --out $reductions --expected-sha256 $dep.archive.sha256 --replace 2>&1 |
    Tee-Object -FilePath (Join-Path $logs 'extract-reductions.log')
if ($LASTEXITCODE -ne 0) { throw 'Archive validation/extraction failed' }
$extraction = Get-Content -LiteralPath (Join-Path $reductions 'extraction.json') -Raw -Encoding UTF8 | ConvertFrom-Json
foreach ($member in $dep.archive.members.PSObject.Properties) {
    $actual = $extraction.members.PSObject.Properties[$member.Name].Value.sha256
    if ($actual -ne $member.Value) { throw "Extracted hash mismatch for $($member.Name)" }
}

Write-Step 'Recomputing frozen import snapshot counts'
$driver = Join-Path $RepoRoot 'Order67G11Rebuild.py'
foreach ($entry in @(@('Order67G11TwentyFive', 'plan-25.txt'), @('Order67G11Audit', 'plan-audit.txt'))) {
    $target = $entry[0]
    $planLog = Join-Path $logs $entry[1]
    & $Python -B $driver --revision $Revision --lean $Lean --formal $Formal --reductions $reductions --target $target --plan |
        Out-File -LiteralPath $planLog -Encoding utf8
    if ($LASTEXITCODE -ne 0) { throw "Plan failed for $target" }
    $first = Get-Content -LiteralPath $planLog -TotalCount 1
    if ($first -notmatch '(\d+) sources') { throw "Unexpected plan header for $target" }
    $count = [int]$Matches[1]
    Write-Host "    $target : $count sources"
    if ($Revision -eq $dep.repository.tested_source_revision) {
        $expected = $dep.snapshot_counts.PSObject.Properties[$target].Value.sources
        if ($count -ne [int]$expected) { throw "$target snapshot count $count differs from pinned $expected" }
    }
}

if (-not $SkipSmoke) {
    Write-Step 'Smoke-testing the official Formal Conjectures problem import'
    Copy-Item -LiteralPath (Join-Path $PSScriptRoot 'SmokeOfficialProblem.lean') -Destination (Join-Path $smokeDir 'SmokeOfficialProblem.lean') -Force
    $oldLeanPath = $env:LEAN_PATH
    try {
        $env:LEAN_PATH = $libDirs -join ';'
        $smokeLog = Join-Path $logs 'smoke-official-problem.log'
        $start = Get-Date
        Push-Location $smokeDir
        try {
            & $Lean 'SmokeOfficialProblem.lean' 2>&1 | Tee-Object -FilePath $smokeLog
            $smokeExit = $LASTEXITCODE
        } finally { Pop-Location }
        $smokeSeconds = [math]::Round(((Get-Date) - $start).TotalSeconds, 2)
        Add-Content -LiteralPath $preflightLog -Value "smoke_seconds=$smokeSeconds exit=$smokeExit"
        if ($smokeExit -ne 0) { throw 'Official problem import smoke test failed' }
        $smokeText = Get-Content -LiteralPath $smokeLog -Raw -Encoding UTF8
        if ($smokeText -notmatch 'Erdos151\.erdos_151\.variants\.cliqueFree_four') {
            throw 'Smoke log did not print the official declaration'
        }
    } finally { $env:LEAN_PATH = $oldLeanPath }
}

if ($PreflightOnly) {
    Write-Host 'Preflight complete (archive extraction, pins, snapshot plans and smoke test).'
    return
}

Write-Step "Building $Target from fresh objects"
if (Test-Path -LiteralPath $out) {
    $existing = @(Get-ChildItem -LiteralPath $out -Force)
    if ($existing.Count -gt 0 -and -not (Test-Path -LiteralPath (Join-Path $out 'manifest.json'))) {
        throw "Output directory $out is nonempty and has no manifest.json"
    }
}
$resume = Test-Path -LiteralPath (Join-Path $out 'manifest.json')
$buildLog = Join-Path $logs ("build-" + $(if ($Target -eq 'Order67G11Audit') { 'audit' } else { '25' }) + ".log")
if ($Sequential) {
    $cmdArgs = @('-B', $driver, '--revision', $Revision, '--lean', $Lean, '--formal', $Formal,
                 '--reductions', $reductions, '--target', $Target, '--out', $out)
} else {
    $cmdArgs = @('-B', (Join-Path $PSScriptRoot 'ParallelRebuild.py'), '--revision', $Revision,
                 '--lean', $Lean, '--formal', $Formal, '--reductions', $reductions,
                 '--target', $Target, '--out', $out, '--jobs', [string]$Jobs)
}
if ($resume) { $cmdArgs += '--resume' }
$buildStart = Get-Date
& $Python @cmdArgs 2>&1 | Tee-Object -FilePath $buildLog
$buildExit = $LASTEXITCODE
$buildSeconds = [math]::Round(((Get-Date) - $buildStart).TotalSeconds, 2)
Add-Content -LiteralPath $buildLog -Value "build_exit=$buildExit wall_seconds=$buildSeconds resume=$resume"
if ($buildExit -ne 0) { throw "Fresh build failed with exit code $buildExit" }

if ($Target -eq 'Order67G11Audit') {
    Write-Step 'Collecting and replaying audit evidence'
    $evidence = Join-Path $RepoRoot 'Order67G11Evidence.py'
    $archiveOut = Join-Path $WorkRoot 'Order67G11TwentyFiveVerification.tar.gz'
    & $Python -B $evidence --build $out --archive $archiveOut 2>&1 |
        Tee-Object -FilePath (Join-Path $logs 'evidence-collect.log')
    if ($LASTEXITCODE -ne 0) { throw 'Evidence collection failed' }
    & $Python -B $evidence --archive $archiveOut --replay 2>&1 |
        Tee-Object -FilePath (Join-Path $logs 'evidence-replay.log')
    if ($LASTEXITCODE -ne 0) { throw 'Evidence replay verification failed' }
} else {
    Write-Step 'Independently verifying the narrow build and endpoint log'
    $narrowOut = Join-Path $logs 'narrow-verification.json'
    & $Python -B (Join-Path $PSScriptRoot 'VerifyNarrowBuild.py') --build $out --reductions $reductions --output $narrowOut 2>&1 |
        Tee-Object -FilePath (Join-Path $logs 'narrow-verify.log')
    if ($LASTEXITCODE -ne 0) { throw 'Narrow build verification failed' }
}

Write-Step 'Compiling independent consumer and endpoint diagnostics against fresh objects'
$obj = Join-Path $out 'obj'
$consumerLeanPath = (@($obj) + $libDirs) -join ';'
$oldLeanPath = $env:LEAN_PATH
try {
    $env:LEAN_PATH = $consumerLeanPath
    Push-Location $consumerDir
    try {
        & $Lean -j1 -s65536 "--root=$PSScriptRoot" -o (Join-Path $consumerDir 'IndependentCheck.olean') (Join-Path $PSScriptRoot 'IndependentCheck.lean') 2>&1 |
            Tee-Object -FilePath (Join-Path $logs 'independent-check.log')
        $consumerExit = $LASTEXITCODE
        if ($consumerExit -ne 0) { throw 'Independent consumer failed to compile' }
        & $Lean -j1 -s65536 "--root=$PSScriptRoot" -o (Join-Path $consumerDir 'IndependentCheckDiagnostics.olean') (Join-Path $PSScriptRoot 'IndependentCheckDiagnostics.lean') 2>&1 |
            Tee-Object -FilePath (Join-Path $logs 'independent-diagnostics.log')
        $diagExit = $LASTEXITCODE
        if ($diagExit -ne 0) { throw 'Independent diagnostics failed to compile' }
    } finally { Pop-Location }
} finally { $env:LEAN_PATH = $oldLeanPath }
$diagText = Get-Content -LiteralPath (Join-Path $logs 'independent-diagnostics.log') -Raw -Encoding UTF8
foreach ($name in @('safe_fourteen_of_at_most_twenty_five_high', 'transversal_of_at_most_twenty_five_high')) {
    $pattern = "'Erdos151\.Order67\." + $name + "' depends on axioms: \[propext, Classical\.choice, Quot\.sound\]"
    if ($diagText -notmatch $pattern) { throw "Unexpected axiom report for $name" }
}
if ($diagText -match 'sorryAx') { throw 'Endpoint diagnostics unexpectedly contain sorryAx' }

if ($Target -eq 'Order67G11Audit') {
    Write-Host "Verification complete. Evidence archive: $archiveOut"
} else {
    Write-Host "Verification complete. Narrow endpoint build and diagnostics verified."
}
