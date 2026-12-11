$ws=(Get-Location).Path
$official=(Resolve-Path 'open-math-agents/.oma/formal-conjectures/.lake/build/lib/lean').Path
$pkg=(Resolve-Path 'open-math-agents/.oma/formal-conjectures/.lake/packages').Path
$deps=Get-ChildItem -LiteralPath $pkg -Directory | ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' } | Where-Object { Test-Path -LiteralPath $_ }
$cacheDir=(Resolve-Path '.local/olean-flat-cache').Path
$env:LEAN_PATH=(@($cacheDir,$official)+@($deps)) -join ';'
$lean=(Resolve-Path 'open-math-agents/.oma/toolchain/bin/lean.exe').Path
& $lean "--root=$ws" -o (Join-Path $cacheDir "Mod.olean") (Join-Path $ws "Mod.lean")
