#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 LC_ALL=C
cd "$(dirname "$0")"
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
export TMPDIR="$temp"
sha256sum --quiet -c Inputs.sha256
python3 -B ../Frontier.py
mkdir "$temp/transfer"
v3=../../integration/round3/v3
v5=../../integration/round5
gzip -dc "$v3/Joint3.csv.gz" > "$temp/transfer/Joint3.csv"
python3 -B "$v3/Pairs.py" "$temp"
gzip -dc "$v3/Paired3.csv.gz" | cmp - "$temp/transfer/Paired3.csv"
cp "$v5"/{Reduced,Records}.csv.gz "$temp/"
python3 -B "$v5/Signed.py" "$temp"
python3 -B Residual.py
python3 -B ZeroBoard.py
python3 -B Pair5.py
python3 -B Order31.py
python3 -B Surplus.py
g++ -O3 -std=c++17 ../../critical_transfer/round3/Path19.cpp -o "$temp/path19"
"$temp/path19"
python3 -B Original34.py
python3 -B PathRank.py
python3 -B Decide.py
