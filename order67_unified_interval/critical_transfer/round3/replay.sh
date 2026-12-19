#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 ../../hall/ReplayFrontier.py
python3 Projection.py "$d/Removed.csv"
cmp Removed.csv "$d/Removed.csv"
python3 ../../inactive_recurrence/closure43/repay.py
python3 Cap.py
python3 AuditCap.py
python3 Dirty.py
python3 Bare.py
other=../../pure_neighbourhoods/round3
g++ -std=c++17 -O3 "$other/Contact.cpp" -o "$d/Contact"
"$d/Contact" | diff -u "$other/Contact.csv" -
python3 "$other/CheckContact.py"
for name in Seven TwoBare Two Path19 Cascade AuditCascade; do
    g++ -std=c++17 -O3 -Wall -Wextra "$name.cpp" -o "$d/$name"
done
"$d/Seven" | diff -u Seven.txt -
"$d/TwoBare" | diff -u TwoBare.txt -
"$d/Two" | diff -u Two.csv -
python3 AuditTwo.py
"$d/Path19" | diff -u Path19.txt -
python3 Seeds.py "$d/seeds"
echo "8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a  $d/seeds" | sha256sum -c -
for name in Cascade AuditCascade; do
    "$d/$name" "$d/seeds" "$d/$name.trans" "$d/$name.cols"
    cmp Transitions.csv "$d/$name.trans"
done
cmp "$d/Cascade.cols" "$d/AuditCascade.cols"
echo "e0db91ddcf6fa60d126ed48aac72fd489f311c7700e647b8dfa880d074e2a9c1  $d/Cascade.cols" | sha256sum -c -
python3 Population.py "$d/Cascade.cols"
awk -F, 'NR==1 || ($1<=111 && $8=="open")' Populations.csv | cut -d, -f1-7 | diff -u Survivors.csv -
