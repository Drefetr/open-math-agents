"""Print the reduced domain or, with a working directory, per-profile counts."""
import csv
import sys
from pathlib import Path

with open('domainPaired36.csv') as source:
    header, *rows = csv.reader(source)
out = csv.writer(sys.stdout, lineterminator='\n')

def selected(row):
    return row[0] == 'heavy10' and row[-1] == '36'

def excluded(row):
    return selected(row) and (int(row[-2]) == 18 or int(row[-3]) <= 4)

def key(row):
    _, a, b, f, _, j, k, s, t, _ = map(int, row[1:])
    return 40+s-2*t, a-10+j+k, b-j, f-1-k, j, k

if len(sys.argv) == 1:
    out.writerow(header)
    out.writerows(row for row in rows if not excluded(row))
else:
    out.writerow(header + ['weight_candidates', 'status'])
    for t, expected, low in [(19,80590,26887),(20,182848,50168)]:
        profiles = sorted((r for r in rows if selected(r) and int(r[-2]) == t),
                          key=key, reverse=True)
        assert len(set(map(key, profiles))) == len(profiles)
        offset = sum(not excluded(r) for r in profiles)
        with open(Path(sys.argv[1])/f'profiles{t}') as source:
            masks = [line.strip() for line in source]
        assert len(masks) == 232084
        assert all(m == '-' or len(m) == len(profiles) for m in masks)
        hits = [m for m in masks if '1' in m]
        assert len(hits) == expected and sum('1' in m[offset:] for m in hits) == low
        for row, col in zip(profiles, zip(*hits), strict=True):
            out.writerow(row + [col.count('1'), 'excluded' if excluded(row) else 'open'])
