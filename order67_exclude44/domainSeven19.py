"""Remove the two seven-ten profiles at e=36, t=19, s=6."""
import csv
import sys

with open('domainTriple36.csv') as source:
    header, *rows = csv.reader(source)
def target(r):
    return (r[0] == 'heavy10' and r[-3:] == ['6', '19', '36']
            and int(r[4]) - 1 - int(r[7]) == 7)

selected = [r for r in rows if target(r)]
assert [list(map(int, r[1:])) for r in selected] == [
    [10,9,6,8,22,6,0,6,19,36], [10,10,4,9,22,4,1,6,19,36]]
out = csv.writer(sys.stdout, lineterminator='\n')
out.writerow(header)
if len(sys.argv) == 2:
    out.writerow(selected[int(sys.argv[1])])
else:
    out.writerows(r for r in rows if not target(r))
