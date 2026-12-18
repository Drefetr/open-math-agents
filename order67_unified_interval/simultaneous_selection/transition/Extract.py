"""Compress the baseline integration projection. See Bridge.md for input generation."""
from pathlib import Path
import csv
import io
import json
import sys

HERE = Path(__file__).resolve().parent


def extract(source):
    buf = io.StringIO()
    writer = csv.writer(buf,lineterminator='\n')
    names = 'H a E D e j Wmin'.split()
    writer.writerow(names+['Xlo','Xhi','Klo','Khi','pairs'])
    count = 0
    with open(source) as src:
        for line in src:
            row = json.loads(line)
            pairs = '|'.join(str(u)+'/'+str(x) for u,x in
                             sorted(row['from33_possible'].items(),key=lambda i:int(i[0])))
            writer.writerow([row[n] for n in names]+row['X']+row['K_range']+[pairs])
            count += 1
    assert count==12172
    file = HERE/'Pre.csv'
    if '--write' in sys.argv:
        file.write_text(buf.getvalue())
    assert file.read_text()==buf.getvalue()


if __name__=='__main__':
    extract(sys.argv[1])
