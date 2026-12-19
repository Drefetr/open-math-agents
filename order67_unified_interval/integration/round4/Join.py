"""Fold verified reduced record cuts into the H=42 projection and verify both signs."""
from pathlib import Path
from Streams import integrate
import csv
import sys
from Projection import RECORD, V3, read, save, bounds, counts, signed, report

def main(out):
    source={tuple(k):(lo,hi,near) for *k,lo,hi,near in read(V3/'Joint3.csv.gz',RECORD+' X Xmax near')}
    at42={tuple(k):(lo,hi,near) for *k,lo,hi,near in read(out/'Reduced.csv.gz',RECORD+' Xmin Xmax near')}
    assert counts(source)==(6011,367,35723) and counts(at42)==(5995,366,35665)
    baseline=dict(at42)
    new={k:v for k,v in at42.items() if k[0]!=42}
    for (E,e,D),mask in integrate(out).items():
        new[42,25,E,D,e,1]=bounds(mask)
    seen=set()
    for *k,prior,mid,after in read(out/'Records25.csv',RECORD+' Xmask baseline retained'):
        k=tuple(k)
        assert k[0]<42 and k[1]==25 and k not in seen
        assert prior>0 and bounds(prior)==at42[k]==source[k] and not after & ~prior
        seen.add(k)
        assert not after&~mid and not mid&~prior
        if mid:baseline[k]=bounds(mid)
        else:del baseline[k]
        if after:
            new[k]=bounds(after)
        else:
            del new[k]
    assert seen=={k for k in source if k[0]<42 and k[1]==25}
    # Alternative whole-record arguments overlap. Verify containment.
    with (out/'Transfer25.csv').open() as f:
        eliminated={tuple(int(row[x]) for x in RECORD.split()) for row in csv.DictReader(f)
                    if row['reason']!='open'}
    assert len(eliminated)==133 and eliminated <= seen-new.keys()
    assert all(k[0]!=41 or k[1]!=25 or k[4]!=22 for k in new)
    assert counts(baseline)==(5940,365,35417)
    assert counts(new)==(5939,365,35415)
    assert all((lo>=source[k][0] and hi<=source[k][1] and not near & ~source[k][2])
               for k,(lo,hi,near) in new.items())
    assert all(source[k]==new[k] for k in source if k[1]!=25)
    save(out,'Reduced.csv.gz',RECORD+' Xmin Xmax near',((*k,*v) for k,v in sorted(new.items())))
    report(out,source,new,[('only42',at42),('baseline',baseline)])
    for label,data in [('v3',source),('only42',at42),('round4',new)]:
        print(label,*counts(data),'at X=77',counts([k for k in data if data[k][0]==77]),
              'changed',sum(data[k]!=source[k] for k in data))
    signed(out,new)

if __name__=='__main__':
    main(Path(sys.argv[1]))
