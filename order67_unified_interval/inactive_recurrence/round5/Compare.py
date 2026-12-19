"""Optional cross-stream intersection. It does not modify the intake."""
from Replay import *

def cross():
    ledger=root/'active_contacts/round5/Intake.csv'
    support=root/'critical_transfer/round5/Records.csv'
    assert hashlib.sha256(ledger.read_bytes()).hexdigest()=='25960501dc6d29f3b2ae4d6c79d99f62338e284c2775b1e9b35753bd38c9aba4'
    assert hashlib.sha256(support.read_bytes()).hexdigest()=='f1d0e6009b5ef0670ecff7beb16cec3ffe074fd10060ea5fa093ebf1ead48c7a'
    def key(r):return tuple(int(r[k]) for k in 'H a E D e j'.split())
    with (HERE/'Records.csv').open() as f:
        data={key(r):(int(r['input_Xmask']),int(r['retained_Xmask'])) for r in csv.DictReader(f)}
    keep={k:b for k,(a,b) in data.items()}
    with ledger.open() as f:
        for r in csv.DictReader(f):
            k=key(r)
            if k in data:
                assert data[k][0]==int(r['input_Xmask'],0)
                keep[k]&=int(r['retained_Xmask'],0)
    with support.open() as f:
        for r in csv.DictReader(f):
            k=key(r)
            if k in data and not int(r['keep']):keep[k]=0
    print('Combined at H=35',totals(keep))
    assert totals(keep)==(252,30,1015,5539)
    folder=root/'simultaneous_selection/round5'
    for name,digest in [('GreedyCuts','7d63bbd5d9fd13ac4733e8cf66a98c4aa3acd845d0924006d6739f295c53f4f4'),
                        ('Greedy26','aefa5ab081fb160be9fe66e3284e04c360fd5fa95ab898c08682e464adf5459c')]:
        file=folder/(name+'.csv')
        assert hashlib.sha256(file.read_bytes()).hexdigest()==digest
        with file.open() as f:
            for r in csv.DictReader(f):
                k=key(r)
                if k in data:
                    assert data[k][0]==int(r['input_Xmask'],0)
                    keep[k]&=int(r['retained_Xmask'],0)
    print('With greedy path transfers',totals(keep))
    assert totals(keep)==(196,27,631,3430)
    print('Minimum X' ,min(((v&-v).bit_length()-1,k) for k,v in keep.items() if v))
    print('First key',min((k,(v&-v).bit_length()-1) for k,v in keep.items() if v))

if __name__=='__main__':cross()
