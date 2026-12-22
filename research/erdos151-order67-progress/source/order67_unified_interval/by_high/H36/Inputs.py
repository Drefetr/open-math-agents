"""Pinned Round 17 extracts, also checked against a full tree when present."""
from pathlib import Path
from hashlib import sha256
import gzip,os
here=Path(__file__).resolve().parent
def check(pop=False):
    if pop:
        filename=original='Populations.csv'
        digest='08a40ff2d74d6ba8998f1e10a4df4de49bf900741e15edb000e5de81af7689e9'
        full='cd20d1fae46118d4e1e0808f7a616aecf373d9e7d1eb5d339201e261ec38adb7'
        prefix=b'125,'
    else:
        filename='Input.csv.gz'
        original='After.csv.gz'
        digest='474dd4420019ea72e7e658c23a1abe0ec30d5f420c5ae5f73173beb1b1d49c0c'
        full='306697cf17ff448cacfc17aded7ed00839643169dd35890c640f5e6d0bcdb0d6'
        prefix=b'36,'
    data=(here/filename).read_bytes()
    if not pop:data=gzip.decompress(data)
    assert sha256(data).hexdigest()==digest
    path=Path(os.environ.get('H36_R17',here.parents[1]/'critical_transfer/round17'))/original
    if path.exists() or 'H36_R17' in os.environ:
        raw=path.read_bytes()
        assert sha256(raw).hexdigest()==full
        lines=(raw if pop else gzip.decompress(raw)).splitlines(keepends=True)
        assert data==lines[0]+b''.join(line for line in lines if line.startswith(prefix))
    return here/filename
