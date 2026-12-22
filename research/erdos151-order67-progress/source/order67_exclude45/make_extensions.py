"""Build all 12-vertex extensions of 11-vertex nonorientable exceptions by
adding one vertex of degree at most two.  Input lines are 'P code' or
'X code' with code the 11-vertex adjacency mask.  Output headerless graph6
lines on 12 vertices (duplicates allowed)."""
from itertools import combinations
from pathlib import Path
import sys

def graph6_from_code(n, code):
    chars = [chr(63+n)]
    bits = n*(n-1)//2
    for i in range(0, bits, 6):
        v = 0
        for b in range(6):
            v = (v<<1) | (((code >> (i+b)) & 1) if i+b < bits else 0)
        chars.append(chr(63+v))
    return ''.join(chars)

def main(exc_paths, out_path):
    codes = {}
    for path in exc_paths:
        for line in Path(path).read_text().splitlines():
            if not line.strip():
                continue
            tag, c = line.split()
            codes[int(c)] = tag
    out = []
    for code in sorted(codes):
        # old pairs already in the same positions for n=12 (bits 0..54)
        # new vertex 11 occupies pair (11,i) at bit 55+i
        for k in (0,1,2):
            for sub in combinations(range(11), k):
                newcode = code
                for i in sub:
                    newcode |= 1 << (55+i)
                out.append(graph6_from_code(12, newcode))
    Path(out_path).write_text('\n'.join(out)+'\n')
    print(len(codes), len(out))

if __name__ == '__main__':
    main(sys.argv[2:], sys.argv[1])
