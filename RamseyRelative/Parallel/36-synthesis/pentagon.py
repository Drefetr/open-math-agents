"""Transcribe 30's 19-vertex example into 33's input convention."""
import json

plus = {(0, 3), (1, 2), (0, 17), (1, 17)}
minus = {(0, 2), (1, 3), (2, 17), (3, 17)}
bare = {(17, 18), (4, 18), (5, 18), (0, 8), (1, 9),
        (4, 6), (6, 7), (5, 7), (5, 9), (9, 10), (8, 10), (4, 8),
        (11, 15), (13, 15), (12, 16), (14, 16), (15, 16)}
bare |= {(i, 11 + i) for i in range(4)}
print(json.dumps(dict(n=19, cap=8, root=17, terminal=list(range(19)),
                      edges=sorted(bare | plus | minus),
                      sign=[(*e, s) for s, part in enumerate([plus, minus]) for e in sorted(part)])))
