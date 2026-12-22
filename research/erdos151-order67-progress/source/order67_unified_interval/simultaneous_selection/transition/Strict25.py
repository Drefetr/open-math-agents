"""Small arithmetic replay of the single and double star estimates."""
from itertools import product
if not __debug__:
    raise SystemExit('Enable assertions')
for d in range(8,14):
    mark=(d-5)//4
    gain=max(0,d-9)
    h=int(9<=d<=12)
    assert mark+2*gain==2*(d-8)-h and 5*mark<=2*(d-8)+3*h
# The hardest left side is n=25. For fixed s and t the hardest E is 24.
for s in range(13):
    for t in range(25-2*s):
        for h in range(t+1):
            twice=2*t-h
            m=min(t,(2*t+3*h)//5)
            assert 3*25-36+2*s>min(twice,m+26*s)
for E,p,i in product([22,24],[0,1],[0,1]):
    if E-8-2*p-2*i>=14:
        assert 1+10-(8+p)-i >= (3 if E==22 else 2)
print('Strict rank and nonspanning surplus arithmetic passed')
