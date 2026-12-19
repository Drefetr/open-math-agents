# The mixed high at 132 induced edges

Use the [incoming placement audit](README.md) at $a=30$, $D=29$,
$e=24$, $j=1$. For the two possible values $X=99,101$ the sole
mixed high has marked degree five and all five marked neighbours
are active. The argument is independent of the union excess $E$.
All minimal witnesses span by the incoming proof. Thus every
single active deletion is terminal.

Use the [Stars](Stars.md) closure table together with the
[additional pure-deletion comparisons](Add.md), all on the same host.
In the notation of Stars the class sizes are $|C|=31$ and $|Y|=36$.
The active width is $540-29=511$ since $u=D-e-c=0$.
The mixed width is at most 21, so $W_C\le532$ and
$W\le532+18\cdot36+2X\le1382$. Each marked neighbour of the
mixed high has at least eight marked neighbours in the active set
and one more at the high, giving width at most 17. Thus the five
marked middles supply at most $5\cdot16$ before triangle closures.
All internal bare middles at this root are active, supplying at
most eight each. In the mixed local row this replaces
$8R+6[R>0]+5\cdot17+3$ by $8R+5\cdot16$. No other local row changes.

Let $B$ count bare edges inside $C$. The [coverage bound](Contact.md)
on the active set gives $B\le(56-24)/2+8=24$.
[Mixed.py](Mixed.py) verifies the two integer vectors in
[Mixed.json.gz](Mixed.json.gz) with the existing 20,000 mass correction.
The new comparison rows and the following split add no column mass.
For the first vector assume $B\ge10$, encoded by the lower bound
20 on the sum of all internal bare degrees. The second uses $B\le9$
in all private tables. The adjusted right sides, necessarily nonnegative,
are as follows.

| Bare count | X = 99 | X = 101 |
|---|---:|---:|
| 10 through 24 | −999993696681761 | −14903682162177263 |
| 0 through 9 | −999994913019897 | −11453958409813045 |

Both X values are impossible. This step uses the corrected two-charge
row of [Contact](Contact.md) via the actual triangle closures in Stars.
