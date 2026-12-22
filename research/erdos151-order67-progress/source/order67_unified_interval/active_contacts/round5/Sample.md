# An obstruction within the residual at 80

The lowest $(a,r,D,e)$ at equality is $(26,2,28,16)$, at $H=39,E=16,j=1$. The [v3 catalogue](../../integration/round3/v3/Joint3.csv.gz) gives a representative. The following is a **conditional exclusion of that refinement**, even if the printed minimum of 27 large pure contacts is increased. [Sample.py](Sample.py) reads the exact key, verifies the displayed fields and ignores the minimum in its search.

Assume the following simultaneous data from the representative.

| Field | Value |
|---|---|
| Active deficit, internal bare edges, marked cut | 0, 7, 12 |
| Marked edges A to inactive, inactive to inactive, inactive to mixed, mixed to mixed | 0, 0, 20, 18 |
| Inactive bare debt, inactive degree slack | 4, 0 |
| Pure counts at 11 and 12 | 7, 22 |
| Mixed marked counts at 5, 6, 7 | 1, 0, 9 |
| Sum of widths | 1344 |

The active width sum is 440, the inactive sum 32, and the pure sum 682. Thus the mixed sum is 190. Every mixed seven has six bare edges, so the five has seven and all ten have width 19. This fixes the favourable completion of the high degrees. No other completion is being excluded here.

Let $t$ count all active to pure edges. The 102 active bare incidences include 14 internal ones, so $88-t$ go to the other twelve exterior vertices Z. These have $61+6=67$ bare incidences, leaving at most $t-21$ into pure vertices. Thus $21\le t\le88$.

For a pure root of type $(d,p)$ put $g=2(d-9)p-2(8p-\beta_d)_+$ as in the main proof. Here we strengthen the right side using [Contacts (1)](../Contacts.md). Its $F+6\rho$ is at least $6+6c$ by the local and rank inputs. Its $M$ is at least $2c$ since every marked crossing lands at a vertex of width 19. The internal bare edges cost at least 112, and a bare Z to active incidence costs at least four. Thus

$$
 \sum g\ge 11\cdot16+6+6\cdot12+24-6\cdot26+112+4(88-t)=234+4(88-t).
$$

The pure closed-neighbourhood test would have a total shortfall against all-pure neighbours of its own degree of

$$
 7(242+450-672)+22(288+426-672)=1064.
$$

Here the neighbourhood cost is summed over both orientations of every pure edge, so the baseline $\sum 2d^2$ is exact before replacing nonpure neighbours. A root with $p=0$ can save at most $B=15$ by one further deletion of width at least nine. At $p>0$ no further deletion is needed since $E=16$. Let $C=\sum(B[p>0]+2p[d=11])$. Replacing each nonpure spoke allowance by 24 instead of $2d$ overestimates by at least the second part of C.

At active vertex $v$ write $b_v$ for bare degree and $t_v$ for pure contacts. Its width is $13+b_v$, so the saving is $11t-\sum b_v t_v$. At Z the saving is at most $5(t-21)+18$. Indeed each mixed incidence saves five, and the two inactive vertices with total bare degree six can save an extra at most $\sum b_v(6-b_v)\le18$. Thus

$$
 \sum_A b_v t_v\le 16t-87+29B-C-1064.
$$

Minimise the left side by convolution over 26 pairs $0\le t_v\le b_v\le5$ with totals $t,102$. Separately convolve the 29 pure positions, maximising gain for each $(t,C)$ and flag for whether every positive contact count belongs to a twelve. Each transition uses the full range $0\le p\le17-d$. The two inequalities retain only $t=86,87,88$.

Now at a zero-contact root the sum of residual active widths is at least $440-2(12\cdot5+7)-12-2(88-86)=290$. Indeed its pure neighbours can have at most five active contacts each plus one per eleven. The other neighbours can take at most all the marked and bare Z to active incidences. All active singletons are terminal, so some deletion costs at least twelve. Repeat with $B=12$. Only $t=88,C=264$ remains, all contacts on twelves, with $\sum b_v t_v\le341$.

Finally write $g_v$ for marked crossing degree on A and $q_v=13-b_v-g_v$ for internal marked degree. The additional induced excess on the anchors of the twelves is
$$
 \sum_A (q_v-8)t_v\ge5\cdot88-341-4\cdot12=51,
$$
since a vertex with a crossing has at most four pure contacts. Summing the untruncated clipping lower bound $S_q-26$ over all 22 twelves now gives gain at most $6\cdot88-2(8\cdot88-26\cdot22+51)=162<234$. This contradicts the first inequality.

The missing implication for the catalogue is that the boundary, all the pure neighbours and all the marked continuations must use the same active positions. The other refinements of the six-field key have not been checked exhaustively. No bit is removed by this example.
