# Placement A cannot attain equality

Continue [Four demands](FourDemands.md), using its placement A labels. All neighbourhoods, degrees and edge statuses below are in the original graph $G$, unless indicated. The four tops belong to the same $R=G-v$.

**Theorem.** Whenever a choice of supported edges has placement A,
$$
\boxed{s+2r\ge 14+\max\{0,10-\deg_{\rm marked}(v)\}.}
$$
In particular the proposed equality at twelve is impossible, regardless of the number of other marked neighbours of $v$. The proof uses the cap directly and needs neither full sharpness nor a bound on Ramsey increments.

## The obstruction at twelve

The matching is $01,23,45,67$, the square is $4567$ in cyclic order, and the paths are $4016,5237$. At equality every endpoint has degree $C$. Every vertex outside the eight ends $K$ and the pivot that touches $K$ belongs to $U=\bigcup_i T_i$ and sees at most two ends.

Consider $0,3$. They are nonadjacent with disjoint neighbourhoods $\{1,4\},\{2,7\}$ in $K$. A common neighbour other than $v$ would therefore lie in $U-K$ and have contact set exactly $03$. But on omitting lists $0,1,2,3$ respectively, the independent triples
$$
246,\quad157,\quad127,\quad124
$$
all avoid $03$. A common neighbour in the omitted list would complete the corresponding triple to an independent transversal. Hence the only common neighbour is $v$.

Now $N_G(0)$ is safe. Its edges have witness $0$, and a triangle inside it would give a four-clique. Adding $3$ introduces only $3v$, which is marked by the triangle $3v2$. The witness $2$ need not be selected. This gives a safe $(C+1)$-set, a contradiction. In particular no arrangement of exterior witnesses for a supported pentagon can save equality.

## Charging both pairs away from equality

Here are the two disjoint pairs and one avoiding triple per omitted list. Each pair is nonadjacent and has no common neighbour within $K$.

| Pair | Omit 0 | Omit 1 | Omit 2 | Omit 3 |
|---|---|---|---|---|
| $03$ | 246 | 157 | 127 | 124 |
| $12$ | 346 | 057 | 036 | 035 |

For either pair $ab$, put $W_{ab}=(N_G(a)\cap N_G(b))-\{v\}$. Two consequences hold without the equality assumption.

1. Every $x\in W_{ab}\cap U$ has at least three contacts with $K$, by the table.
2. Such an $x$ cannot have both $xa$ and $xb$ bare. Otherwise it cannot belong to $T_0$ or $T_1$, since each contains one endpoint and bare edges remain bare in $R$. Also it misses $N_K(a)\cup N_K(b)$, since any contact there marks one of the two edges. For $03$ this union is $1247$, containing both $127$ and $124$. For $12$ it is $0356$, containing both $036$ and $035$. Thus the last two columns exclude $T_2,T_3$ as well.

Give each pair the sum of its two degree deficits $C-\deg_G(z)$, plus one unit per member of $W_{ab}\cap U$ and two per member of $W_{ab}-U$. **Each pair receives at least one unit.** Otherwise both ends have full degree and no common neighbour besides the pivot, giving the same enlargement as at twelve.

If a pair receives just one unit, it must have exactly one common neighbour $x$ besides $v$, lying in $U$, with both endpoints full. Indeed a single degree deficit with no common neighbour besides $v$ still leaves one full endpoint. Moreover $vx$ must be present. Otherwise at least one of $xa,xb$ is marked by point 2. Say it is $xb$. Adding $b$ to $N_G(a)$ then introduces only the marked edges to $v,x$, with no new triangle since $vx$ is absent.

Thus a pair charged just one unit requires an extra marked neighbour of the pivot. Its contacts in $K$ are independent, so it cannot serve both pairs. Point 1 and $\alpha(K)=3$ give exactly three contacts. Testing the triples of [placement A](FourDemands.md#3-the-first-equality-graph) gives these possibilities.

| Pair | Contacts | Only possible owner | Further edge requiring a witness in $R$ |
|---|---|---|---|
| $03$ | 035 | $T_1$ | $3x$ |
| $03$ | 036 | $T_0$ | $0x$ |
| $12$ | 124 | $T_0$ | $1x$ |
| $12$ | 127 | $T_1$ | $2x$ |

For example the third contact for $03$ must be $5$ or $6$ by independence. The set $035$ misses $246,127,124$ from the other three rows. The last column follows from intrinsic safety of the owner. The witness there cannot see the opposite endpoint of the pair, by uniqueness of $x$ in $W_{ab}$ and exclusion of $v$.

Finally the total charge is at most $g+h+b$ in the notation of [Four demands, §1](FourDemands.md). The endpoints are disjoint. A vertex in $U$ charged once has $d(x)\ge3$, and one charged twice sees all four ends and has $d(x)\ge4$. Outside $U$ each two-unit charge uses two distinct contacts. Since the eight-end graph has ten edges, the degree identity gives
$$
s+2r=12+g+h+b.
$$
At most $\min\{2,\deg_{\rm marked}(v)-8\}$ pairs can cost only one unit. This proves the theorem.

In particular the bounds for eight, nine and at least ten marked neighbours are respectively **16, 15 and 14**. At fourteen both pairs must use the table, all eight endpoints have full degree, there are no contacts outside $U$ apart from $v$, and the two extra link vertices are the only points of $U-K$ with more than two contacts. These are necessary conditions only. The argument closes placement A at twelve directly, without pricing a separator. It leaves placement B at twelve and the realizability of the higher bounds open.
