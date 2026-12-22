# A single exterior low across all links

This additional check applies to reduced $H=41,a=25,e=20$. It uses the units of [Hall](Hall.md), including signed prices. It is a relaxation, and the final structural exclusions in the [main proof](README.md) hold independently. The replay of the actual support masks uses the complete round-four list before discarding any $E=16$ records here.

## Adjacencies

Write $x$ for the inactive low. A nonempty bipartite link on the marked neighbours would sign the spokes by its parts. Every touched triangle would have both signs, impossible after reduction. This link is triangle-free and nonbipartite whenever the marked degree is positive. In particular positive marked degrees start at five. Minimum ambient degree is six by diameter two, since $1+5+5\cdot12<67$. Thus the low has positive marked degree.

[Types.csv](Types.csv) enumerates every $p$ from 5 through 13 and every bare degree $b\in[0,5]$ with $6\le d=p+b\le13$. Choose $t$ of the $p$ marked neighbours and $a'$ of the $b$ bare neighbours in $A$, giving $k=t+a'$. The remaining $r=p-t$ marked neighbours must all be mixed highs. Put $s$ of the other $b-a'$ bare neighbours at mixed highs, the rest $f$ at pure highs. All remaining positions are non-neighbours. There are 2,430 types. The types describe the entire star up to relabelling within $A$, mixed highs and pure highs. They impose no high bare-degree condition on $x$.

Use $m$ mixed highs in total. Require $r+s\le m$, $f\le41-m$ and $0\le c-t\le 7m-r$. The marked cut of the mixed highs is exactly $c-t+r$, at least $3m+2$ when $m>0$ by [Peeling](../../../../inactive_recurrence/closure43/Peeling.md) and [Tight](../../../../inactive_recurrence/closure43/Tight.md). These applications use the high marked-degree bound seven only on the mixed highs.

## Counting hits at both ends

Fix the **same** marked block of $t$ vertices of $A$ and disjoint bare block of $k-t$ for $x$ at every centre. Canonically take the first $t$ and the next $k-t$ vertices. The degree choices are still free. Let $L,R$ sum the active internal degrees in the two blocks. A convolution by block size and degree sum gives the greatest total contact price in each, including negative prices at degree twelve. Require
$$
 8(25-k)\le200+Z-L-R\le12(25-k).
$$
The other vertices absorb the unused degrees. This relaxation allows every location of a deficit. At saturation every chosen active degree $d_v$ supplies exactly $13-d_v$ slots, one consumed at $x$ in each of the first $k$ rows. The slot cancellation in Hall uses these same incidence counts. At positive deficit it subtracts at least 900 for every unit of shortfall.

Let $I$ count directed hits of $x$ in the links of the first $t$ centres. It is twice the number of edges within that block, so is even. This is an induced subset of the marked link at $x$. Hence $I\le2\lfloor t^2/4\rfloor$ by Mantel and $I\le t(p-3)$ since a vertex of link degree at least $p-2$ would give a bipartition. At $p=t$, an odd cycle gives $I\ge10$. In the bare block there are **zero** hits and no hit originating there can reach either block. Therefore on the remaining $25-k$ centres there are exactly $L-I$ hits from marked neighbours and $R$ from bare neighbours. Their two totals cannot be chosen separately at different centres.

For $D'$ hits, $L'$ of marked origin, in at most $U$ centres, write
$$
 F(D',L',U)=60(h+(D'-2U)_+)+24(L'-2h)_+,\qquad h=(D'-U)_+.
$$
This is the union loss estimate in Hall, applied to a subset of centres. For the one placement the lower loss is
$$
 F(I,I,t)+F(L-I+R,L-I,25-k).
$$
Add 120, subtract the two block prices, and take the minimum over the allowed sums and $I$. Take the larger of this and the independent Hall table entry at $(k,t)$. This is $C_x^*$, a lower bound for the charge at $x$. We do not add the two estimates together. Actual link adjacencies can only impose more constraints than this common block test.

## Mixed and pure positions

For each mixed high keep the fixed relation to $x$, with indicators $a_1,b_1$ for marked and bare adjacency. Use $r,s,m-r-s$ positions in the three classes, respectively. Try every marked degree $p'\in\{5,6,7\}$ and bare degree $6\le b'\le13-p'$. With $t'$ marked and $k'$ total active contacts require
$$
 0\le p'-a_1-t'\le m-1,\qquad 0\le k'-t'\le b'-b_1.
$$
Accumulate the total $t'$ and parity of $\sum(p'-a_1-t')$, counting each mixed-mixed edge twice. The target is $(c-t,0)$. At fixed sums minimise the sum of $C(k',t')-150[k'\ge3]$ from [Hall.csv](Hall.csv). The subtraction from the earlier clipped baseline is signed, with minimum difference $-360$ in doubled units. Replacing that baseline by the reservation of 150 uses the exact difference even when it is negative. Denote the resulting minimum by $V$. The pure rows pay at least their reservation. We drop further compatibility constraints such as pairing the remaining mixed half-edges, meeting the total weight simultaneously and matching any particular mixed histogram within the old mask.

The total lower bound is
$$
 C_x^*+150(15-[k\ge3])+V.
$$
Compare with $39540-1320Z-900u$. This counts the reservation only once and treats the low separately. The bound holds for every $E,X$ in the support.

## Exhaustion and join

[Cases.csv.gz](Cases.csv.gz) partitions the 2,430 type IDs for each of 692 keys $(aa,u,c,m)$. The hexadecimal field `type_bits` has bit number `id` for a member of [Types.csv](Types.csv). It is separate from the mask of $X$. Join to [Supports.csv.gz](Supports.csv.gz) restricted to $(H,a,e)=(41,25,20)$ by $(aa,u,c,m)$ with $c=D-e-u$. Keep the full support key including $E,D,j$. Give each matching type the support's input mask as an outer allowance, then intersect with the case's retained mask. The historical support mask is an OR, with no claim that an individual type ever attained it. Every final type mask is exactly zero. The certificates apply uniformly, even to refinements absent from the assignment search.

| First reason | Geometry and type pairs |
|---|---:|
| adjacency bounds | 254,034 |
| mixed cut | 1,099,351 |
| price exceeds budget | 65,258 |
| [Small](Small.md) | 218,554 |
| [Three](Three.md) | 44,363 |
| Total | 1,681,560 |

The dynamic program and the active block test have separate empty-state codes `mixed` and `link`, unused on this input. Amounts with suffix `_x2` use doubled prices. The fields give $C_x^*$, $V$, the total and the budget. A missing or unused amount is encoded as $-1$. Of 328,175 priced combinations, 41,763 see a strict improvement from the single placement and 428 cross the budget specifically because of it. These are counts of a relaxation before the structural tests. They do not give additional deletions from the final record count.
