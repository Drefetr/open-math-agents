# Joint prices for singleton deletions

In the completed reduced noncolourable branch suppose $26\le a\le34$, $H=67-a$, and $c=0$. Thus the exterior $Y$ consists entirely of pure highs. Indeed the inherited marked graph there has a good colouring by definition of the active support. If it had an edge, its colouring would be a nonempty signing since no triangle crosses a cut with no marked edges. This contradicts the [reduced hypothesis](../Contacts.md). We use diameter two from completion. Keep ambient labels throughout.

**Result.** For critical-union excess $16\le E\le22$, induced marked excess $E\le e\le26$ and total active deficit $0\le u\le8$, both $X=79$ and $X=80$ are impossible. The certificate has no dependence on the number of internal bare edges or a displayed population. It can also be tested individually outside the numerical box by the function below.

## The two demands on every family

Every active singleton hits every edge-minimal noncolourable witness. Indeed a witness omitting $s>0$ active vertices would have $s\le9$ by the [order floor](../../critical_transfer/RoundTwo.md). The union excess drops by at least $8s-2\lfloor s^2/3\rfloor\ge8$ on this omission, by minimum degree eight and the Turán bound. The remaining induced union contains that witness on its own order, whose excess is at least 16 by the [strict density bound](../Deletion.md) $2(1+\lfloor |Q|/4\rfloor)$ and the [excess-fourteen exclusion](../../simultaneous_selection/transition/No14.md) at orders 25 through 27. Thus $E\ge24$, impossible. Consequently deleting any active vertex allows a good colouring of the remaining marked graph, and we use the comparisons in [Weighted, equation (1)](../Weighted.md). The two colours separately with all bare edges give triangle-free graphs of independence number at most thirteen. Write $F(n)=T_{12}(n)$ for the imported [order-indexed edge floor](../Deletion.md) in a triangle-free graph of independence number at most twelve.

Write $w$ for weighted degree counting a bare edge twice and a marked edge once. At an active position $x$ write $8+k_x$ for the induced marked degree and $s_x=13-\deg(x)$. Thus $\sum k_x=e$, $\sum s_x=u$, $w_x=18-k_x-2s_x$, and at most $5-k_x-s_x$ pure contacts are available. For a high $y$ put $d_y=\deg(y)$, $p_y=|N(y)\cap A|$, so $w_y=2d_y$. Put
$$
\delta=\sum_Y(9-d_y)_+,\quad
\delta_0=(67+X-u)\bmod2,\quad W=603-e/2-u+X-\delta_0.
$$
The ordinary degree sum $13a-u+9H+X-\delta$ is even. Hence $\delta\ge\delta_0$ and the weighted edge total is $W-(\delta-\delta_0)$.

At *each* high $y$ of type $i=(d,p)$ take the family $T_y=N(y)\cap Y$, of size $d-p$. It is independent even in the ambient graph because every spoke at $y$ is bare. Let $J_y=N(y)\cap A$ and $I_i=[p=0]$. Define
$$
f_i=2F(66-d-I_i),\qquad A_i=a-p-p(13-d+p).
$$
Then
$$
 f_i-W+(\delta-\delta_0) + I_i(18a-e-2u)/a
 +\sum_{x\in J_y}w_x
 +\sum_{z\in T_y}(2d_z-2I_i p_z/a)\le0,                 \tag{1}
$$
$$
 A_i-\sum_{z\in T_y} p_z\le0.                              \tag{2}
$$

To see (1), if $p>0$ delete any $x\in J_y$ and then remove the closed neighbourhood of $y$ in each comparison. The remaining order is $66-d$. Since $N(y)$ is independent, the total edge loss across the two graphs is exactly the original sum of widths on $N(y)$. Each remaining graph has independence cap twelve by adjoining $y$. If $p=0$, delete any active $x$ instead. The remaining order is $65-d$ and the additional loss is $w_x-w(x,T_y)$, where $w(x,T_y)$ is the weighted incidence into $T_y$. Average over all $a$ choices. Each $z\in T_y$ contributes $2p_z$ to that incidence sum. These arguments need no simultaneous choice of colourings.

For (2), at least $a-p-\sum_{T_y}p_z$ active outsiders have no contact to $T_y$. Each is reached from $y$ through some $x\in J_y$ by diameter two. For fixed $x$ its neighbours among these outsiders form a safe set since they lie in $N(x)$. Their union with $T_y$ is safe since the two parts have no edges between them. Thus each $x$ accounts for at most $13-|T_y|$ such outsiders. This is the diameter argument of [Upper](../round3/Upper.md) with the actual support size.

## Charging the same incidences

Types range over $6\le d\le13$, $0\le p\le d$, with the [pure low-neighbour caps](../../pure_neighbourhoods/Families.md) $p\le17-d$ for $d\ge10$. Assign each type four integers $(l_i,z_i,b_i,g_i)$ with $l_i,z_i\ge0$. Sum (1) with multiplier $l_i$ and (2) with multiplier $z_i$ over all roots. For every possible pair of types $i=(d,p)$ and $j=(h,t)$ with $d>p,h>t$ check
$$
 a(b_i+b_j+z_i t+z_j p)\le
 l_i(2ah-2I_i t)+l_j(2ad-2I_j p).                         \tag{3}
$$
The two orientations of any actual pure edge occur in the sum. By (3) they jointly pay $b_i+b_j$, including the case of equal types. Thus each root receives $(d-p)b_i$. Its active contacts are charged $p g_i$ with a correction for *all* repetitions at each active position. In fact the total overcharge at a position of type $(k,s)$ is bounded by
$$
 C(k,s)=(5-k-s)\max\left(0,\max_{i:p>0}\{g_i-l_i(18-k-2s)\}\right).
$$
This bounds the overcharge even if the most expensive root type uses every available slot. It preserves the full loss from deficits and never grants extra capacity for repeated use.

For a supplied integer $V$ choose the least integer $U$ majorising $C(k,0)-Vk$, then the least integer $L$ majorising $(C(k,s)-U-Vk)/s$ for $s>0$. Check $k,s\ge0$, $k+s\le5$. The total correction is at most $aU+eV+uL$.

Let $q=\min_i l_i$ and take the supplied integer $S$. Form the minimum $R$ over all types of
$$
 l_i(f_i-W+I_i(18a-e-2u)/a)+z_i A_i
 +(d-p)b_i+p g_i+qH(9-d)_+-S(d-9)_+.
$$
Indeed $\sum_Y l_i(\delta-\delta_0)\ge qH(\delta-\delta_0)$. Summing the resulting lower bounds for (1) and (2) forces
$$
 HR+SX-aU-eV-uL-qH\delta_0\le0.                           \tag{4}
$$
Every positive value excludes the profile. The test uses integer $aR$ for the rational minimum. There is no rounding of (4).

## Verification and transfer

Run `python3 -B Single.py` in this directory. The file [Single.json](Single.json) maps $a$ to $[S,V,\text{prices}]$ with four entries per type in lexicographic $(d,p)$ order. Floating linear programming aided discovery only. All terms, signs, capacities and pair tests are verified with integers. For each target $X$ the script checks 486 choices of $(a,e,u)$ with $e=16,18,\ldots,26$, $u=0,\ldots,8$. These profiles cover every applicable $E\le e$ since the singleton conclusion is uniform.

| $X$ | Least left side of (4) in stored units | $(a,e,u)$ |
|---:|---:|---:|
| 79 | 387541290/29 | (29,16,0) |
| 80 | 137754372/29 | (29,16,0) |

For a reduced record $(H,a,E,D,e,j)$ call `Single.verifies(a,E,e,D-e,X)` only on the refinement $H+a=67,c=0$. A true result excludes that refinement of bit $X$ independently of $j$. Any positive-cut alternatives must be addressed separately. A false result gives no realisability claim. This is a conditional computer-assisted deduction. The graph proof, imported inputs and new integer checker are outside Lean.

## Extension with one mixed high

Keep the completed reduced hypotheses and $H=67-a$. Here assume exactly one mixed high $v$, $26\le a\le28$, $E=16$, $5\le c\le7$. All marked neighbours of $v$ lie in $A$ because the other $P=H-1$ highs are pure. Put $h$ equal to the bare degree of $v$. The exact range tested is $6\le h\le13-c$. **At $X=80$ every case tested with $16\le e\le22$ and $0\le u\le3$ is impossible.**

In this version $8+k_x$ denotes the entire ambient marked degree of an active vertex. Thus $\sum k_x=e+c$. The same active width and capacity formulas hold, allowing every remaining bare slot to serve a pure high. Only the $P$ pure roots are summed. With $\delta$ taken over those roots the ordinary degree sum is $13a-u+9P+X-\delta+h+c$. Twice the weighted edge total is $18a-e-c-2u+18P+2X-2\delta+2h+c$. Accordingly use
$$
 \delta_0=(66+X-u+h+c)\bmod2,\qquad
 W=603-e/2-u+X-\delta_0+h-9.
$$
The singleton deletion proof is unchanged. Replace the numerator $18a-e-2u$ in (1) by $18a-e-c-2u$. Each family $T_y$ includes $v$ if adjacent to its root. In that case the contribution of $v$ to the last sum in (1) is $2h+c-I_i w(v,A)/a$, using the actual weighted edges to $A$. In (2) its contribution to the sum of contacts is the number of *all* its active neighbours. Indeed the family is independent by purity of the root, regardless of labels outside the family.

For each such occurrence the edge from $v$ to its pure root uses a bare slot. Hence $w(v,A)\le2h+c-2$ and $v$ has at most $h+c-1$ active neighbours. Only the pure orientation of this edge is in the sum. We may still give the root its usual $b_i$ for this exterior slot by subtracting the following total correction for at most $h$ occurrences.
$$
 M=h\max\left(0,\max_{i:d>p}\left\{
 b_i+z_i(h+c-1)-l_i\left(2h+c-I_i(2h+c-2)/a\right)
 \right\}\right).
$$
All pure-pure edge prices still satisfy (3). In the definition of $R$ substitute the new $W$, the new active numerator and $P$ for $H$. The mixed form of (4) is therefore
$$
 PR+SX-aU-(e+c)V-uL-qP\delta_0-M\le0.
$$

The same replay checks 288 choices of $(a,e,u,c,h)$ and the least left side is $308319328/27$ at $(27,16,0,5,8)$. Supports 27 and 28 use the pure prices directly. Support 26 uses the additional `mixed26` entry in [Single.json](Single.json). On this refinement call `Single.verifies_mixed(a,E,e,D-e-c,X,c)`. The function checks every allowed $h$ before returning true. Other marked-cut or mixed-count refinements require their own tests.

## When a single omitted light is possible

Use the same pure-exterior hypotheses with $E=24$, $X=80$.

* For $a=26$ an omission would leave order 25, hence would cost at least $8+18$ by [the order-25 result](../../critical_transfer/round4/README.md). Every singleton works and we reuse the pure certificate.
* For $a=27$, two omissions would already cost at least $14+16$. If $p\ge2$, the neighbourhood hits every witness. For $p=0$ delete a common vertex of width at least nine in the residual host, as proved in the main note. This costs at least $2F(65-d)+9$ including the comparisons.
* For $a=27$, $p=1$, let $x$ be the one active neighbour. If the restriction after removing the closed neighbourhood is still noncolourable, every remaining witness spans all 26 remaining actives by the two-omission test. Average deletion over these 26. The sum of their original widths is at least $18a-e-2u-18$ since $w_x\le18$. At most 18 more units go to $x$, and the weight going to the exterior neighbours of the root is at most $2\sum_{z\in T_y} p_z$. This gives the extra cost
$$
 (18a-e-2u-36-2\sum_{z\in T_y}p_z)/26
$$
on top of $2F(65-d)$. If the restriction was already colourable, $2F(66-d)$ suffices since the difference is at least 22 and the displayed quotient is at most 18.

Accordingly the price key **partial27** uses denominator 26, indicator $[p=1]$ in the edge correction of (3), and the three costs just given in place of the first and averaged terms in (1). All other steps in the price proof are unchanged. The four possibilities $e\in\{24,26\}$, $u\in\{0,1\}$ are checked by the record replay with the partial flag. The use at $a=26,E=24$ is an explicit invocation of the same arithmetic via the proved singleton property. The generic function verifies keeps its more conservative scope.
