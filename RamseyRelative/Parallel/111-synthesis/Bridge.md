# The unrestricted comparison after Round 8

Graphs are finite, simple and $K_4$-free. A mark is an edge in a triangle. Other edges are bare. A safe selection avoids bare edges and triangles. Its maximum size is $S(G)$. Write $\rho(D)$ for the maximum on $D$ using the markings of $G$, and call an attaining selection a top. Recomputing the markings gives $S(G[D])\le\rho(D)$. A good signing splits every triangle. Each graph retaining all bare edges and one sign of the marks is triangle-free, and its independent sets are safe.

Set $M(r)=R(3,r+1)-1$, $M(0)=0$, $\Delta_j(C)=M(C)-M(C-j)$ and $\Delta=\Delta_1$. The desired inequality $|G|\le M(C)$ at $S(G)\le C$ allows arbitrary rewiring. It implies existence at the same order by restricting an extremizer. The reverse extremal inequality follows from triangle-free examples.

If comparison fails, take the least failing $C$ and restrict to $n=M(C)+1$. Smaller-cap comparison gives only order. Minimize the number of marks globally at fixed $n,C$ when specified. A secondary **maximum** of bare edges gives diameter at most two by adding a bare edge at distance greater than two. No minimum-bare hypothesis is transferred to this choice. The sources by number are [pinned here](README.md).

## 1. What is now excluded

* **Comparison through twelve.** A failure must be unsignable. [Domains](Domains.md) gives ceilings strictly below achievable orders through twelve, using the witness obstruction below nine. The earliest candidate cap is thirteen, with $66\le M(13)\le70$ and $67\le n\le71$. In the minimum-marked host at that cap there are at least seven vertices of marked degree zero. Thus a spanning marked failure needs $C\ge14$.
* **Every six-constraint cover in the sense of 65 §1.** Suppose two blocks have ambient ranks $a,b\ge2$, $a+b=C+1$, and the remaining $s\le\min(a,b)-2$ points lie outside them. Suppose six specified bare pairs or triangles, each meeting both blocks, hit the union of every pair of tops by containment. The reduction in 65 forces, up to interchange, $a=b=p+1\ge8$ and $M(2p+1)=2M(p)+p+5$. The Lean theorem of 107 gives $M(2p+1)\ge 2M(p)+p+6$ for every $p\ge3$. This contradiction needs neither a degree cutoff nor the additional assumptions used in older partial exclusions. The reduction itself is a paper input. No implication from connectivity to such a cover has been proved.
* **The six-label weak link of 102.** At maximum bare count after minimizing marks, exclude a centre with one bare neighbour and six marked neighbours inducing the pentagon 012340 with pendant 05 and optional edge 25. The six compulsory pairs have second witnesses, and if present 25 has only the centre as witness. In precisely this setting 102, Equality §§2–3 gives $n+[25\text{ present}]\le7C-26\le M(C)$ using simultaneous projections and the full row count. This eliminates both placements in that configuration. It does not license the no-weak-edge hypothesis everywhere.
* **The first loss-nine case.** [LossNine](LossNine.md) gives $L\ge10$ at $C=13$ for every full record hit followed by the joint supported-link cover, and for every pair return covering all ambient-safe selections. This is a conclusion about the host even without a general two-rank gain of nine.

## 2. Global constructions and reusable outputs

Use $L_r$ for an achievable triangle-free order, $P_r$ for an achievable prepared order with the full two-edge data of 86. Each prepared order is achievable. Take maxima of bounds of the same kind. Use $1\le p\le q$, $q\ge3$ for the ordinary merge, two actual prepared inputs in increasing rank order for the double merge, and $3\le p\le q$ in the penultimate line.

| Bound | Source and scope |
|---|---|
| $P_{q+1}\ge L_q+4$ | 86, 110 |
| $P_{p+q}\ge L_p+L_q+p+1$ | 86, 110 |
| $P_{p+q}\ge P_p+P_q+p+2$ | 110, prepared graphs |
| $L_{q+3}\ge L_q+13$ | 69 |
| $M(p+q+1)\ge M(p)+M(q)+p+6$ | 107, Reuse §1, paper for unequal inputs |
| $M(b+12)\ge M(b)+77$ for $b\ge12$ | 106, Sixteen, paper with finite inputs |

The first two statements use ordinary Ramsey maxima as needed. One cannot transfer an arbitrary labelled graph's rows to a fresh maximum. In 107 expose a critical edge, using $p-1$ independent anchors in the exterior of its closed neighbourhoods. Two disjoint outer rows come from the other edge of a square, or two further neighbours at an endpoint of degree at least three in a graph without squares. The supply argument chooses a suitable edge. Remove two ends in each graph, match $p-1$ anchors, insert one refill vertex per match and eleven sites. The order change is $-4+(p-1)+11=p+6$. The 103 independent site selections have sizes distributed as $1,11,35,40,15,1$. Eighteen request extra restoration. In 0479 site 4 forbids the offending refill points even without site 3 or X. In 3469X that protection works on both sides since the matched anchor traces agree. For unequal inputs, shrink the second transversal on each side, choose anchor sets meeting each shrunken row exactly once and match those points. Site 1 protects the left first row and site 8 excludes the left mates needed for the right first row. This is one fixed matching and a simultaneous refill in the actual graph.

**Composition of 107 and 106.** The result of 107, Reuse §2 can be used on the right of 106 §2 at width two. In the notation there keep both pairs in their displayed order, $R_i,S_i$ as given. For indices 0 and 1 the offered endpoints for $R$ are $u_1,v_0$, respectively, and for $S$ are $v_1,u_0$. Check the off-end lists in 107. In particular $R_1=T\cup F_T$ misses $L_0=Y\cup C\cup\{4,7\}$ and $S_1=R\cup\{3\}$ misses $D_0=W\cup D\cup\{0,1,2\}$. These two checks go beyond the stated cross-row condition there. Each offered endpoint is nonadjacent to the corresponding special vertex ($4$ for $R$, $2$ for $S$). After avoiding both rows and the specified extra row, insert that special and the end of pair $i$ nonadjacent to it, even if the offer is taken. This proves the joint cap test. Thus, with $b=p+q+1$, given a left graph of order $m$ at $2\le a\le b$ exposing two induced edges and $a-2$ clear anchors, get a **prepared** graph of cap $a+b$ and order
$$m+M(p)+M(q)+p+6+a+2.$$
Both full anchor lists are available, so 106 gives closure on this new graph. This is a paper composition. It does not treat the eleven-site output alone as a frame of 110.

## 3. Two shores

Let $A,Z,B$ partition the host, with anticomplete unsignable shores of actual ranks $a\le b$, $j=C-a-b\ge0$, $t=|Z|$. Use the deficits $d(r)$ from the first row of [Domains](Domains.md) against $M(r)$, truncated below by zero and zero where no ceiling is used. From 94 §2,
$$ t\ge a+2+4j+\lfloor j/3\rfloor+d(a)+d(b)+[j=0]. $$
At zero slack any separator vertex is blocked on some shore, or the two increasing selections through it combine. Adjoining it there preserves rank and unsignability. This explains the last unit and applies equally to absolute ceilings. Thus the floors at $a=9,10,11$ are 26,22,18. At $a=12$ use 106 and $|A|\le59$. The bound becomes $19+4j+\lfloor j/3\rfloor+[j=0]$, hence at least 20.

Consequently **$t\ge16$** with no restriction on separator incidences. At sixteen we need $a=13$, $j=0$, and
$$
 M(b+13)=M(b)+m+14,\qquad |A|+|B|=m+M(b)-1,\qquad m=M(13).
$$
There is a full-order unsignable thirteen-domain, possibly after adding one blocked label. Hence $m\le71$, and applying 106 at $b+1$ gives $4\le\Delta(b+1)\le m-63$. Thus $67\le m\le71$. The shifted examples and order ceilings in 106, Sixteen §5 exclude $13\le b\le18$ (at 18 use the strengthened 133 there). [Width](Width.md) gives $M(b+13)\ge M(b)+86$ for $b\ge13002$ and reduces the possible equality to $68\le m\le71$, $19\le b\le12843$, with sharper limits for the smaller $m$.

If the smaller shore is a whole marked component of a minimum-marked failure the full domain just obtained has at most one vertex of marked degree below five. Its order would be at most 65 by [Domains §2](Domains.md), impossible. Thus **at least seventeen** separator vertices are needed in this case. This argument cannot be imported for an arbitrary shore by simply reusing marked degrees from the host.

## 4. Contacts to many pieces

At minimum marks take $k\ge2$ mutually anticomplete nontrivial marked components of actual ranks $a_0\ge\cdots\ge a_{k-1}$. They are unsignable by erasing one sign. For **each tuple of tops** let $X$ be their combined external neighbourhood. Set $R=\sum a_i$, $h=C-R$. Exterior points off $X$ can take the tuple and have rank at most $h$. At $h=0$ all exterior points lie in $X$ and at least one exists by merging. Adjoin one such point to a component on which it is blocked, as in 94 §3. Thus the sum of component orders can be charged one extra unit against ceilings valid with one added point. If $h>0$, merging the unused rank with $R$ pays at least two extra units after bounding the noncontacts by $M(h)$.

Put $U(r)$ equal to the second row of [Domains](Domains.md) or any smaller valid Ramsey ceiling at $r<C$. With $d'(r)=(M(r)-U(r))_+$ and zero when no ceiling is used, the prepared tree of 94 and 110 yields
$$
 |X|\ge k+\lfloor k/2\rfloor+
 \sum_{i<k}\big(\operatorname{popcount}(i)a_i+d'(a_i)\big).
$$
Indeed the tree has $k-1$ ordinary bonuses and $\lfloor k/2\rfloor-1$ further prepared bonuses, then one for the host order and at least one for the preceding argument. Its splits at the largest power of two strictly below the length charge the rank of each right child. For a weight $w$, a uniform lower charge is
$$
 \min(9w+14,10w+9,11w+4,12w+1,13w+1,14w).
$$
This gives 16,57,163,422 for $k=2,4,8,16$ respectively before improvements. At two, the proof of §3 applies also with $X$ in place of the separator, charging the noncontacts by a separate merge. In particular at least seventeen contacts are required.

**Four components require at least 69 contacts.** Put $y=a_2$, $z=a_3$. The weight-one contribution of $a_1$ is at least $\max(13,y)$. The tree gives
$$
 |X|\ge6+\max(13,y)+y+d'(y)+2z+d'(z).
$$
For $y\ge21$ this already gives at least $6+42+25$. Alternatively use a fresh extremizer at $y+z$, keeping the ordinary first pair. Merge by the ordinary rule since this fresh input need not be prepared. It costs one prepared bonus, but gains the full order difference. This gives
$$
 |X|\ge5+\max(13,y)+y+z+L_{y+z}-U(y)-U(z).
$$
At $h=0$ apply the ceilings to the one enlarged component and the other three unchanged, regardless of where the blocking label lands. At $h>0$ the merge of unused rank more than pays for that unit. Over $9\le z\le y\le20$ use
$$
 U(9\ldots20)=(25,36,48,59,65,79,94,109,122,134,147,160).
$$
The last four entries come by continuing the 108 degree inequalities, as recorded in [check.py](check.py). With $d'$ replaced by the weaker $(L-U)_+$, the maximum of these two tests has minimum 69, attained numerically only at $(z,y)=(12,19),(15,16)$. This is a necessary bound and gives no example attaining it.

## 5. The spanning case

The actual host still matters after the global merges. At minimum marks an expensive thick edge exists in each nontrivial marked component by 78. Write $k_v=d_v-\alpha(G[N_{\rm marked}(v)])$. Expense is $k_x+k_y>\Delta_2(C)$. It does not bound a deletion cost from above.

**Packing.** Fix one maximum independent subset of the marked neighbours at every vertex and delete the rest of its closed neighbourhood as a row. For $T_b=\{v:k_v\le b\}$ a longest list whose later entries avoid earlier rows has length $j$. Reversal restores the list. For nonempty $T_b$ use 94 (3),
$$ 1+\Delta_j(C)\le (b+1)j,\qquad |T_b|\le(b+4)j-1-\Delta_j(C). $$
The first test holds also for every prefix. Use the payment $L_i+\min(i,C-i)+1$ for $\Delta_i(C)$ where $i<C$ and the larger rank is at least three. The following values use the §2 bounds and checked positive inputs, with the earlier 94 controls as the small seeds.

| $b$ | From cap | Forbidden prefix | Ceiling for $|T_b|$ |
|---:|---:|---:|---:|
| 4 | 14 | 7 | 18 |
| 5 | 23 | 12 | 34 |
| 6 | 38 | 20 | 60 |
| 7 | 58 | 31 | 90 |
| 7 | 59 | 30 | 89 |

These bound cheap rows from above. They do not supply any. At thirteen the 108 ceilings give $\Delta_2\ge8,\Delta_3\ge15,\Delta_4\ge23$. Thus length three is forbidden for $b=4$, giving $|T_4|\le7$.

**On one remainder.** Choose a full hit and a cover as in [LossNine](LossNine.md), or optimize support loss by [Returns §1](Returns.md). Let the result have order $n-L$ and cap $C-j$. A site construction returning $h$ ranks with gain $g$ and deleting $x$ additional points must satisfy
$$ L+x\ge1+\Delta_{j-h}(C)+g\qquad(h<j). $$
For $h=j$ and $L+x\le g$, use the mark count after trimming. For 109's literal rows this gives $D+5(g-L-x)\le h\sigma$ for lost marks $D$ and marked spokes $\sigma$. [Returns §§3–5](Returns.md) combines exact owners, joint erasure and stronger original density. In a spanning minimum-marked failure, four safe roots at $(j,L)=(2,9)$ require at least **28 or 23** surviving marked spokes when a feasible repeated assignment has $x=2$ or 3 respectively. At $(3,14)$ and $x=3$ the analogous floor is **21**. These statements condition on the actual assignment. For three copies the exact rounding preserves restoration and introduces no new marks. Literal incidence coverage alone can fail even at the proposed cap. The two-copy and three-copy tests do not decide arbitrary rewiring.

**Several pairs.** Under the additional no-weak-edge hypothesis, take a union of whole triangle components with $s$ supported vertices and $D$ two-tip edges. By 103 the maximum expensive matching size $\nu$ satisfies $(C+2)\nu\ge2s$ and $(2C+11)\nu+2D\ge6s$. The star bounds give $\Delta_3\le3C-14$, and $\Delta_4\le4C-19$ if $D=0$. At zero doubles some link contains three disjoint expensive edges. Their endpoints form one safe selection. Use their actual ambient rows $X_e$ with losses $\lambda_e$, deleting the ends, tips, bare contacts and exterior link covers. For any two or all three, write $c$ for the number of common neighbours of the selected endpoints, and call a cross edge active if some tip survives the row union. Returning $2t$ roots costs at most
$$
 \sum_e\lambda_e-(t-1)c+\sum_{uv\ {\rm active}}(|N(u)\cap N(v)|-c-2).
$$
Each active crossing includes each endpoint in the opposite row, paying twice. Then delete the still unpaid tips, counting duplicates only once. This is 103, Pairs (1). Intrinsic rows can lose those two repeated memberships. Check them again before using this price. No proof forces the right side to be at most $\Delta_{2t}$.

## 6. The missing implication

Fix even a connected spanning minimum-marked component. We have $C\ge14$. Choose an expensive edge and the full record family. The joint deletion produces the required smaller cap, but its loss can exceed the available Ramsey gain. The new results force extra structure when it is cheap. They do not force any choice to be cheap.

The first missing step on this route is a **selection theorem**. On at least one actual support system, force a return of loss at most $\Delta_j(C)$, or roots, deletions and restorable rows violating the smaller-cap or marked inequalities above. A useful next test is to couple the three expensive pairs of 103 at zero doubles to the witness expansions of 99, retaining the repeated memberships or paying for their loss. A proof would still have to handle two-tip and weak edges and the nonspanning case. A direct global construction of order $M(C)+1$ at cap $C$ from the failure data would also suffice. Neither a separator nor a six-constraint cover has been forced. The unrestricted comparison within the $K_4$-free class remains open, independently of numerical endpoint prices and of graphs containing $K_4$.
