# Surplus and returns on the same labels

Use the hypotheses and notation of [the report](README.md). The order tests use the original host and comparison below $C$. Minimum marks enters when we infer incidence rank, exclude the all-triple case or use link nonbipartiteness. All returns delete actual vertices and use the new intrinsic markings on the induced remainder.

## 1. Summing stars over triangle tips

Take a nonempty union $A$ of whole triangle components. Put $W=\sum_{e\in A}m_e$ and
$$
 V=\sum_{e\in A}m_e(m_e-3)
   =3(P-D)+D+\sum_{e\in A}(m_e-3)_+^2.
$$
Write $d_x$ for the **total host degree**. For oriented $xy$ let $a_{y|x}$ be the independence number on the marked neighbours of $y$ outside $N[x]$. Define
$$
 D_*=\sum_{xy\in A}m_{xy}(2C-d_x-d_y),\qquad
 F_*=\sum_{(x,y)}\ \sum_{z\in N(x)\cap N(y)}
             (a_{y|x}-m_{yz}+1).
$$
Oriented sums have both orders of each edge in $A$. Every summand is nonnegative. Indeed all tips of $yz$ except $x$ are marked neighbours of $y$ outside $N[x]$, and form an independent set by $K_4$-freeness. This uses the other edge of the very same triangle.

**Star inequality.** For $1\le r\le\min_{e\in A}m_e$ and $r+1\le C$, at a first failure
$$
\boxed{
 2W\big((r+1)C-(5r+3)-\Delta_{r+1}(C)\big)
 \ \ge\ 2(2r+1)V+(r+1)D_*+rF_*+\Omega_r.} \tag{1}
$$
Here $\Omega_r\ge0$ is defined below. Comparison follows if even the inequality with $\Omega_r=0$ fails.

Fix $(x,y)$, put $m=m_{xy}$ and select any $r$ of its $m$ tips as leaves $I$. Return $x$ and $I$. As in 78, Returns (5), delete $N[x]$ except the $m-r$ unused tips. For each $z\in I$ also delete its exterior contacts except an independent marked set of size $a_{z|x}$ outside $N[x]$. This last deletion costs
$$
 c_{z|x}=d_z-1-m_{xz}-a_{z|x}.
$$
Let $\eta$ be the sum of these exterior costs minus their union size, maximizing overlap for this choice of leaves. The tips are independent. The unused ones see no leaf. The retained contacts at each root are independent with marked spokes. No common tip of a returned edge survives. Every ambient-safe selection remaining can take the star, including every intrinsically safe selection there. Smaller-cap comparison gives
$$
 \Delta_{r+1}(C)\le d_x-m+r+\sum_{z\in I}c_{z|x}-\eta.
$$
This counts the roots in the loss and cancels the one from $n=M(C)+1$.

Average over the $r$-subsets for each orientation, multiply by $m$ and sum, putting $\Omega_r=\sum_{(x,y)}m_{xy}\mathbb E\eta$. In the leaf sum the coefficient of $c_{z|x}$ is $r m_{xz}$ because all $y$ completing $xz$ appear in $A$. We get
$$
 2W\Delta_{r+1}\le
 (r+1)\sum_{xy\in A} m_{xy}(d_x+d_y)
 -2(r+1)\sum_{e\in A}m_e^2
 -r\sum_{(x,y)}m_{xy}a_{y|x}-\Omega_r.
$$
The last oriented sum is $F_*+2\sum_e m_e(m_e-1)$ by counting the same triangles at $yz$. Substitution gives (1).

Minimum marks implies $P-D\ge0$ by incidence rank. If $D>0$ this already gives $V>0$. For $D=0$ the all-triple system is excluded by 82, or by the source theorem in [Wheel](Wheel.md) applied at equality. Consequently
$$
 \Delta_3(C) \le 3C-13-\left\lceil\frac{5V}{W}\right\rceil
 \le 3C-14. \tag{2}
$$
This improves the general $3C-13$ ceiling from 78 in the no-weak case, without requiring that all multiplicities be at least three. If $D=0$ also use $r=3$ to get $\Delta_4(C)\le 4C-18-\lceil7V/W\rceil$. For large multiplicities (1) permits larger returns. The tests concern the actual gaps. They do not assert new lower bounds on those gaps.


## 2. Joint records give specific expensive edges

Let $I_x$ be any maximum independent set among **all** marked neighbours of $x$. Put $f_x=|I_x|$, $k_x=d_x-f_x$, $U_x=N[x]\setminus I_x$. Thus $|U_x|=1+k_x$. Write $x\to y$ for $y\in I_x$. A marked edge is expensive at $k_x+k_y>g=\Delta_2(C)$ and cheap otherwise.

For a marked pair $xy$ write $n_i$ for the number of tips in exactly $i$ endpoint rows. Returning the pair off the union of the rows and the $n_0$ missed tips gives
$$
 1+g\le 2+k_x+k_y-|U_x\cap U_y|+n_0.
$$
Indeed no bare contact, link edge or two-root tip can obstruct this return. On a cheap edge, $x\to y$ puts all tips in $U_x$, so the intersection has size at most one. A reverse arrow is impossible by thickness. Thus $x$ itself is in the intersection, $k_x+k_y=g$ and $y\to z$ for every tip $z$. This is 78's propagation rule. In particular an all-cheap triangle is cyclically directed with all costs $g/2$ or has no arrows.

**Defect charge.** If $z$ is a tip of $xy$ and $x\to z$, $y\to z$, then the spoke from the more costly endpoint to $z$ is expensive, both spokes at a tie. Indeed let $k_x\ge k_y$. If $xz$ were cheap then $z\to y$ by propagation. The mutual edge $yz$ would have to be expensive, contrary to $k_y+k_z\le k_x+k_z$. This argument imposes no threshold on $xy$.

Here is the consequence for 79 §3. For any nonempty safe $j$-set $S$ and any prepaid labels $H$ outside $S$, delete
$$
 L_0=H\cup\bigcup_{x\in S}U_x,\qquad L=|L_0|.
$$
In the remaining graph take the family of **intrinsically safe** $(C+1-j)$-sets. For each member $T$ record every point of $T$ completing at least one edge of $S$. The record is nonempty. In $S\cup T$ there is no bare edge and no triangle with exactly one root since all retained contacts are in the corresponding $I_x$. The cap forces some triangle with two roots. On **each** such triangle the tip charges an expensive spoke by the defect charge.

Every hit on these records costs at least $\Delta_j(C)+1-L$ labels. Indeed any further removal lifts intrinsic safety to the pre-removal graph. After a hit, smaller-cap comparison at $C-j$ applies. Equivalently, whenever $L\le\Delta_j(C)$ one can find $\Delta_j(C)+1-L$ distinct unpaid tips, each with its own surviving joint witness even after the earlier chosen tips are deleted. At each step more than $M(C-j)$ labels remain before selecting that tip. The expensive edges are distinct, though they can share roots. If $G[S]$ uses only edges in $A$, every charged spoke belongs to $A$.

* On a safe four-cycle, prepay two distinct common neighbours of all four roots. For each root $s$, both adjacent roots paired bijectively with these two labels give two disjoint link edges. Hence $U_s$ spends at least two of its $k_s$ contact deletions inside the six labels, so $L\le\sum_s k_s-2$. Either this deletion already gives the lower cap, or each surviving record charges an expensive spoke. In particular at four costs of five and $\Delta_4\ge18$ at least one such tip is forced. If neither spoke can be expensive on any unpaid defect then the saving of three in 79 (3) follows. We never infer a full joint hit from separate hits.
* On a cheap edge $xy$ with no arrows, both endpoints and every $n_2$ tip are duplicated in the two rows. Taking $S=\{x,y\}$ and $H=\varnothing$ gives at least
  $$
  1+g-k_x-k_y+n_2 \tag{3}
  $$
  distinct $n_0$ tips with witnesses, each charging the more expensive end. In fact the witnesses are genuine for erasing $xy$ since no other marked edge can turn bare under this erasure in the no-weak case.
* On any odd wheel whose spokes and rim are cheap there are no arrows on the wheel. An arrow would propagate to cyclic triangles all around it with alternating spoke directions. Each spoke therefore has $n_2\ge2$, so needs three further tips by (3). Its multiplicity is at least five. If the five spokes of a pentagonal wheel lie in a tight source with at most nine doubles, some wheel edge is expensive. Otherwise the spokes cost at least ten positive excess units inside the source, impossible by the source degree count. The expensive edge may be on the rim, outside the source but in the same triangle component.


## 3. Surplus and a matching on those same triangles

Let $R$ be the endpoints of **any maximal matching** of expensive edges in $A$, of size $t$. Write $T_i$ for the number of triangles of $A$ with $i$ vertices in $R$. All triangles counted by $T_0$ are cheap. Let $Z$ be the cyclically directed ones among them, counted by number, and let $E_0$ consist of the unoriented edges of $A$ outside $R$ with neither arrow. Set
$$
 Q_0=\sum_{xy\in E_0}(1+g-k_x-k_y),\qquad
 L_R=\sum_{x\in R}e(G[N_A(x)]).
$$
Then
$$
\begin{aligned}
 T_1&\ge3(T_0-Z)+Q_0,\\
 3|A|+P-D+Q_0+5T_2+9T_3
    &\le4L_R+3Z\\
    &\le 2Ct(2C-g-1)+3Z . \tag{4}
\end{aligned}
$$

In fact every triangle counted by $T_0-Z$ contributes an $n_2$ tip on each of its edges. By (3) the required extra tips all lie in $R$, since they charge expensive spokes and $R$ covers those edges. No two charges give the same triangle, as it has a unique edge outside $R$. This proves the first inequality. For the second use $L_R=T_1+2T_2+3T_3$ and $3\sum T_i=3|A|+P-D$. Finally $2e(G[N_A(x)])=\sum_{xy\in A}m_{xy}$ with $x$ fixed. Each tip set is independent among the marked neighbours of $x$, so this is at most $d_A(x) f_x\le C(C-k_x)$. Sum in matched pairs.

In (4), $T_2+T_3\ge\sum_{e\ {\rm matched}}m_e$ since no triangle contains two disjoint edges. The correction $Z$ vanishes for odd $g$ and otherwise uses only vertices of cost $g/2$, so may also be bounded by 94 (3) when its prefix test applies. In particular for odd $g$,
$$
 3|A|+P-D+Q_0
   \le \big[2C(2C-g-1)-10\big]t
$$
with $15$ replacing $10$ at $D=0$. For either parity [Matching](Matching.md) gives further bounds for a **maximum** matching without any $Z$ correction. All incidence and cost data here are from $G$.
