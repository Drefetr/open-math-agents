# 123 · The double crossing needs bare tips on both arms

**Paper theorem.** In the loss-19 double crossing of [NineTenTen §§4–5](NineTenTen.md), with the nine outside the double, each ten has a private exclusive **bare at its outer root and witnessing the opposite crossing**. This holds simultaneously, for every joint choice of the minimum ambient rows. In particular the configuration is excluded if either outer root has no bare neighbour.

The further alternative is restrictive. Either a marked private exclusive sees the hub, or both tens have four tips, each has exactly one private exclusive, and the four nonhub tips left after the two cross incidences in §4 see every surviving tip of $ef$. The proof below does not exclude both bare arms.

## 1. Fix all labels before reopening

Use the minimum-marked first failure, no weak edges and spanning zero-double family of the [main report](README.md). The new argument uses at least three tips on the particular marked edges specified below. All edges in triangles connected to a chosen pair by triangles sharing edges belong to the family. Work with
$$
 A=ad,\qquad B=be,\qquad D=cf,\qquad
 (\lambda_A,\lambda_B,\lambda_D)=(9,10,10)
$$
in a link with hub $h$. In the three two-row tests together the active crossings are $ab,bc,cd,ef$. Write $X_i$ for the fixed rows, $R$ for the exterior of all three and $Z_{ij}=R\cap T_{ij}$ for common tips in $R$. The full union costs 19 and the $A,B$ and $A,D$ unions each cost 15.

Put $T=T_{be}\setminus\{h\}$, $U=T_{cf}\setminus\{h\}$, $V=T_{ad}\setminus\{h\}$. Let $P_e,P_f$ be the private exclusive labels at $e,f$. By the two tight unions and the absence of excess repetitions in [NineTenTen §4](NineTenTen.md),
$$
\begin{aligned}
 X_A&=\{h,a,b,c,d\}\cup V,\\
 X_B&=\{h,a,b,c,e,f\}\cup T\cup P_e,\\
 X_D&=\{h,b,c,d,e,f\}\cup U\cup P_f.
\end{aligned}
$$
These five private sets are pairwise disjoint, $|V|=4$, $|T|+|P_e|=|U|+|P_f|=4$ and each $P$ has size one or two. In particular $P_e$ misses $b$. The unit costs at $a,d$ and double costs at $b,c$ are essential to this accounting.

For $p\in P_e$, [NineTenTen §5](NineTenTen.md) forces either a bare spoke $ep$ with $p\in T_{cd}$, or a marked spoke with
$$
 p\notin T_{ef}\cup T_{cd},\qquad
 v\in Z_{ef}\cap N(p),\qquad z\in Z_{cd}\cap N(e)\cap N(p),\qquad
 w\in R\cap N(p)\cap N(z)
$$
for some $v,z,w$. In particular $p$ misses $f$ in both cases. If marked, $p$ misses $c,d$ too, since $p,z$ are outside the rows of $c,d$ and adjacent. Reflect by $(a,d)(b,c)(e,f)$ throughout. The witness $w$ matters in deriving this alternative. The deletion below uses the resulting $z$ and does not ask $w$ to survive a further restriction.

## 2. A contact forced by the third tip

Suppose $|P_e|=2$ and a marked $p\in P_e$ has partner $p'$ which either sees $p$ or is bare at $e$. Then
$$
                       T\subseteq N(z),\qquad N(p)\cap T=\varnothing. \tag{1}
$$
In fact $z$ misses $p'$ by clique exclusion at $ep$ in the first case and by bareness in the second. The edge $ez$ is marked by $p$ and belongs to the family: $ep$ has the triangle $epv$ meeting $ef$, and $epz$ meets $ep$. All tips of $ez$ lie in $X_B$ since $e$ has an independent neighbourhood on $R$. Neither $a$ nor $c$ sees $e$ by triangle freedom in the hub link. The point $z$ misses $h$ by clique exclusion at $cd$, misses $b$ by the $be$ row, and misses $f$ by the $cf$ row. Only $p$ and the two members of $T$ remain. All three are needed. The last assertion follows by clique exclusion on $ez$.

## 3. Reusing two sites of the tip group

Assume all of $P_e$ is marked at $e$. Keep the induced exterior
$$
                         Y=R\cup T\cup P_e
$$
of $X_A\cup X_D$. Define the following disjoint classes in $Y$:
$$
 H=Y\cap T_{cd},\quad Q=T\setminus H,\quad
 E=(N(e)\cap R)\setminus H,\quad B_0=(N(b)\cap R)\setminus H.
$$
These four classes are independent. The last two are disjoint by deletion of $T_{be}$ on $R$. Split $P_e$ into $P,S$. If independent, take $P=P_e$ and $S=\varnothing$. Otherwise take one point in each. By (1), $S$ is anticomplete to $Q$.

Use the fifteen-site graph of [Twenty §1](../../JointRepair/Twenty.md), with symmetric neighbour masks in order starting at zero
~~~text
10770 17697 6472 26244 16833 706 9268 6200 8214 4137 4170 16517 1668 329 2074
~~~
and these site neighbourhoods for the old classes.

| Class | Sites |
|---|---|
| $E$ | 6, 7 |
| $B_0$ | 2, 4, 5 |
| $H$ | 8, 9, 10, 11 |
| $Q$ | 12, 13, 14 |
| $P$ | 0, 3 |
| $S$ | 12, 14 |

The new step is to place the second endpoint of an adjacent private pair on **two of the common-tip sites**. Each group is independent and the only shared sites see $Q\cup S$, independent by (1). Thus no new triangle is created. Every site edge and every new spoke is bare.

For a safe selection let the old part hit a class if it meets it. Write the class symbol also for that Boolean. The maximum compatible independent site count is bounded by

| Condition | Bound |
|---|---|
| $Q$ hit | $4-H$ |
| $Q$ missed, $H$ hit | $3+[\neg B_0\ \lor\ (\neg E\land\neg P\land\neg S)]$ |
| $Q,H$ missed | $4+[\neg B_0]+[\neg E\land\neg(P\land S)]$ |

Here is the host restoration, including the middle edge $bc$. The old part is intrinsically safe in $Y$, hence ambient-safe. Always return $a,d,f$, and return $c$ if $H$ is missed. These are the two paid pairs with the only active crossing $cd$ handled.

When $Q$ is missed and $B_0$ is missed, add $b$. Its only selected contacts are in $H$, independent with marked spokes (via $c$). No member of $H$ sees $a$ or $f$ by the paid pair rows. If $H$ is hit we omitted $c$, so even the crossing $bc$ causes no problem.

When $H,Q,E$ are missed and $P,S$ are not both hit, add $e$. Its selected contacts lie in an independent part of $P_e$, with marked spokes. These contacts miss $b,c,d,f$, and $ae$ is absent by triangle freedom at the hub. Thus both extra roots can be used simultaneously when called for. When $H$ is hit and $Q,E,P,S$ missed, add $e$ to $a,d,f$ if needed. Its only selected contacts are then in $H$, independent and marked at $e$ by the original row on $R$ or via $b$ on $T$. They miss $a,f$, and $de$ is absent. Indeed the opposite-arm witness supplies a point of $Z_{cd}\cap N(e)$, which would make $de$ active outside $X_A\cup X_B$ if that edge existed. In this case only one extra root is needed.

This pays the table in every case. Keeping $Y$ and adding the fifteen sites restores order $n$, preserves the cap and loses marks, including $ad$. This contradicts minimum marks. Therefore some $p_e\in P_e$ is bare at $e$ and witnesses $cd$. The reflected proof on the other tight union gives $p_f\in P_f$ bare at $f$ witnessing $ab$.

## 4. Coupling the two remaining bare contacts

Fix these witnesses simultaneously. They lie in the opposite tight exteriors, so the old neighbourhoods in the following counts really are independent.

* $p_f$ sees at least two members of $T$ and at least two members of $V$. For the edge $bp_f$ the only possible tips are $a$ and $T$. Indeed $p_f$ is outside $X_B$ and sees neither $h$ (clique exclusion at $ab$), $c$ (exclusivity), nor $e$ (bareness at $f$). Also $b$ misses $P_e$. Likewise the tips of $ap_f$ lie in $\{b\}\cup V$ by $X_A$, since $p_f$ misses $d$ by the paid $ad$ row. Both edges lie in the triangle on $ab$.
* Similarly $p_e$ sees at least two members each of $U,V$. In particular
$$
 |N(f)\cap T|\le |T|-2,\qquad |N(e)\cap U|\le |U|-2. \tag{2}
$$
The two or more neighbours of $p_f$ in $T$ miss $a$ by clique exclusion at $bp_f$, and miss $f$ by bareness. Likewise its neighbours in $V$ miss $b$. The reflected statements hold as well.

Call a private exclusive on either arm exceptional here if its spoke is marked and it sees $h$. The following dichotomy uses **both** bare tips.

### No exceptional label

In the marked link at $e$ delete $f$. Use as one shore $\{h\}\cup T$ together with any marked private exclusive at $e$. The other shore consists of $b$ and the old marked contacts off $X_B$. Those contacts are independent and miss $b$ since all tips of $be$ were paid. If a marked private exclusive $q$ also occurs, (1) with bare partner gives $q$ no neighbour in $T$ and by assumption none at $h$. It misses $b$, and the bare partner does not occur in the marked link. The only other possible row vertices $a,c$ miss $e$. Apply the reflected bipartition at $f$ after deleting $e$.

Every one of the four pairs of shore colours must occur on tips of $ef$. If some pair were absent, flip the bipartitions so that the missing pair is $(+,+)$. Sign all marked spokes at $e,f$ by these colours and $ef$ positive. Every touched triangle has both signs, contradicting minimum marks by the partial-signing erasure of [111 Returns §4](../111-synthesis/Returns.md). The private exclusives miss the opposite root, so the mixed colour pairs require
$$
              x\in T\cap N(f),\qquad y\in U\cap N(e).
$$
By (2), $|T|=|U|=3$, each of $x,y$ is unique, and **both private sets are singletons**. Put $T_0=T\setminus\{x\}$ and $U_0=U\setminus\{y\}$. Then
$$
\begin{array}{c|c}
\text{points}&\text{all required neighbours}\\ \hline
p_f,\ y&T_0\\
p_e,\ x&U_0\\
\text{each }v\in Z_{ef}&T_0\cup U_0 .
\end{array}
$$
For example $v$ and $y$ are outside $X_B$ and see $e,f$. Their common neighbours with $e$ must lie in $X_B$. They miss $b$ since the $be$ tips are paid, and miss $h,x$ by independence of the tips of $ef$. Only $f$ and the two points of $T_0$ remain. All are required. Reflect for $x$ and $U_0$.

There are at least two different $v$ here. Pay all of $Z_{ef}$ on $R$ and use two sites at $b,c$ for the remaining path. [Surrogates (3)](../../JointRepair/Surrogates.md) gives $19+|Z_{ef}|\ge3+\Delta_4\ge21$. Thus the last row requires at least eight actual incidences on one common exterior.

### An exceptional label

By reflection let it be $q\in P_e$. Then $P_e=\{q,p_e\}$ and $|T|=2$. Both points of $T$ see $p_f$ by (2)'s proof and see $z$ from the supported opposite-arm witness for $q$ by (1). They miss $a,f,q$. They also miss $c,d$, since $z$ and both points of $T$ lie outside $X_D$ and $X_A$, and $z$ sees $c,d$. In particular neither is a tip of the middle crossing or either outer path edge. The vertex $q$ sees $h,e$ and misses $b,c,d,f$. Its edge to $h$ therefore needs at least one further tip outside the six roots even if $q$ sees $a$. This arm cannot be treated by the preceding bipartition without checking the extra edge to $h$.

## 5. Verification and limit

The only finite input newly checked is the positive fifteen-site assignment. [double_sites.py](double_sites.py) checks symmetry, absence of loops, independent neighbourhoods, the shared group and all independent subsets by direct enumeration. For each hit pattern it forbids the union of the corresponding groups and compares the maximum remaining list with the restoration count. Run from this directory with Python 3.10 or later, assertions enabled.

~~~text
python -B double_sites.py
independent site sets 366
hit patterns 64 slack counts [(0, 56), (1, 6), (2, 2)]
~~~

The proofs are on the host and use the actual four unions. No new Lean result, exhaustive graph exclusion or unproved site optimality is used. The two tight unions are needed for the conclusion on **both** private sets. When the nine participates in the double, the second tight union is unavailable in general. Even with the nine outside, the remaining bare contacts obstruct the marked-label restoration: a selected bare tip can block $e$ despite being the only selected private point. Neither alternative of §4 has been ruled out.
