# A common rank after arbitrary small restorations

The low-deficit cover in [ReservedCopies](ReservedCopies.md) has a consequence from Ramsey order alone. In a narrow band above the threshold there is a maximum of a restricted problem that stays maximum under **every** small restoration. There is also a linear cost for larger improvements, up to the point where the cover can intervene. Neither the sets in the cover nor their union need be safe.

## 1. The finite statement

Use a four-clique-free graph $G$ of order $n>M(C)$ and safe rank $C$ at the least failing cap. Here $M(c)$ is maximum triangle-free order at independence at most $c$. Delete $k$ vertices to get $H$. Freeze the forbidden pairs and triples of $H$ throughout, and write $d(S)=C-|S|$ for a safe set. Suppose all inclusion-maximal safe sets with $d<b$ are covered by $A_1,\ldots,A_q$ at allowance $h\ge0$, meaning
$$
                   |A_i-S|\le d(S)+h
$$
for at least one $i$. This holds for every safe set with $d<b$ by maximal extension, since adding a point cannot increase $|A_i-S|-d(S)$.

Take positive integers $j,L$ with $L\ge2$, $b\ge1$, $b+j\le C$. Use **any** $Z\subseteq V(H)$ satisfying
$$
 |A_i\cap Z|\ge b+h+Lj\quad\text{for every }i,\qquad
 k+|Z|<n-M(C-b-j).                                             \tag{1}
$$
Write $z(S)=|S\cap Z|$. Then there is an inclusion-maximal safe $T$ in $H$ with
$$
 a=d(T)\in[b,b+j-1],\qquad t=z(T)\le L(b+j-1-a).
$$
For **every** safe $U$ with $z(U)\le Lj$,
$$
                 L(|U|-|T|)\le z(U)-t.                         \tag{2}
$$
In particular every restriction allowing at most $t+L-1$ points of $Z$ has rank at most $C-a$. Keep $T\cap Z$ and restore any fewer than $L$ further points of $Z$. The frozen rank is then **exactly** $C-a$ in every such domain. All optima there with at most $t$ points of $Z$ use exactly $t$.

**Proof.** By smaller-cap comparison $H-Z$ has intrinsic rank greater than $C-b-j$. A safe selection there remains safe in $H$, even if new bare edges arose in the deletion. Every safe set with $z\le Lj$ has $d\ge b$, since otherwise it misses at least $b+h$ points of every set. In this domain minimize
$$
                            Ld(S)+z(S).
$$
The first selection bounds the minimum by $L(b+j-1)$, giving the claimed ranges and (2). Since $t\le Lj-L$, a one-point addition stays in the domain and strictly improves the objective. Thus $T$ is maximal in the full $H$. The rank assertions follow by integrality. No comparison is applied to a frozen restriction. Only the initial witness uses intrinsic rank in $H-Z$.

Consequently, to gain $p$ points over $T$, for $1\le p\le a-b+1$, **every** safe set must use at least $t+Lp$ points of $Z$. Indeed $t+Lp\le Lj$ in that range. In particular a set of deficit $b-1$ must also pass the cover boundary $z>Lj$. A deletion that forces an optimum outside the cover therefore controls all improvements from the same base, including ones changing arbitrary numbers of vertices off $Z$.

## 2. Exchanges in the full remainder

For any safe $U$ let $c=|(T-Z)-U|$ and $w=|(U-Z)-T|$. If $c-w<(L-1)(j-t/L)$ then
$$
             z(U)\le Lj,\qquad
             (L-1)(z(U)-t)\le L(c-w).                           \tag{3}
$$
Indeed if $z(U)>Lj$, trim only points of $Z$ down to $Lj$. Applying (2) gives $c-w\ge (L-1)(j-t/L)$, impossible. Now substitute $|U|-|T|=w-c+z(U)-t$ into (2). In particular each gain of $p$ points for $1\le p\le a-b+1$ costs at least $(L-1)p$ **net** points off $Z$. This follows from (3) and $z(U)-t\ge Lp$ when its hypothesis holds. Otherwise use $j-t/L\ge a-b+1$. This counts even replacements by entirely different sets off $Z$.

There are also many nearby escapes. Choose independent labels off $T\cup Z$ with disjoint neighbourhoods in $T-Z$, avoiding $N_H(T\cap Z)$. For label $x$ fix a minimum transversal $D_x$ of its blockers on $T$ (bare neighbours and pairs completing triangles). It is nonempty by maximality and lies off $Z$. For any sublist $B$ with
$$
                     c=\sum_{x\in B}|D_x|\le j
$$
insert $B$ and delete those transversals. Extend arbitrarily to a maximal safe $S$ in $H$. As in [ConditionalDepth](ConditionalDepth.md#4-the-inexpensive-case), each deleted point retains a private blocker, and each unused label retains its original blocker. Thus the exact omissions on $T$ and the exact trace on the label list survive.

For this exchange conclusion strengthen the first half of (1) to
$$
                       |A_i\cap Z|\ge b+h+Lj+2j.                 \tag{4}
$$
Then every such extension satisfies
$$
 b\le d(S)\le b+2j-1,\qquad
 |A_i-S|-d(S)-h\ge L+j.
$$
Indeed $d(S)+z(S)\le a+t+c-|B|$ and $a+t\le b+L(j-1)$. Subtraction gives the margin, so coverage forces $d(S)\ge b$. The upper bound follows from the size after insertion. The rank theorem and (3) require only (1).

## 3. The scale at the tight opening

Take $k=C$, $b=\min\{s:M(s)>C\}$, $0\le h\le b$ and $1\le q\le C^{1/2-\epsilon}$ for fixed $0<\epsilon<1/2$. For sufficiently large $C$ put
$$
 j=\lceil K\sqrt{qb\log C}\rceil,\qquad L=\lfloor b/j\rfloor .
$$
By [Ramsey growth](RankLoss.md#1-the-price-through-a-vertex), $b=\Theta(\sqrt{C\log C})$, $j=o(b)$, and $L\to\infty$. Use any $b+h+Lj+2j$ points per set, assuming each set has that size, and take their union. Then $|Z|\le4qb$. For a sufficiently large constant $K$, $M(j)>4qb$. Disjoint union gives
$$
 n-M(C-b-j)>M(b)+M(j)>k+|Z|.
$$
Thus either a maximal selection already escapes below $b$, or the common rank theorem holds for **every** such choice. No assumption on individual Ramsey jumps enters.

In the latter case every prescribed region of size at least $\eta n$ for fixed $\eta>0$ supplies $\exp(\Omega_\epsilon(j))$ escaping maximal selections at one common pair $(d,z)$ with $b\le d<b+2j$, all with margin at least $L+j$. They differ pairwise on $\Omega(j)$ points of $T$ and $\Omega_\eta(j/\log C)$ points in the region. Constants may depend on both fixed parameters.

Indeed $|Z|+|T|+C t=o(n)$ by the displayed scales. Every neighbourhood is safe, so total incidence on $T$ is at most $C^2$. A positive fraction of the region remains eligible with at most $O_\eta(\log C)$ neighbours on $T$. Group the prices $|D_x|$ dyadically in $[v,2v)$ and keep a largest group. Greedily enforcing independence and disjoint neighbourhoods drops $O_\eta(C\log C)$ candidates per choice. This leaves a list of length $m=\Omega_\eta(C/\log^3 C)$. Take sublists of size $s=\lfloor j/(2v)\rfloor$. By the subset packing in [ConditionalDepth](ConditionalDepth.md#4-the-inexpensive-case) at least $2^{-s}(m/s)^{s/2}$ sublists with pairwise intersections below $s/2$ are possible. Here $\log(m/s)=\Omega(\log C)$, giving the stated exponent and separations. Keeping a largest $(d,z)$ class loses at most $(C+1)^2$.

This narrows the deficit to $b+o(b)$ and gives a simultaneous restoration guarantee. The previous sampling argument gives a different separation versus entropy tradeoff. Neither result rules out a large family at or just above $b$. In particular (2) only controls improvements while the budget on $Z$ holds. A covered maximum may use many more points of $Z$. There is no general comparison proof or new numerical threshold here.

[Finite checks](restoration_band.py) exercise the frozen rank, partial restorations and the exchange inequalities.
