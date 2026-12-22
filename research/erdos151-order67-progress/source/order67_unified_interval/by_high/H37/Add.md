# Two further deletions after a pure closed neighbourhood

Use [the class comparison](../H36/README.md) with another deletion before the last scalar floor. Write $s=1000$. For a triangle-free graph of independence number at most $r$ with $n$ vertices, $k$ in $C$, let $P$ be the degree sum in $C$ and $E'$ its edge count. The quantity to bound below is $sE'+\beta P$ with integer $\beta\ge0$. All classes are inherited. The tables $T_{10},T_{11},T_{12}$ are the last propagation in [Order67LowerOverlap](../../../order67_lower/Order67LowerOverlap.py), including the impossibility of order 50 at rank ten. Larger orders are also impossible by restriction.

## Rank eleven

The degree $i$ is at most eleven. Deleting a closed neighbourhood leaves independence at most ten and costs the sum of degrees over the neighbours, since they are independent. Thus a degree requires $n-1-i\le49$. Summing the edge inequalities gives $\sum f(i)\le0$ for $f(i)=2(i^2+T_{10}(n-1-i))-ni$. Use a positive consecutive difference $v$ of $f$ and set

$$
c=\min_i(sf(i)+(s+2\beta)vi),\qquad
d=\min_i(sf(i)+svi).
$$

Then $kc+(n-k)d\le2v(sE'+\beta P)$. Take the floor of the quotient, maximise with $sT_{11}(n)$ and round up to a multiple of $\gcd(s,\beta)$. Denote this lower bound by $L(n,k,\beta)$.

## Rank twelve

Here $d$ denotes a vertex degree, $p$ its number of $C$ neighbours, $J$ the indicator of membership in $C$. We have $d\le12$, and $d-p\le8$ if $J=1$ since all edges to $Y$ are bare and positive vertices have marked degree at least five in the host. The $C$–$Y$ cut balance gives $\sum(Jd-p)=0$.

For a root $x$, closed deletion removes $\sum_{v\sim x}d_v$ edges and $\sum_{v\sim x}(p_v+J_vd_v)$ from $P$. In the latter formula the contacts back to $x$ count its own degree when it is in $C$. The residual has independence number at most eleven. For either class $Z$ of size $z$ put $q_v=|N(v)\cap Z|$. Summing over roots in $Z$ gives the following nonnegative total over vertices, with $v$ suppressed.

$$
\sum\left[
 s(zd-2qd)+2\beta(zJd-q(p+Jd))
 -2[ v\in Z] L(n-1-d,k-J-p,\beta)
 \right]\ge0.
$$

[Add.py](Add.py) checks one vector per $(n,k,b)$ at scale $10^{12}$ in [Add.json](Add.json), indexed by $100n+k$ and then in grid order. From the scaled vertex cost $(s/2+bJ)d$, subtract the first multiplier times the cut balance and nonnegative multiples of the displayed rows. The remaining minima on $Y,C$ are multiplied by $n-k,k$ respectively. Divide their sum by the scale and take the ceiling. This and $sT_{12}(n)$ both bound $sE'+bP$ below. For each integer $P$ from zero through $12k$, take the maximum resulting integer floor on the edge count over all $b$. Minimising $sE'+\beta P$ with these floors gives the checked bound $T(n,k,\beta)$.

## Using the bound

For each pure vertex of type $(d,p)$ at degree ten through thirteen, delete it and its independent neighbourhood $F$. Put $n=66-d$ and $k=30+m-p$. The remaining width and its $C$ part are

$$
 W'=W-2\sum_F w,\qquad
 W'_C=W_C-2\sum_{F\cap C}(b+h+R)-2\sum_{F\cap Y}p_v.
$$

If the remainder admits a good colouring, each comparison is triangle-free with independence number at most twelve since the deleted centre could extend any independent set. Hence $sW'+2\beta W'_C\ge4T(n,k,\beta)$. If still noncolourable, $p\le m$ since all witnesses span the active lows. Delete one active of marked degree at least nine in a surviving witness, which exists by the edge floor. This removes at least 18 units of both width and $C$ width. Permit the weaker of the preceding bound and $4T(n-1,k-1,\beta)+18(s+2\beta)$ when $p\le m$. Sum by pure type with the placement's upper bounds on $W,W_C$. This gives the px rows.
