# A second neighbourhood deletion

[Residual.py](Residual.py) gives two additive improvements to the
[round-three paired score](../round3/Joint.md). Both hold separately
on **each signed host before completion**. They require only the
comparison graphs of [Weighted](../../active_contacts/Weighted.md),
the elementary reverse contact floor of
[Layer](../transition/Layer.md), and the critical support conditions in
Joint. All graph arguments here are outside Lean.

Write \(d\) for the current active debt, \(e\) for the current **induced**
marked excess, \(c\) for the marked cut, and \(z\) for the current number
of internal bare edges. Every active vertex has at least eight internal
marked neighbours. Every active deletion leaves a good colouring, giving
two triangle-free comparisons on 66 vertices of independence number at
most thirteen. Each contains all surviving bare edges and one colour
of surviving marked edges. Use any such colouring at each deletion.
There is no consistency requirement between deletions or orientations.

## Common inequality

In one comparison fix a root of degree \(D\). Delete its closed
neighbourhood. The residual has order \(n=65-D\), is triangle-free,
and has independence number at most twelve. Write \(F=T_{12}(n)\)
and \(s\) for its number of edges minus \(F\). This nonnegative
integer is precisely the root slack of Weighted since the root
neighbourhood is independent.

For \(0\le i\le12\) let
\[
 f_n(i)=2(i^2+T_{11}(n-1-i))-ni,
 \qquad g_n(u)=\min_i(f_n(i)+ui).
\]
Omit degrees for which the remaining order \(n-1-i\) is impossible.
Summing closed-neighbourhood deletions in the residual gives
\(\sum f_n(\deg v)\le0\). Indeed the sum of neighbour degree totals
is the sum of squared degrees, and each deletion leaves independence
number at most eleven. If \(k\) residual vertices are active, with
degree sum \(B\) **in this residual**, then for \(u\ge v>0\)
\[
  2v s\ \ge\ k g_n(u)+(n-k)g_n(v)-(u-v)B-2vF. \tag{1}
\]
The degree sum of the entire residual is \(2(F+s)\). The checker uses
only selected integer slopes, the positive consecutive differences
of \(f_n\). Optimality is unnecessary.

The tables come from
[Order67LowerOverlap](../../../order67_lower/Order67LowerOverlap.md)
and [deletion_rows.py](../../active_contacts/deletion_rows.py).
Run `python3 -B Residual.py` here to check both against the last
propagation in
[Order67LowerOverlap.py](../../../order67_lower/Order67LowerOverlap.py)
and check every active price inequality. The starting improvements
in that propagation are imported. Run the overlap script in its own
directory to replay its catalogue proof. The rank-eleven row ends
at 58 because the next lower edge bound exceeds the degree cap.
Larger orders are impossible by restriction.

## Pure exterior roots

Let \(y\) be pure of bare degree \(b\), with \(p>0\) neighbours in
the active set \(A\), and write \(N=N(y)\). Use a deletion of one
of those \(p\) active neighbours. Both residuals have the same
vertices outside the original closed neighbourhood of \(y\), with
\(n=66-b\), \(k=a-p\). The sum \(C\) of the two slacks is independent
of the chosen neighbour and colouring by equation (1) of Weighted.

For \(x\in A\) let \(w_x\) be twice its bare degree plus its marked
degree, and \(q_x\) its internal marked degree. Then
\(18-w_x\ge q_x-8\) by the maximum degree thirteen. On \(A\setminus N\),
the sum of these deficits is at least
\(e-\sum_{x\in A\cap N}(q_x-8)\).
Every internal marked edge at an active neighbour of \(y\) leads to
an active outsider since \(N\) is independent. It therefore removes
another unit from the combined residual degree sum there. Let \(R\)
be the elementary lower bound for bare contacts from active outsiders
to \(N\) in Joint. Such contacts remove two units each. Consequently
\[
  B_1+B_2\le18k-e-8p-2R.
\]
Summing (1) gives
\[
  2vC\ge 2k g_n(u)+2(n-k)g_n(v)
        -(u-v)(18k-e-8p-2R)-4vF .
\]
Take the ceiling after division, maximise over slopes and zero, and
call the result \(L\). In Weighted the charge already used in Joint
comes from increments relative to \(C\) at the other deletions.
All \(a\) deletions contribute the constant as well. Thus subtract
`pure(a,e,b,p)` \(=2aL\) from the old profile. Use zero at \(p=0\).
This does not change Joint's marked-cut refund.

## Active roots

Work temporarily in one comparison, with active set \(A'\) of
size \(a-1\) and complement \(O\). For each vertex \(x\) let \(D_x\)
be its comparison degree, \(P_x\) its comparison degree into \(A'\),
and \(I_x\) the indicator of membership in \(A'\).
For an active root \(y\), the residual has \(k=a-2-P_y\) actives and
\[
 B_y=\sum_{x\in A'} D_x-
       \sum_{x\sim y}(P_x+I_xD_x).
\]
Indeed one loses the degrees of the root and its active neighbours.
Edges from its neighbourhood into the remaining actives number
\(\sum_{x\sim y}P_x-D_y\) by independence. Summing over roots gives
\[
 \sum_{y\in A'} B_y=(a-1)\sum_{x\in A'}D_x
       -\sum_x P_x(P_x+I_xD_x). \tag{2}
\]

Choose the same positive rational \(r\) throughout. At each root
use slopes with \((u-v)\ge rv\). Multiplying (1) by
\(2r/(u-v)\), and using nonnegativity of slack, gives
\[
  2s_y\ge
  \max_{u,v}\frac{2r[k g_n(u)+(n-k)g_n(v)-2vF]}{u-v}
  -2r B_y.
\]
This fixed coefficient on \(B_y\) permits (2), even with different
maximising slopes. In the negative of the full comparison score
add the displayed maximum at each active root to
\(2(D_y^2+T_{12}(65-D_y))-66D_y\), then include
\(2r[P_y(P_y+D_y)-(a-1)D_y]\). This is `_one`, with \(r\)
encoded as `rate/1000` and all charges scaled by 1000, rounding down.
By (2) it remains to include \(2rP_x^2\) on each exterior vertex.
This charge comes entirely from the active-root slacks, so it may
be combined with the separate pure-root charge.

At an active vertex with bare and marked degrees \(b,h\), and
corresponding degrees \(p,q\) into \(A\), enumerate all colour counts
on internal and crossing marked positions after deletion. Take the
minimum sum of the two active costs. The deletion multiplicities are
\(a-1-p-q,p,q\) for losing no edge, a bare edge, or a marked edge.
Subtract the old active debit
\[
 (a-1)[84+58(18-2b-h)]+116p+58q
\]
to get the extra amount per vertex. The code checks lower affine
bounds on this amount at every feasible column and sums them using
\[
  \sum_A(q-8,h-q,13-b-h,p)=(e,c,d-e-c,2z).
\]
A negative extra amount in a column is allowed.

Finally all exterior \(P_x\) over both comparisons and all deletions
have count \(M=2a(67-a)\) and sum
\(R=(a-1)[2(5a-d-2z)+c]\) by counting surviving crossings.
At \(h=\lfloor R/M\rfloor\) the sum of their squares is at least
\((2h+1)R-h(h+1)M\) by integrality. Add this bound multiplied by
\(2r\). The resulting total is a lower bound on a valid additional
debit. The score being tested, including all old charges, refunds
and the pure improvement, is integral, so the extra debit can be
rounded up at the end. Maximise over rates and zero.

Subtract this `active(a,e,c,d,z)` once per signed host, retaining
the original \(z\)-dependent part of Joint separately. For unknown
\(z\), take the minimum over all covered values unless monotonicity
has been checked on the range. No step requires a completed degree
lower bound, a choice of witness in place of the induced graph, or
a common optimisation maximiser.
