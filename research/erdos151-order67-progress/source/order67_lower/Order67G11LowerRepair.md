# Repair units at arbitrary high count

Write \(O_v=V\setminus (N(v)\cup\{v\})\), and let \(H\) and \(L\) denote the sets of high and low vertices. Let \(B_{vx}\) count the bare edges from \(x\) into \(N(v)\) and \(U_{vx}\) count nonisolated vertices in the common neighbourhood. Put

\[
 w_{vx}=2B_{vx}+U_{vx},\qquad \lambda_{vx}=\min(4,w_{vx}).
\]

Let \(R_v\) and \(C_v\) be the LP raw and clipped supplies *before* subtracting the floors and the low-root rebate. The marked term in \(C_v\) already incorporates the debit. For a marked neighbour \(y\) we have \(b_y\le11\), so the shift in the baseline is exactly \(t_y+2[y\in H]\). Thus the LP subtracts four for each marked high neighbour and uses the exact count of high outsiders.

For \(b_v\le8\), both floors equal the basic clipped lower bound \(\ell_v\le\sum_{x\in O_v}\lambda_{vx}\). Define

\[
 s_v=[v\in L]\sum_{x\in O_v\cap H}(4-2B_{vx})_+,\quad
 D_v=\sum_{x\in O_v\cap H}(B_{vx}-2)_+,\quad
 E_v=\sum_{x\in O_v\cap L}(w_{vx}-4)_+ .
\]

The raw pricing inequality gives \(R_v\ge\sum_{x\in O_v}w_{vx}\ge\ell_v+E_v+2D_v\). In the clipped supply, the entire marked allowance remains, while the bare contribution from each high outsider is replaced by four. Indeed every bare edge from a neighbour of \(v\) goes to \(v\) or to an outsider, since two neighbours of \(v\) cannot be joined by a bare edge. Consequently

\[
 C_v \ge R_v+s_v-2D_v,\qquad
 C_v-\ell_v-s_v\ge E_v .
\]

This proves the required part of `Repair.remaining` and `Repair.transfer_clip` for arbitrary \(|H|\). The value 26 in the baseline only computes the number of high outsiders.

## Two counts of the same transfers

Set \(h_v=d_v-b_v\). The definitions of `Triple.incoming` and `Triple.outgoing` in `Order67G11TripleFlow.lean` give

\[
 I_x=[h_x\ge5]E_x,\qquad
 O'_v=[v\in L]\sum_{x\in O_v}[h_x\ge5](w_{xv}-4)_+ .
\]

These have equal total by interchanging the endpoints. Any positive \(I_x\) implies \(b_x\le8\). Therefore raw residual \(R_x-\ell_x\) and clipped residual \(C_x-\ell_x-s_x\) both cover \(I_x\). This uses no part of the low-root rebate.

## The three alternatives

At a low root \(v\) of degree thirteen, \(\ell_v=186\). Either both residuals are at least one, the raw residual is at least six, or \(O'_v\ge6\). For the last case, a zero raw residual gives the result by `Repair.reverse_six`. Otherwise assume \(R_v\le191\) and \(C_v\le186+s_v\). Then

\[
 R_v\le186+2D_v\le186+2e_v,\qquad
 e_v=\sum_{x\in O_v}(B_{vx}-2)_+ .
\]

By `Repair.paid` and `Repair.charged`, \(186+2e_v\le R_v\), whence \(e_v\le2\). The alternatives of `Repair.split_repairs` are now available. The private alternative produces an assignment by `PrivatePath.actual`, contrary to `PrivatePath.impossible_small`. Specifically, its scalar sum, using `Assignment.both_charges`, would give

\[
 18(80-2e_v)+3(186+2e_v)
 \le 624+13\cdot99+5b_v.
\]

The left side is at least 1938 and the right side at most 1936. The other alternative gives \(O'_v\ge6\). This reproduces `Repair.active_six` from `Order67G11FuelSix.lean` with arbitrary high count.

## Allocation to the LP

Use \(I_x\) copies of the fourth column at every vertex with \(I_x>0\). These use one unit of each residual per copy, cover any demand at that vertex, and put \(I_x\) units into the common pool. At each remaining low degree-thirteen vertex, use one copy of the first, second or third column according to the alternatives above. The first consumes one unit of each residual, the second consumes six raw units, and the third draws six units from the pool. Total draws are at most \(\sum_v O'_v=\sum_x I_x\). Summing by vertex type gives the stated LP inequalities.
