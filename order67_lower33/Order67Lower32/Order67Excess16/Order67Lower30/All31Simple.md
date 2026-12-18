# The first additional deletion in the all-high sum

Use the original completed graph at H=31 and the all-high closed-neighbourhood comparison, with its standard strict cut drops 0,8,14,16. Let A be the original live set and assume that every nonempty live restriction has size at least 24 and internal excess at least 14. Write δ_y=5−b_y for y∈A and zero elsewhere. Let r_y count the bare neighbours of y in A. Take a high root x and define

    D_x = Σ_{y∈A}δ_y + Σ_{y∈N(x)} (r_y−δ_y).

This is nonnegative because only the terms δ on removed vertices are subtracted. If Y is the live set after deleting the closed neighbourhood, the sum over Y of five minus the retained bare degree is at most D_x. Indeed, lost bare incidences of vertices in Y all go to the open neighbourhood, where the r_y terms cover them.

If Y is nonempty, choose the vertex of Y with greatest current weighted degree for the first additional deletion. Writing e′ for the internal marked excess of Y, the width lost on that deletion is at least

    36 + (2e′−4D_x)/|Y| ≥ 36 + (7−D_x)/6.

For the first bound average twice the internal marked degree plus four times the retained bare degree. For the second use |Y|≥24, e′≥14 and D_x≥e′ by the total degree cap. Subsequent deletions still cost at least 16. If z denotes the number of additional deletions and j the earlier upper bound on it, six times the width immediately after deleting the closed neighbourhood is therefore at least

    min_{0≤z≤j} [24T₁₂(66−d_x−z) + 96z + 127[z>0]] − D_x.

Subtracting D_x also when z=0 is harmless. This bound can replace six times the ordinary penalty P(x). For summation write s_y for the number of high marked neighbours of y. The total of D_x over the high roots satisfies

    Σ D_x = Σ_y [(31−t_y)δ_y + t_y r_y + s_y(r_y−δ_y)]
          ≤ Σ_y [(31−t_y)δ_y + t_y r_y + s_y(b_y−t_y−δ_y)].

The last term uses only the recorded marked edge pairs. This gives the row in All31Simple.py. The identity 127=6(36−16)+7 accounts for its constant. No preliminary bound on the original debt is needed.

## A separate choice for the slice at 38

When the original excess is at most 38 and at least three live vertices were removed in the root neighbourhood, e′≤22. If any obstruction survives, |Y|≥24 ensures at least one vertex of internal marked degree eight. Delete a marked neighbour of this vertex in Y. Both cease to be live, so a surviving support would have excess at most 22−14=8, impossible. For this choice j=1 suffices. Use only the ordinary 16-unit cost here. This is the separate row in All31Light.py, with the original bound on j when fewer than three live vertices were removed.
