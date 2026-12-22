# Comparison row on the complement of A

Use [Weighted.md](Weighted.md) and its valid deletion size j. Sum the two closed-neighbourhood slacks only over roots y in O, the 67−a vertices outside A. Every pure vertex lies in O, so the whole pure charge remains available. This yields a separate necessary inequality which can be intersected with the full comparison row.

Fix one deletion T. In this paragraph use **residual** degrees b,h and counts p,q of bare and marked neighbours among the surviving active vertices. Write w = 2b+h and let α indicate activity. At a surviving vertex z the two comparison degrees have the form l,r with

    b ≤ l ≤ floor(w/2),    r = w−l.

In the sum over roots in O each bare edge from z to O charges both comparison degrees of z. Each of the m = h−q marked edges from z to O charges the degree in its colour. At most l−b such edges can take the smaller cost. Therefore with t = min(m,l−b), the total neighbourhood terms at z cost at least

    (b−p)w + tl + (m−t)r.

The two edge totals together equal half the total residual width. They occur once for each of the 67−a roots. Put

    C(z) = (67−a)w − 2 min_l [(b−p)w + tl + (m−t)r
                            + (1−α)(T₁₂(66−j−l)+T₁₂(66−j−r))].

It follows that Σ C(z) over surviving z bounds twice Σ_{y in O} s(y,T) from above. This minimisation allows the two colours to be ordered independently at each vertex. It does not require that the minimising choices fit together.

Return to **original** b,h,p,q. Sum the following coefficient over the full population to get a nonnegative row.

    Σ_{B,H} C(p,B) C(q,H) C(a−α−p−q,j−B−H)
              core(a,j,α,b−B,h−H,p−B,q−H)
    − [h=0] charge(a,j,b,p,E₀).

Here C(n,k) denotes a binomial coefficient, core is the local expression C(z) above and charge is the simultaneous pure loss from [Weighted.md](Weighted.md). The binomials count deletions avoiding z and removing B bare and H marked neighbours. This row uses no information from active root slacks.

In [exterior.py](exterior.py), `complement(a,j,d,b,k,p,q,target,E=14)` returns the coefficient at a vertex and `complement_tag(a,j,tag,E=14)` handles all column tags. The parameter E is the lower bound E₀. Run `python3 -B exterior.py` to check all 52,360 residual local costs by independent enumeration of marked colour counts into both classes. The proof of the comparison itself is outside Lean.
