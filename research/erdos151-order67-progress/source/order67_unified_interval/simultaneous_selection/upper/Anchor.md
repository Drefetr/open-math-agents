# At most one inactive low

Assume 33 original highs and a≥33. There is at most one inactive low.
Let t and r count high and active bare neighbours respectively. The
remaining b−t−r bare neighbours are inactive lows. For an inactive low
itself there are none, by simplicity.

In the high-completed graph apply the [independent thirteen
bound](../../pure_neighbourhoods/AnchorDemand.md) of Agent 3. At a pure
thirteen the number l=13−t of low anchors is at most four. For its
neighbourhood S one has Σ_S b≥112+γ_l, γ=(0,0,1,3,3).
The raw contact total is exactly 2Σ_S(b−1), so raise the raw demand to
198+2γ_l. This does not change the clipped demand. Also Σ(13−d)≥1
by parity.

Apply the ordinary weighted deletion comparison, both clipping estimates
and the high-root row with cap 24, together with the receipt and crossing
constraints in Triple.md. No exterior triple is needed. Use the integer
vector Anchor24.json, with the individual cut accounting of Residual.py.
Every positive family error is covered by the corresponding mass bound.
Anchor.py checks the full range 0≤D−e≤18, containing all remaining debts.

| a | e | Largest corrected numerator |
|---:|---:|---:|
| 33 | 24 | −3,455,325,863,068,999 |
| 34 | 24 | −7,456,978,532,589,918 |
| 34 | 22 | −2,938,968,471,427,438 |

These exclude 26 more previously open triples. Thus a≤32 at e=24,
and a≤33 at e=22. The only remaining induced excesses at a=34 are
18 and 20. At either of those, every active deletion terminates.
