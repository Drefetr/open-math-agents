# Order 67: advancing 26 highs beyond seven heavies

This change is independent of the 45-high core search and does not modify the
23-high release. Base: 84ecfb4d79bdcf0a9523ddd5d57d3e354ce4c02f. The next
graph-level integration depends on the separate Seven series. The latter has
14 exact local replays at x=6,7; see its own build and audit before promotion.

## Eight-heavy arithmetic

With fixed Seven offers, recompute the population term at x=8 or 9. Here
Z is the low-vertex excess sum, not a count of vertices. Entries marked
covered are score coverage only; the relevant graph requirement and contact
hypotheses still have to be discharged.

| Requirement | x=8 | x=9 |
| --- | --- | --- |
| E0 | all Z | all Z |
| L0 | all Z | Z >= 29 |
| M0 | Z >= 30 | Z >= 32 |
| N0 | Z >= 24 | Z >= 24 |
| COL0 | no frozen offer | no frozen offer |
| Small7 (old requirement) | Z >= 26 | Z >= 31 |

For M0, at x=8 and Z=29 the best fixed applicable offer is region 10,
with +1,348,031. Its positive Z price covers Z=30–34 without repricing;
region 11 covers Z>=35. The low-Z N0 and M0 cases are not covered by these
arithmetic checks. The existing Surge.gain route is available for the
high-odd split, subject to integrating its stronger graph requirement.

## Small cores

The standalone Lean lemma in Order67G11NineArithmetic.lean proves the
arithmetic transfer from the shifted-square comparison with weight at most
261. This is the cap suggested by ThirdColour.psi_upper at x<=9. Repeating
the ThirdChoice average with 45 in place of 35 allows at most three rich
neighbours at shortfall 8, 9 or 10. At shortfall 8 this raises the fee cap
by two; the larger shortfalls already have room. In the tripled population
requirement, the resulting fallback is 920538 instead of 920718, only at
shortfall 8. The graph-specific choice and assembly are separate checks;
the lemma alone is not an 8-heavy exclusion.

The old Small7 offer at x=8, Z=29 has margin -918804. Weakening the
requirement by 180 costs 7,500,060 at that offer's scale, so it cannot
silently be used in the shortfall-8 branch. Refit that branch separately, or
prove the original fee cap there.

## Merge order

1. Land and audit the Seven source/replay series on the 26-high line.
2. Keep new 26-high declarations and refits on the 26-high line. Don't edit
   the 45-high enumeration, catalogue, or release files from this line.
3. Integrate the 45-high line separately, then change the common theorem
   imports and roadmap in a final assembly commit. Replay and audit both
   closures at the actual merge revision.
