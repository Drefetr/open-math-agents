# Order 67 · A single neighbouring nine

In [the maximum-nine branch](Order67TriangleNine.md), suppose a nine v has just one nine in its link. Then **its link has exactly ten edges**. In particular **the core has at least ten nines**. This removes the last b = 8 case and six other numerical profiles.

## Fixing one light link across three triangles

The previous triangle test permits fresh choices of both light links for each triangle. If a light neighbour x of v has three neighbours in the link at v, all light, write them as y₁,y₂,y₃. The link at x must admit one choice of the position of v, with all three y positions identified at once.

Take the marked links from triangleNine.catalog. Among the nine-links with one marked position and more than ten edges exactly four remain. Indices are zero-based in the order-eight and order-nine catalogue L. Position 8 is marked in every case.

| Index | Link edges | x | Neighbours of x in the link |
|---:|---:|---:|---|
| 25 | 12 | 0 | 4, 6, 7 |
| 34 | 12 | 6 | 0, 2, 3 |
| 63 | 14 | 4 | 0, 1, 6 |
| 65 | 14 | 4 | 0, 1, 6 |

For each row try all seven light links at x, each degree-three position v and every assignment of its three neighbouring positions to y₁,y₂,y₃. For each y apply the previous nonextension test to vxy with this particular rooted pair fixed at x. In the notation of that proof, A contains the other two y positions. Try both orders of these positions independently in each triangle. The light links at y permit all permutations on B and C. This relaxes consistency of the identifications, so any actual obstruction must pass. No assignment passes all three tests in any row.

The earlier minima already exclude s = 0. Thus t − s ≤ 12 for all nines. If b = 8 the maximising nine would have e = 20 + b/2 + t − s ≤ 36, contradicting [the lower bound of 37](Order67NineLimit.md). Evenness of b yields b ≥ 10. The s = 1, t = 10 row at b = 14 survives.

## Replay and scope

Run the [previous stage](Order67TriangleNine.md) and then from order67_exclude44 run

    python3 -B oneNine.py | cmp domainOneNine.csv -

The 130 maximising-nine rows drop to 123, with 23, 35, 28, 20, 12 and 5 respectively at e = 35 through 40. The ten-pivot tables are unchanged. The computation is outside Lean and does not rule out the remaining maximum-nine profiles.
