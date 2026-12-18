# Order 67 · Recolouring pairs of light corners

Continue the [single-neighbour reduction](Order67OneNine.md) for maximum degree nine. The minima for s at a nine of link size t in edges become

| t | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Minimum s | 1 | 2 | 2 | 3 | 3 | 4 | 5 |

In particular **t − s ≤ 11 at every nine**. At a maximising nine we obtain **110 numerical profiles** in domainFixedLight.csv, with 22, 34, 25, 17, 9 and 3 respectively at e = 35 through 40. The ten-pivot tables are unchanged.

## A set of colourings closed under replacements

Fix a vertex v of degree eight or nine and let S be its link. Consider the set D of restrictions to E(S) of good colourings of Q with v deleted. This set is nonempty by criticality. Every member of D blocks all assignments of colours to the spokes from v. Enumerate every blocked colouring of S by trying the two colours at each link edge and tracking the surviving spoke strings. Use this as a superset of D.

For a light-light edge xy of S let A, B, C be the outside common neighbours of vx, xy, vy, respectively, as in [the triangle test](Order67TriangleNine.md). Write a, b′, c for their sizes. Here b′ is one or two. In the current superset, group link colourings that agree outside the edges of S incident with x or y. Within each group record a set P of bit patterns in the order xy, xA, yC. Each colouring in the group has a distinct pattern.

Suppose a member of D is in this group. Fix an actual good colouring of Q with v deleted giving this member, and temporarily erase all edges incident with x or y. At x list all valid assignments of its spokes to the remaining vertices, including every triangle with just x of the pair. Project to the two groups A and B. At y do the same on C and B. These families contain the original strings. Any two projected strings lift independently, after which each colour of xy is allowed unless shared by the two spokes to some vertex of B. There are no further triangles to check in Q with v deleted.

Let Z consist of the resulting patterns for all string pairs and allowed colours of xy. Every pattern of Z is realised by a good colouring of Q with v deleted. Thus Z is a subset of P and contains the original pattern. This is stronger than asking that one triple of corner families fail to produce a colouring of Q.

## The finite test

At each light corner try every eight-link with distinguished adjacent positions of the required degrees, every colouring of the base after deleting these positions and every ordering of each group. Projecting as above gives a family of possible spoke strings for each base colouring. At each designated string keep the inclusion-minimal families containing it. For the original string there is always a retained family inside the actual family. Using these two smaller families shrinks Z while preserving the original pattern. Discarding empty Z is safe.

For each a and c tabulate the possible sets Z over both choices of b′. For each pattern store the indices of sets containing it. To find the indices with Z contained in P, delete the indices for all absent patterns. In the group keep the union of the remaining sets Z. Apply this to every light-light edge and repeat until stable or empty. The actual set D stays inside at every step. An empty result therefore excludes the marked link.

Apply the test to the surviving marked links at both degrees. The new minima eliminate twelve profiles. Repeat [the sum over neighbouring links](Order67TriangleNine.md) with the smaller catalogue. The remaining row with b = 10, s = 2 and t = 12 has total link size at most 288 against the rank requirement 291, eliminating one more profile. These are necessary conditions only.

## Replay

From order67_exclude44 after the two preceding stages, with Python assertions enabled, run

    python3 -B fixedLight.py | cmp domainFixedLight.csv -

This is a computer-assisted argument outside Lean. No conclusion for the remaining profiles is claimed.
