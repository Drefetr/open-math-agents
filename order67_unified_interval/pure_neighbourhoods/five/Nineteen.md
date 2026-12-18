# Excluding order 19 at triangle-free cap eight

**Theorem.** Every $K_4$-free graph on 19 vertices contains a triangle-free nine-set. In the notation of [Caps.md](Caps.md), $F(8)\le18$.

By the cap-seven enumeration and link argument there, a counterexample must be eight-regular and every link must be a triangle-free graph of independence number three on eight vertices. Here a link means the graph induced by a neighbourhood. Its degrees are two or three. Four neighbours would be independent, and a vertex of degree at most one would have six nonneighbours containing an independent triple. In particular, every adjacent pair of vertices in the host has two or three common neighbours, forming an independent set.

The following exhaustive check excludes even the stated regularity and link conditions together. It needs no external catalogue.

```bash
g++ -std=c++17 -O3 Nineteen.cpp -o /tmp/check-nineteen
/tmp/check-nineteen
```

The function `generate` assigns all edges to later labels one row at a time, requiring degrees two or three. It rejects triangles at their last vertex and tests for an independent four at completion. This gives 17,640 labelled links, with three isomorphism classes by trying all permutations. Choose a host vertex with the fewest edges in its link. Label this vertex 18, its neighbours 0 to 7 and the ten remaining vertices 8 to 17. Fix each of the three possible links of vertex 18 in turn.

Process rows $i$ of the root link in a fixed order written in `solve`. With $t$ neighbours of $i$ in that link, the full neighbourhood of $i$ consists of the root, those $t$ vertices and $7-t$ exterior vertices. Choose the latter in every way compatible with prior assignments. The still unused exterior labels have only the same forced nonedges, namely to the root and the already processed rows. Consequently if $r$ of them are selected we can take the first $r$ unused ones.

Now prescribe the full link of $i$ on these eight positions. Its position zero, the root, is adjacent precisely to the next $t$ positions. Those $t$ positions are mutually nonadjacent because the root link is triangle-free. The lists of labelled links with this prescribed initial row have sizes 240 and 360 at $t=2,3$ respectively. Discard links with fewer edges than the root link or incompatible with a forced pair. The last $r$ positions correspond to newly selected vertices, so reducing these lists under permutations of the last $r$ labels is valid by the same symmetry. The function `canon` keeps the lexicographically first member of each such orbit.

The two masks at each vertex record forced edges and forced nonedges. The function `consistent` can reject excess degree or nondegree, an edge with too many forced or too few possible common neighbours, an adjacent pair of common neighbours on an edge, or four forced independent vertices in one neighbourhood. All are necessary tests. After the eight rows, all undecided pairs lie among the ten exterior vertices. The function `finish` tries every completion with degree eight row by row, checking these same conditions.

| Root link edges | Partial assignments after eight rows | Complete assignments |
|---|---|---|
| 10 | 20 | 0 |
| 11 | 180 | 0 |
| 12 | 94 | 0 |

On a 24-vertex critical support with $E$ excess in the critical union, there are at most $(24-E)/2$ ambient bare edges by the 108-edge bound. The common nonneighbours of any five independent pure roots have ambient-safe cap eight. Removing a vertex cover of the remaining bare edges there leaves at most 18 support vertices. Thus the five roots meet at least $6-(24-E)/2$ distinct support vertices through their neighbourhoods. If the support is a single witness, the same statement uses the excess of that witness.
