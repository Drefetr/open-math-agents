# Finite verification of the nine-position step

Minimal independent reproducer for Order27.md: place Verify54.py and heads54.json together, then run

    python -B Verify54.py

Use Python 3.11 or later with assertions enabled. Only the standard library is used. The verifier imports neither the generator nor the order-67 source tree. The checks are ordinary integer computations, with no head-search or graph-generation heuristic trusted. This is a research certificate outside Lean.

## Exact scope

For every K4-free graph on seven vertices, on eight with at least 15 edges, or on nine with at least 23 edges, the verifier covers a valid head map as defined in Order27.md, except that the complete K3,3,3 is treated separately there. Add isolated vertices for smaller graphs. At orders eight and nine the bill bound 49 implies the stated edge count since bill >= 8w-e.

## Encoding and coverage

Number edge ij, i>j, by i*(i-1)/2+j. A graph is its nonnegative edge bitmask. Vectors and permutations use base sixteen, vertex zero in the low digit. Order n is always explicit in the surrounding list.

The field max contains lists of inclusion-maximal K4-free graphs for each order through nine. At order nine only graphs on at least 23 edges are needed. The verifier checks the claimed properties and completeness as follows. Suppose M is a desired maximal graph. Delete a minimum-degree vertex v, then saturate the remaining graph to obtain a maximal K4-free graph at the preceding order. By induction some listed representative is isomorphic to the result. Every saturation edge xy must be among the former neighbours of v. Indeed M is maximal, so x and y had two adjacent common neighbours, at least one of which must be v for xy to be addable after deleting v. The other common neighbour remains in the old link.

Reinsert v using every possible neighbour mask. If the link is not triangle-free, take its first triangle and branch on removing each edge of that triangle. At least one edge of the triangle was absent in M, so this includes a branch retaining all of M. Along this branch v always has minimum degree, since only added edges inside its link are removed. Order-nine candidates never have fewer than 23 edges along this branch. The verifier uses precisely these prunings. When the link becomes triangle-free, the candidate is K4-free and therefore equals M by maximality. The field sat lists explicit adjacency-preserving permutations to the representatives for all accepted maximal leaves. The induction starts at the empty graph.

## Templates

Each head row is a matrix U, a proposed head vector p, and a list of drops. The intended theorem for the row concerns every spanning subgraph J of U at or above the appropriate order-dependent edge floor. The verifier checks that each nontrivial head follows a U-edge, and that red and blue are both present on every U-triangle. Restrict p to J by replacing any missing head edge by a self-head. Every surviving edge keeps its colour and every surviving triangle is good.

The remaining requirement concerns a blue edge ij between two nontrivial heads. If they share a head, a cross adjacency is automatic. Otherwise let C be the available U-edges among i to p(j) and j to p(i). The verifier checks C nonempty. If the restricted vector fails the cross condition, J omits all of C. If that would fall below the floor this is impossible. In every other case the verifier requires a listed nonempty drop D contained in C. An explicit permutation identifies U minus D with an earlier verified row, which covers J. This is induction on the list of rows. No guess about how a head configuration changes under deletions is required.

Every graph in question lies inside a maximal one by adding edges greedily. The field root maps each relevant maximal graph to a verified head row by an explicit permutation. For a complete K3,3,3 all 27 single-edge deletions are mapped instead, covering every proper spanning subgraph. The exception is tested by its exact independent-triple partition, and Order27.md proves the prescription extension on the full exception directly.

## Audit

The JSON file normalized to LF has 22,457 bytes and SHA-256 8a0452aa0164e616d38ebbeb6988aa9eb0b8462c7b175c848bc511a3a3ee58cc. The validator prints the hash for reproducibility. Changing the line ending leaves the integer data unchanged.

| Order | Maximal representatives | Relabellings checked | Recursion visits |
|---:|---:|---:|---:|
|1|1|1|1|
|2|1|1|2|
|3|1|1|4|
|4|1|3|11|
|5|2|3|16|
|6|4|8|76|
|7|7|53|421|
|8|13|141|1715|
|9|16|365|6706|

The 87 head templates comprise 8, 24 and 55 by order. The 120 drops comprise 1, 24 and 95, with maximum recursion depth three. Root maps cover 7, 12 and 42 masks. The last number includes the 27 deletions of the single exception. An independent full augmentation in heads54.cpp verifies the bill-limited graph set as well, without reading this manifest.
