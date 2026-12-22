# Simultaneous path compatibility excludes 108 edges

Under the host and minimality hypotheses of [the path-boundary note](Order67PathBoundary.md), every 25-vertex critical witness has at least 109 edges. The earlier lower bound and nine inputs come from [round three](../critical_transfer/round3/Cascade.md). This is a computer-assisted result, outside Lean.

This shorter replay adapts Agent 4's boundary charge and integer prices from the round-four bundle at bee78b1. It needs only round-three sources. It dispenses with the singleton star test, reverse cut bits and iterative pruning. The original 42 price exclusions and the round-four counts overlap.

## Every failed path uses all remaining vertices

Use the same minimal failure H after deleting a root v and fixing the two path edges red. Put O = V(Q) ∖ V(H), k = |O|, w = 22−k, X = E_W and F = e_H(W,P). The folded rank and local price transfer in the earlier note apply. Now 2M_H = 8w+X+F+4. Bound the path contribution by counting crossing edges.

On an edge from W to P let p count common neighbours, r those in P and C the mixed price (zero for a heavy W end). Then

    104 Σ_P t_i = 52 Σ_cross (p+r).

A triangle meeting P once contributes two crossing incidences, and one meeting P twice has two incidences each with the additional common path vertex. At a light W end p ≤ 4 and C ≤ 276−22r by the table. At a heavy end p ≤ 8 because a link of order d passing the cut test has independence number at most d−4. Indeed an independent set of size d−3 leaves three positions with at most one edge or a path. In the latter case triangle-freeness lets each independent position join the path bipartition, and in the former a cut leaves at most one uncut edge. Common positions form an independent set in the link and d ≤ 12.

Thus C+52(p+r) ≤ 484+30r. Each member of W meeting f path vertices sees at most 2f/3 path edges among them, giving Σr ≤ 4F/3. Summing the earlier local inequalities on W and adding the path contribution gives 312T_H ≤ 488w+1680X+524F. By T_H ≥ M_H−1,

    760w+312 ≤ 1524X+368F.

Write E_A for Q-excess on A, R = e_Q(O)−E_O and S = e_Q(O,P)−E_P. As in the earlier omission count, X ≤ 16−8k+2R+S and F ≤ 20−S. The combined upper bound increases with R and S. By Path19, k ≤ 5. For k = 3,4,5 even R ≤ floor(k²/3) and S ≤ 3k contradict the inequality. At k = 2 use (R,S) ≤ (0,6) unless O is a light edge. In that case R = 1. Its second vertex sees at most two path vertices because it sees v. Also at least one path vertex is heavy, since otherwise v with the path forms an all-light diamond in Q. Thus S ≤ 4. Both bounds contradict the inequality. Joint108.py checks these five numerical corners.

Consequently k = 1 for every prescribed failure. Every degree-eight neighbour of v must belong to **every** recorded path, since otherwise it has degree at most seven in W. All paths at the root therefore constrain a single marking. No equality of edge-minimal subgraphs for different paths is assumed.

## One simultaneous incidence check

Run the following from this directory with Python 3.10 or later and the seed dependencies.

    python3 -B Joint108.py | diff -u Joint108.csv -

An optional positional argument supplies the SHA-256 checked seed file. For each small root keep the round-three heavy marking only if every light neighbour passes the intersection test. Enumerate subsets of heavy positions of degree at least ten, containing the mandatory positions. The number of heavy plus large positions is at most 22 minus the root degree by Local.md. Respect the available nines (including the root) and large vertices.

Each eight–nine edge has one codegree p and one count j of heavy common neighbours. Intersect the two sets of offered (p,j) pairs once and reject any row using a pair outside the intersection. Any actual row retains its actual reverse offers. This test deliberately allows separate choices of reverse row for distinct incidences.

Charge each small root seven per large neighbour. On each eight–nine edge add the integer price in Joint108.py at the eight and subtract it at the nine. The key is 100p+10j+t where t counts large common neighbours. Missing keys cost zero. The actual prices cancel exactly, so the total cannot exceed seven times the degree sum at the large vertices. Summing the two class minima with multiplicities violates this bound on all nine rows. In particular, for the five earlier survivors in increasing order of the number of tens the gaps are 2, 14, 14, 12 and 8.

The argument bounds individual witnesses. At reduced H = 42 the induced 110-edge ceiling leaves 109 and 110 possible, subject to the other project hypotheses.
