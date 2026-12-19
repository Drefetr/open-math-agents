# Marked crossings at 126 induced marked edges

Assume the reduced H=40 hypotheses, including no nonempty signing of the marked graph, and a spanning **individual** witness of size 126 on the 27 lows A. Assume the induced marked count is 126 and the incoming projection has D−36≤19. Import the 49 Round 17 populations at M=126 and the historical private bounds in [Coverage](../../inactive_recurrence/Coverage.md). Use the [independently audited caps](../../integration/round3/Private.md), taking the weaker cap 40 at d=8 and W of size sixteen. Then **every high is pure**. For the internal bare count B and total low slack u, the possible pairs are (0,0), (0,1), (0,2), (1,0) before any further cuts. This is an integer calculation outside Lean. Run `python3 -B Crossing.py` with assertions enabled.

## Mixed vertices

Write Y for the 40 highs and m for the number with positive marked degree. Their marked degrees h are 5 to 7, since the marked link must be triangle-free and nonbipartite by the no-signing condition. Indeed a bipartition would give a signing of the spokes. The marked cut c from A is D−36−u by [Proof](../../integration/Proof.md). As in [JointProof](../../integration/JointProof.md), for m positive use the [peeling](../../inactive_recurrence/closure43/Peeling.md) and [tightness](../../inactive_recurrence/closure43/Tight.md) inequalities on exactly these mixed vertices. Thus c≥max(3m+2,10m−Σh), so m≤5. There is no inactive low here.

Enumerate all K₄-free marked graphs on these m highs and degrees h. Successively remove any current marked five. Its five spokes meet exactly five rows of the triangle matrix, forming an invertible block even with arbitrary positive weights (the link is a pentagon). Full column rank for all positive weights follows from no signing, since a nonzero null vector would sign its support. Eliminating the block preserves that rank condition on the remaining columns and rows. The remaining links must therefore still be nonbipartite. In particular adjacent fives are impossible, and a neighbour cannot fall from five to four. This calculation only removes columns and rows for the link test. It does not change the ambient labels used for coverage.

At each such removal, or at termination for vertices still present, enumerate all triangle-free nonbipartite marked links on q low and t remaining high positions, including the actual number of edges on the high positions. Start with a shortest odd cycle of length five or seven and add vertices by arbitrary independent neighbourhoods. Up to relabelling, only membership in the low or high class matters in adding the remaining vertices. The q low positions and their induced graph did not change. Let r,o count positions of degrees at least two and exactly one **among those q**.

## Discounting exterior contacts

Take any safe S in A of size d from 8 through 13. Write C for the number of reached highs and w for multiplicity clipped at two. A high hitting S only by marked edges can be

* a singleton, counted by M,
* a repeat whose hits in S are independent, counted by R, or
* a repeat whose hits contain an edge but become independent on dropping one hit, counted by J.

These letters are local to this argument. In particular M here counts singletons. Every repeat with only two or three marked hits and no bare hit qualifies for R or J, since S is triangle-free.

If the marked graph on Y is triangle-free, use G[Y] as comparison and select all mixed highs. Otherwise properly 3-colour the marked graph on the at most five mixed vertices. This is possible by removing vertices of degree at most two and reinserting them, since any remaining graph of minimum degree three on at most five vertices must be K₄ or have complement a matching on five vertices, with two matching edges needed to avoid K₄. Select two colour classes, using all bare edges and the marked edges between the selected classes for the comparison. Both this graph and the omitted marked edges are triangle-free, the latter being bipartite across the omitted class.

Put unreached highs and all selected M and R positions in W. Bare singles and unselected marked singles form private groups at their unique hit. When possible also put **one** selected J position into the group at a hit whose deletion leaves independent hits. Each group is independent in the comparison. Bare singles cannot see a fellow group member. Unselected singles belong to one colour class and their marked edges to the added J position are omitted. All positions of a group see its anchor, so each group has size at most five. Any comparison-independent set on W and i groups extends safely by the other d−i anchors. The only positions seeing retained anchors are selected, with independent marked hits individually and no edge between any two included such positions. This verifies the private group hypotheses.

Let s,p denote selected singletons and independent repeats, and g the number of added J positions. Put Q=C−s−p and write P for the total private group size. Then

    w = 2Q−P+s+2p+g ≥ Q+s+2p+g.

Indeed the original repeated positions include at least p+g. With Z and K the maximum W size and private cap from Coverage, Q≥40−Z(d), P≤K(d,40−Q). The minimum of Q+max(Q,2Q−K) is F(d)=(48,58,69,78,90,107). Thus C+w≥F(d)+2s+3p+g.

Take z=0 at m=0. Otherwise take z=2 floor(30/m) in the triangle-free case and 2 floor(20/m) in the other. This z is in units of 1/60. With all positions selected, g≥J/m. Averaging over the three omitted classes otherwise gives average g≥2J/(3m). Hence for

    X(S) = C+w−M−2R−zJ/60

the excess X−F is at least M+R in the triangle-free case and M/3 otherwise. This score is unrelated to the projected pure excess.

## Paying insertions

Use every internal edge in d(v)=deg in G[A], and put S=N(v)∩A, a safe set. Degree thirteen is impossible since w≥67 at thirteen by the displayed private estimate, while thirteen anchors supply at most 65 contacts. A low of degree d has 13−d−σ exterior contacts with σ its degree slack.

At a pure high meeting two or three lows, they are independent. At v, its partners meeting S in at most one position can be added simultaneously if none of the low contacts is incident to an internal bare edge. At any exterior high the contribution to X increases by at most two per added incidence. From zero hits it is at most two, from one the old discount was at most one, and from multiple hits the old discount was at most two. These bounds apply successively even when a type changes. The common pure high, previously unreached, contributes only three for two partners. For a prefix of l partners in decreasing internal degree p this proves a lower bound on X(S)−F(d) of

    F(d+l)−F(d)−2 Σ(13−p)+l−1.

Exceeding thirteen is impossible. Take the maximum with zero and the next bound when applicable.

At m≤1 one can instead put all l unblocked partners into W. Use **all** edges on Y plus these independent partners as comparison, including their edges to Y. This is triangle-free, since a triangle with one new partner would require two mixed highs. A partner has at most one hit in S and that hit is marked. Direct conflicts between included vertices are ruled out by independence in the comparison. Thus the same private bounds hold with W of size 40−Q+l. Recompute F by minimising

    Q+max(Q,2Q−K(d,40−Q+l))  for  40−Z(d)+l ≤ Q ≤ 40.

This works also at m=0. At m=1 the original selected M,R,J positions are all retained as above. The lower bound on X is therefore at least this new floor. Crossing.py may use the weaker cap obtained by dropping l from the argument of K. This is safe by monotonicity.

Divide the best excess by 13−d as payment on the incidence. On marked incidences we may instead pay 1/(13−d) if the high gives an M or R contribution at this root in the triangle-free case, and 1/(3(13−d)) for M otherwise. The latter is rounded down in units of 1/60. These are affordable by the excess bounds. At most 13−d incidences share that same excess.

## Exterior cost and integer check

At a high with k low contacts let L be their degree sum. Count how often each position of A lies in their inner neighbourhoods. Let η,T be the total multiplicities above one and two. In the sum of C+w over low centres this high contributes 2L−η−T. Define its gap in units of 1/60 to be

    360 − Σ price(d) + 60(η+T+M+2R) + zJ + payments,

with M,R,J now counting roots of each type for this high and payments in the same units. In degree order 8 to 12 use prices (144,215,240,240,240) at m≥2 and (162,225,240,240,240) at m≤1.

For pure highs use the Round 17 pair and triple calculation with the new payments. The inner neighbourhoods miss all k low contacts, so η≥max(0,L−27+k). A blocked pair has at least two common positions. For three contacts and b blocked pairs, with zero, one or at least two triple positions the bounds on (η,T) are respectively (2b,0), (2+b,1), (4,2). For k≥8, even allowing mixed highs, η+T≥2L−81 suffices. Pure gaps are nonnegative except where an internal bare edge precludes payments. There the gap is at least −120 or −135 respectively by overlap alone. There are at most 8B exceptions since each bare endpoint has inner degree at least nine.

For a mixed high let Lc be the degree sum of its q marked low contacts. Among the k contacts only the r+o nonisolated marked positions can be hit. Put h₀=max(0,L−27+k−r−o). At the r corresponding roots we have independent repeats by neighbourhood safety, and at the o roots marked singletons. Thus R≥r, M≥o. Also η≥h₀ and T≥max(0,2h₀−L). At repeated positions there are at most 2η hits, so

    η+M ≥ max(ceil((Lc+o)/2), h₀+o).

There are at least Lc−η positions seeing marked contacts only, by subtracting all bare incidence multiplicities from the L−η reached positions. At most T/2 positions have multiplicity at least four. Therefore J≥Lc−η−M−R−T/2. Substitute both this bound and zero separately in the gap. All remaining coefficients of η+M, T and R are nonnegative. For the own-incidence payments use the r+o or o cheapest marked contacts. The checker minimises independently over all allowed degree multisets for each high, then sums on the same mixed graph.

Finally the sum of gaps is at most

    40·360 + Σ [(13−d)(120d−price(d))−60F(d)] − Σ σ(120d−price(d)).

This follows by cancelling all payments against the shared excesses. Start at the individual population and increase degrees twice per internal bare edge. The minimum drop per increment and the exception credit above give a net cost per B of 1480 or 1260 respectively. The minimum slack costs are 816 or 798. On the 49 populations the respective upper bounds before charging either cost are 2620 and 1830. At m≥2 the mixed gaps alone total at least 2673, and at m=1 at least 1860. This excludes every marked crossing. At m=0 the same 1830 budget gives the four stated possibilities.
