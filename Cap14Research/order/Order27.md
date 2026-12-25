# Witness order in K4-free hosts with safe-set cap 14

**Research result.** Let G be a finite simple K4-free graph on n>=85 vertices such that every ambient safe set has size at most 14. Every edge-minimal subgraph Q admitting no good red/blue edge colouring has at least 27 nonisolated vertices. A colouring is good when no triangle is monochromatic.

Take S to be the nonisolated support of Q. A hypothetical |S|<=26 leaves at least 59 exterior vertices. The first part gives local weight bounds from this fact. A separate failed-prescription lemma needs just a small finite check. The final argument combines these results at the critical stars of Q. In particular the proof applies to every witness in the ambient marked graph, with no assumption of completion, no signing reduction, contact estimate, retention, high count, bound on witness excess, or colouring of the whole exterior.

This is the original computer-assisted proof outside Lean. [GeneralWitnessOrder.lean](../../GeneralWitnessOrder.lean) proves the order result with a [different prescription argument](Sixty.md) and weaker exterior requirements. The graph inputs and numerical bounds are stated below. The finite check has two independent implementations. The proof does not use the historical Round 11 or Round 13 census, star masks, price tables, or the earlier high-count conditions. It does not prove a lower bound on witness excess or the unrestricted Erdos problem.

## The exterior of a small support

Let G be a finite simple K4-free graph with no safe 15-set. An ambient edge is bare when it lies in no triangle, and marked otherwise. A safe set contains no bare edge and no triangle. All references to safety, bareness and marked edges below use G. An ambient neighbourhood is safe. Hence the maximum degree is at most 14.

Let S be any vertex subset with y = |V(G) \ S| at least 59. Let Q be a subgraph supported on S with minimum degree at least 8 on S. Q need not be induced. The table below bounds the Q-neighbour excess sum s(v) = sum_{x in N_Q(v)} (deg_Q(x)-8).

    deg_Q(v)             8    9    10   11    12,13,14
    s(v) upper bound    11    9     6    2    impossible

In fact the bound applies to the sum over any safe set A in S of that size. One may replace each summand by the larger 6 - |N_G(x) \ S|. The proof needs no exterior colouring assumption, completion, retention, high count or other witness theorem.

Fix such A, let d=|A|, h=14-d. The clipped contact count c is the sum over outside vertices of the smaller of two and the number of their contacts with A. Degree budgeting gives c <= 6d - s. For x in A, write P_x for the outside positions with unique contact x via a bare edge, p_x = |P_x|, and t_x for the number with unique contact x via a marked edge. Then p_x + t_x <= 6. Every P_x is independent, since its elements meet x by bare edges.

Select j_x of the t_x marked positions, taking zero for t=0, one for t=1 or 2 and two for t>=3. In the last case choose nonadjacent positions, possible by K4-freeness. Let W comprise all uncontacted outside positions plus these selected marked positions, and z=|W|. For K subset A, any safe set in W union the P_x for x in K can be joined safely to A \ K. Indeed, only singly contacted marked positions can have a remaining contact, and no two selected for the same x are adjacent. Thus its safe size is at most h+|K|. In particular p_x <= h+1. Put b_x=p_x+t_x-2j_x. We have

    c >= y-z,      c = 2(y-z) - sum_x b_x,       b_x <= max(p_x,2).

The identity follows by accounting for all singleton contacts. When h=0 the set W is empty, so t_x=0 for all x and b_x<=1.

### A charge for private sets

For u in W the subset of N_G(u) in W plus all private sets is safe. Take K to be exactly those anchors whose private set meets this neighbourhood. The preceding bound gives

    sum_x max(0,deg_{P_x}(u)-1) <= h-deg_W(u).

Consequently the sum of all group charges on the left over u in W is at most h z - 2 e(G[W]).

For one private set P of size p, let Z contain the vertices of W with no neighbour in P, and U_a those with sole neighbour a in P. Any safe set in Z joins P, hence its size is at most h+1-p. Each U_a is safe by the common neighbour a, and joins P \ {a}, giving |U_a|<=h+2-p. The charge for P is at least z-|Z|-sum_a |U_a|. In particular:

* When p=h+1 the charge is at least z-(h+1).
* When p=h>=1 the charge is at least z-(2h+1). In fact Z has safe number at most one and therefore at most two vertices, joined by a bare edge if two. If there are two and every U_a has two vertices, each of the two must meet every U_a. Otherwise that missed pair U_a together with the missing vertex and P \ {a} has safe size h+2. The resulting W-degree at least 1+h is impossible because ambient neighbourhoods are safe.
* When p=h-1 the charge is at least z-5-3p. A set of safe number at most two has at most five vertices. This follows by removing the closed neighbourhood of a vertex, which costs at most three vertices and leaves safe number at most one.

### Numerical input and arithmetic

The comparison figures used below are ComparisonFloors.validCore4, validCore5, validCore6 and limitCore1 through limitCore6, in order67_lean/comparisonfloors/Small.lean. The zero case is immediate. G[W] has maximum degree <=h<=6. It admits a good two-edge-colouring, since otherwise an edge-minimal failure would have minimum degree at least eight on its support. Take all ambient bare edges within W and one colour of the marked edges. This graph is triangle-free and every independent set in it is ambient safe. Thus z is bounded by 0,2,5,8,13,17,23 for h=0,...,6 and the appropriate validCore table gives a lower bound on e(G[W]). To make the use of Fin 67 precise before applying any core table, if a set has ambient safe size at most h its order is at most R(h), where R(0)=0 and R(h)=R(h-1)+h+1. Remove a closed neighbourhood, which has order at most h+1, and observe that the remainder has safe size at most h-1. This gives R(6)=27, so W can be relabelled into Fin 67 with the cap imposed on that exact subset. The floor definition counts both orientations, using twice the indicated lower bound on unordered edges.

The following checks use y=59, the worst case. Larger y only tightens them.

* d=8. For z<=22 use c>=y-z. At z=23 the charge budget is 138-2*66=6. A private set of size 5 uses at least 3 units and one of size 6 at least 10. Hence sum b_x <= 4*8+2 = 34 and c>=38.
* d=9. For z<=14 use c>=y-z. At z=15,16,17 the budgets are 25,18,9, using edge floors 25,31,38. The charges for p=5 are at least 4,5,6 respectively and those for p=6 at least 9,10,11. Hence sum b_x <= 42,39,37 and c>=46,47,47.
* d=10. For z<=7 use sum b_x<=50 to get c>=54. For z=8,9,10,11 the budgets are 24,22,20,14 from edge floors 4,7,10,15. A group of size 5 costs z-5, so at most 8,5,4,2 such groups occur. This gives c>=54,55,54,54. At z=12,13 the budgets are 8,0 from edge floors 20,26. Each p=4 costs at least z-9 and p=5 at least z-5. Thus sum b_x<=32,30 and c>=62,62, impossible.
* d=11. For z<=5 use sum b_x<=44. For z=6,7,8 the budgets are at most 18,14,8 already from deg_W(u)>=z-1-5. The inequality follows by joining u to any safe set outside N_W[u]. Thus at most 9,4,2 groups of size 4 occur. This gives c>=64,67,67.
* d=12. At z<=4 use sum b_x<=36, hence c>=74. At z=5 the charge budget is zero by the safe-number-two bound on W. A group of size 3 would cost two, so sum b_x<=24 and c>=84.
* d=13,14 give c>=88,104 respectively, by z<=2,0 and b_x<=2,1.

For every possible d we have s(v)+(11-d)(d-8)<=11. Summing over v in S and reversing the neighbourhood sum gives 11 exc(Q)<=11 |S|. Consequently the number M of unordered edges of Q is <=117 when |S|<=26.

## A small failed-prescription lemma P54

Let F be any finite K4-free graph with at most 53 unordered edges, and X any set inducing a triangle-free graph. There is a good colouring of F (red/blue edges without a monochromatic triangle) making every edge inside X blue.

Suppose otherwise. Take an edge-minimal failure K, still prescribing only the remaining edges in X, and discard isolates. Write W for the nonprescribed positions, w=|W|, b=e(X), c=e(X,W). Every W-vertex has degree at least eight. Indeed deletion allows a prescribed colouring. A cut of its link costing at most one uncut edge would restore that vertex by using opposite spoke colours across the two parts, choosing their orientation appropriately for a possible exceptional edge. Use the seven-position triangle-free cut lemma split_of_le_seven in order67_lean/witness/SmallLink.lean.

While w>=8 and a W-vertex sees no edge of X, move it into X and minimise again. The prescription strengthens and X stays triangle-free. This process strictly decreases w. If w>=8 at termination, label each member of W by an edge of X it sees. Equal labels form an independent class by K4-freeness. If b<=3, X is bipartite, so give X two vertex colours and the W label classes at most three further colours. Pull back a blue cycle of length five containing the X pair and its red complement from this proper five-colouring. This is a good prescribed colouring, impossible. Thus b>=4.

For this closed case, c>=2w and 53>=e(K)>=4w+b+c/2>=5w+4 give w<=9. For a graph J let

    bill(J) = e(J) + sum_{u in J} max(2,8-deg_J(u)).

We have bill(K[W])<=49 from the crossing degrees. Every vertex deletion reduces the bill by at least two. Lost edges pay for all increases at surviving endpoints and the deleted vertex contributed at least two.

Consider these three families of W-graphs: all K4-free graphs of order seven, and those of orders eight and nine with bill<=49. Pad smaller W by isolates. A finite check below gives in every case except exactly K3,3,3 a function p from W to W with these properties:

* Either p(i)=i or p(i) is a neighbour.
* Colour ij red when p(i)=j or p(j)=i, blue otherwise. This gives a good colouring on W.
* For each blue edge ij with p(i)!=i and p(j)!=j, either i sees p(j) or j sees p(i).

At row x in X colour its crossing edge to i blue precisely when p(i)!=i and x sees p(i). This meets every red W-edge seen by x, so no triangle with one X-vertex is all red. If a blue W-edge were completed to a blue triangle by x, the last property would give a triangle among neighbours of x, impossible. Adjacent rows cannot both colour their edge to i blue because both would see the edge from i to p(i). Hence no blue triangle meets X twice, and X is triangle-free.

If W is K3,3,3, take any of the three pairs of parts and consider the X-vertices seeing an edge between them. If at most four, their induced graph is bipartite. Colour that one W-pair red and all other W-edges blue. At each participating row, colour crossing edges to the neighbours in one chosen part blue and all others red. Choose opposite parts for adjacent participating rows by bipartiteness. At nonparticipating rows make all crossing edges red. This is a good prescribed colouring by inspection. Thus each of the three groups has at least five rows. They are disjoint since a row seeing all three parts would have a triangle in its neighbourhood. This forces at least 27+3*5*2=57 edges, impossible.

The standalone enumeration is heads54.cpp. Compile with assertions enabled, for example

    g++ -std=c++17 -O2 heads54.cpp -o heads54
    ./heads54

Delete a minimum-degree vertex to reduce to the previous order and reinsert it on every triangle-free mask for which it has minimum degree. Every desired graph occurs up to isomorphism, because deletion preserves K4-freeness and decreases the bill. At each order, only graphs isomorphic by a verified adjacency-preserving bijection are removed. The signature hash is only a preliminary grouping. A successful head proposal is verified independently by valid on the original matrix. An unsuccessful search must explicitly verify the K3,3,3 partition. Therefore neither a missed isomorphism nor a missed head can invalidate the conclusion. No canonical-labelling software, external graph data or solver is required.

At orders one through seven the numbers of representatives are 1,2,4,10,29,120,685. At order eight, 1,155 types remain at bill<=49, and at order nine, 137. The 1,977 terminal checks give 1,976 verified heads and the single exceptional graph.

An independent certificate also verifies this step, without C++ or graph generation software. It covers the slightly stronger condition e(W)>=15 for eight and e(W)>=23 for nine, which follows from bill(W)<=49 and bill(W)>=8w-e(W). Run

    python -B Verify54.py

in a directory containing that file and heads54.json. See Manifest54.md for the coverage proof, fingerprints and counts.

## Critical stars

Use the exterior lemma above with y>=59. Suppose Q is a K4-free, edge-minimal graph with no good colouring, on q<=26 nonisolated vertices. Good means a red/blue edge colouring avoiding monochromatic triangles. Assume Q is a subgraph on S as there, with no other edge outside S. Then Q has minimum degree at least 8 on S by the standard restoration argument, so the exterior lemma applies. Let M be its unordered edge count. Write w(x)=deg_Q(x)-8 and s(x)=sum_{y~x} w(y). We have M<=117 (and M<=116 if a ten or eleven occurs, by strictness of the transport inequality there and integrality), and

    d(x)=8,9,10,11   implies   s(x)<=11,9,6,2 respectively.

Every edge of Q has at least two common neighbours by trying both colours on restoration. Every link H = Q[N_Q(x)] is triangle-free and every bipartition leaves at least two edges uncut. Otherwise use opposite spoke colours across the parts, choosing the appropriate orientation to avoid a monochromatic triangle on the single possible exceptional edge. Call such a link strong. A triangle-free graph through seven vertices admits a cut with at most one uncut edge (the standard seven-position lemma in order67_lean/witness). Thus a strong graph has order at least eight. A strong graph on eight vertices also has minimum degree at least two, by restoring a vertex of degree at most one across a cut of the other seven. Every H here has minimum degree two by the codegree bound. For t=|H|, any nonbipartite triangle-free graph on t vertices satisfies

    e(H) <= 5+2(t-5)+floor((t-5)^2/4).

Indeed, a shortest odd cycle has length r>=5 and no chord, and any other vertex has at most two neighbours on it. Otherwise an odd gap between successive neighbours on the cycle has length at most r-4, giving a shorter odd cycle. Use Mantel on the t-r other vertices and maximize at r=5. This gives 13,17,21,26 at t=8,9,10,11.

For all t=8,9,10,11 the bound improves strictly for a strong graph. Equality requires r=5 and the vertices outside this cycle inducing a complete bipartite graph, nonempty on both sides. For the equality statement in Mantel choose a maximum-degree vertex of degree D and sum the degrees over the complement of its independent neighbourhood. This gives at most D times the size of that complement, and counts every edge. Equality makes the complement independent and all cross edges present.

Label the cycle positions modulo five, and each outside vertex by i when it sees the two positions i-1,i+1 on the cycle. This label exists because equality needs exactly two cycle contacts. Every edge joins consecutive labels, by triangle-freeness. The labels on the outside complete bipartite graph lie in a three-position path. In fact two distinct labels on one side have a common neighbour label and determine it uniquely on the other, and if one side is constant the statement follows at once. The remaining two consecutive labels are singleton classes. Cutting every class-pair except their one edge contradicts strength. Thus the actual link edge ceilings are 12,16,20,25 respectively.

## Prescription and loss

In the link H of x call positions y light if w(y)=0 and heavy otherwise. Call v in H a trigger if H with v and its light neighbours removed is not strong. For any v in H let X be the neighbours of v outside H and x. There are at most 11-1-2=8 of them, and X is triangle-free. A good colouring prescribed blue on X in Q-v would extend across v by giving its spokes to H blue and all its other spokes red. Indeed its neighbours in H are independent by K4-freeness, and x has no edges to X. Thus prescribing X fails in Q-v, although it has an unrestricted colouring. Inside Q-v take a vertex-minimal induced failure containing X. It has at least 54 edges by P54, and all its vertices outside X have strong links by restoration, hence at least eight retained neighbours.

If v is a trigger, every light neighbour of v in H must be absent, because it already lost v. The root x must also be absent by the trigger and preservation of strength upon taking supergraphs. Write U for the retained positions in H, and Z=H \ U. For any such trigger,

    v is not in U,     1 + deg_Z(y) <= w(y) for all y in U,       (1)
    d(x) + sum_{y in Z}(7+w(y)) - e(H[Z]) <= M-54.         (2)

Indeed each y in U loses x and its neighbours in Z, and (2) counts edges incident to the omitted x and Z, counting each edge just once. Every U is a subset of the heavy positions. Both facts apply separately to every trigger and allow a different failure each time.

## Degree eleven is impossible

Suppose t=11. The sum of weights is at most two. If some position sees three light neighbours it is a trigger. Otherwise the light subgraph has maximum degree two. If there are no heavies then H is a disjoint union of cycles since it has minimum degree two. It has exactly one odd cycle by parity and girth of odd cycles, contradicting strength.

Choose a heavy v. It has at least one light neighbour, so removing v and all its light neighbours leaves at most nine vertices, at most one still heavy. The remaining light subgraph consists of paths and cycles. If bipartite, put the possible remaining heavy vertex on the cheaper side, paying at most one uncut edge since it sees at most two lights. Otherwise the light subgraph has exactly one odd cycle and can be cut with one edge uncut. If the remaining heavy vertex has two neighbours, we can arrange that they lie on the same side. In different components flip one component. On the odd cycle leave the sole uncut edge on the odd-length arc between them. In a common component outside the odd cycle there are at most three vertices (nine less the heavy vertex and at least five cycle positions), so the two nonadjacent neighbours have distance two. This proves that v is a trigger in all cases.

Condition (1) cannot leave any U. A singleton has at least two outside neighbours, requiring weight at least three, and two retained vertices would both have weight one but would each lose a neighbour in H. Thus all positions drop. The loss is at least 11+7*11-25=63>M-54, contradicting (2).

## Degree ten with s>=3 forces an isolated pattern among the tens

Now all weights are at most two. Take t=10, so s<=6 and there are at least four lights. A trigger exists. If any position sees two lights it is immediate. Otherwise each vertex sees at most one light. Some light l sees at most one heavy since at most six heavy-light edges are possible. Minimum degree now forces l to have exactly one heavy and one light neighbour u. Choose a heavy neighbour v of u, which cannot see l by triangle-freeness. Dropping v and its sole light neighbour u leaves eight positions with l of degree one. This is not strong.

In this classification assume s>=3. For any trigger U is nonempty since losing all ten costs at least 10+70+s-20>=63>M-54. Call a nonempty subset admissible if it satisfies the weight inequalities in (1). Under s>=3 a trigger always admits an admissible set avoiding it. In an admissible U of size r, every vertex of H[U] has degree at least one, every leaf has weight two and H-degree exactly two. Each edge leaving U has a distinct weight-two endpoint inside U. Thus r plus the number of twos in U is at most six.

We classify all possible admissible sets under the requirement that every trigger admit one avoiding it.

* r=6 leaves a component on six vertices and a disjoint graph on four. The former has a cut costing at most one and the latter is bipartite, impossible.
* r=5 permits at most one crossing edge. Each of the two halves must therefore be an odd 5-cycle, since otherwise a cut of cost at most one extends to H. Every vertex of U is a trigger because removing it leaves at most one odd cycle and a possible bridge. Outside U there can be at most one other heavy. If such a heavy exists, all six heavies have weight one and U has no crossing edge. After deleting any vertex of U, the remaining heavy subgraph is a path and possibly an isolated vertex, with at most one weight two. No admissible subset remains, since a nonempty forest of minimum degree one has at least two leaves.
* r=4. Two disjoint edges and a star are unaffordable by the leaf rule. For a path, its ends have weight two and its internal vertices weight one. All others are light. Deleting an end and its external light neighbour leaves an eight-position graph with a vertex of degree one, hence this end is a trigger. The remaining heavies form a path with just one weight two, which has no admissible subset. For a square at least two edges must leave, because the other six positions admit a cut of cost one and the square is bipartite. Thus exactly two vertices have weight two, each adjacent to one external light. Deleting such a vertex and its external neighbour again leaves a vertex of degree one among eight positions, since at least one of its two square neighbours has weight one. The surviving heavy path has only one weight two and cannot contain an admissible subset.
* r=3. The induced graph is a path, its ends of weight two. If its middle has weight two and H-degree three, its third neighbour is light. Removing the middle and this light neighbour leaves a leaf among eight vertices, but the two remaining heavies are nonadjacent. If its middle has weight two and H-degree two, removing it alone leaves two leaves among nine positions. Deleting these leaves and cutting the other seven at cost at most one proves the middle is again a trigger, a contradiction. If the middle has weight one it has H-degree two. Either endpoint adjacent to an external light is a trigger by the leaf-among-eight argument, leaving only the other endpoint of weight two and no possible cycle on the at most three remaining heavies. Thus both ends meet the same unique other heavy. This square meets the rest of H only in that one vertex, so a cut of cost one on the other seven extends across the square, impossible.
* r=2. The two vertices A,B are adjacent, both weight two with H-degree two. Write a,b for their other neighbours, which are distinct by triangle-freeness. If a is light, deleting A and a leaves B a leaf among eight vertices, so A is a trigger. An admissible set avoiding A can use at most three heavies, including B. It needs two twos, so there must be just one further heavy of weight two next to B, necessarily b, also of H-degree two. Then removing B alone leaves two leaves among nine positions, so B is a trigger. The remaining heavy pair is nonadjacent, impossible. The same applies if b is light. Thus a and b are heavy, both of weight one. They and A,B exhaust the weight budget.
* r=1 violates minimum degree and (1).

Thus every degree-ten root with s>=3 sees two other tens A,B, adjacent, and each edge xA or xB has exactly two common neighbours, the third ten and one nine. It also sees two nines and six lights. Such a root will be called large in this paragraph. Its two ten-neighbours are also large, having at least four units of weight among their neighbours. The large tens therefore partition into triangles. Each triangle needs three distinct nines by K4-freeness and 18 distinct lights since two adjacent large tens share no light. In particular M<=112, as the at most eight nonlights contribute at most 16 excess units.

Every degree-ten root with s<=2 necessarily loses its whole link at a trigger. A nonempty admissible set would have exactly two positions by the weight sum, and this pair of leaves would already cost four weight units. Thus M>=54+60+s=114+s for any such root. It cannot coexist with a large ten.

If a large ten exists, there are consequently no other tens except large ones. Two triangles would need at least 6+3+18=27 vertices, so there is just one. At most five nines remain and M<=floor((208+2*3+5)/2)=109. In its link H the only admissible pair is A,B, and all other sizes were excluded. Hence A cannot itself be a trigger. It has no light neighbours in H, so H-A is strong. Since B is a leaf therein, H minus A,B is strong as well, with at most twelve edges. For a trigger of this root, Z consists of the six lights and two nines. Its loss is at least 10+7*8+2-12=56, exceeding M-54<=55. This rules out large tens.

## Triggers at degree nine

Take t=9. There is a trigger. If a position is light, take a neighbour of it. Otherwise, suppose every vertex deletion leaves a strong graph on eight vertices. Then H has minimum degree at least three by the minimum degree condition on strong eight-position graphs. Some v has degree at least four by parity. Put A=N_H(v) and let B be the non-neighbours of v other than v. If B is empty, H is bipartite. Otherwise |B|<=4. Unless B induces a square, delete a vertex of B to leave at most one edge there, giving a cut of cost at most one with A as the other part. In the square case |A|=4 and each member of A sees precisely two opposite square positions by minimum degree and triangle-freeness. Split A into the two resulting types. The graph has five independent classes cyclically linked, consisting in order of v, the first type, its opposite pair, the other pair, and the second type. Delete one vertex of a nonempty type of size at most two if both types occur. The remaining edges from v to that type number at most one, and all other cyclic class-pairs can be cut. If one type is empty, even the original graph is bipartite. This proves the trigger claim.

H is connected because two components would have sizes at least four each, with a bipartite four-vertex component and a remaining one of order at most five. These can be cut together at cost at most one.

## Final transport

Suppose there is at least one remaining ten. Write l,h,t for the respective numbers of eights, nines, tens. Let r be the maximum neighbour weight sum among tens. We have r<=2 and M>=114+r. Since q<=26, the excess h+2t=2M-8q is at least 20+2r, so l<=t+6-2r. Also l>=10-r from any ten. Reversing the neighbourhood sums gives

    9h+20t <= 11l+9h+rt.

If r=2 this yields 18t<=11l and l<=t+2, hence t<=3 and l<=5, impossible. Thus r<=1.

In the connected link of any nine, a ten-position can have no heavy neighbour in the link. Its one possible heavy neighbour is already the root. Thus for a trigger (1) cannot retain any ten, since it would lose every link neighbour. The remaining possible nonempty U consists only of nines, which may lose no link neighbours, contradicting connectedness since the trigger is outside U. The loss is therefore at least 9+7*9+s-16=56+s. Consequently each nine has s<=M-54-56<=6. The preceding inequality improves to

    3h+(20-r)t <= 11l.

Using h>=20+2r-2t and l<=t+6-2r gives 28r+(3-r)t<=6. This forces r=0 and t<=2, whence l<=8 in contradiction to l>=10. No ten remains.

With only eights and nines, each link is connected. At order eight disconnection would require two bipartite four-vertex components. Every root admits a trigger, trivially so for the eights, and no trigger retains a nonempty U by connectedness and the weight bound one. Even the looser nonbipartite link bounds 13,17 imply losses at least 51+s and 55+s respectively. With h nines we have M<=104+h/2. At every vertex,

    s+4w <= M-54-51 <= h/2-1.

Summing now gives 13h <= q*h/2-q <= 13h-q, impossible. Thus q>=27.
