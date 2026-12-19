# Prescribed paths at order 26

Take one K₄-free edge-minimal obstruction Q of order 26 without isolates,
of maximum degree at most 13. A good red/blue edge colouring avoids
monochromatic triangles. Let P = abc be a path in the link of v, so ac
is absent. If an induced subgraph of Q−v containing P has no good
colouring giving ab and bc the same prescribed colour, its omissions
are bounded as follows. The bound uses only Q and is independent of H,
the ambient graph and the other witnesses.

| M at most | E_Q = 2M−208 at most | Minimum order of failure | Further omissions beyond v at most |
|---:|---:|---:|---:|
| 113 | 18 | 25 | 0 |
| 115 | 22 | 24 | 1 |
| 116 | 24 | 23 | 2 |

## Counting an edge-minimal failure

Choose a smallest such induced failure and then an edge-minimal failure
K inside it keeping both path edges. Write O for the omitted vertices,
k = |O|, W for the vertices of K off P and w = 23−k. The
[order-18 prescription](../round3/Local.md) for arbitrary K₄-free
graphs gives k ≤ 7. Write m and T for the edges and triangles of K and
put X = Σ over W of (d_K−8), F = e_K(W,P). Thus 2m = 8w+X+F+4.

Use the folded triangle matrix and the local tests from
[Path20, first section](../round4/Path20.md). Here are the details
of the transfer. After adding the two path columns together the
triangle-by-edge matrix has full column rank. A nonzero kernel vector
would give signs of both kinds in every touched triangle. Its zero
edges can be coloured by minimality of K if the path coordinate is zero,
and by restricting a good colouring of Q−v otherwise. In the latter case
flip signs if needed to give both path edges their prescribed colour.
Thus T ≥ m−1.

Every edge meeting W has codegree at least two by trying both colours
after its deletion. Restoring a deleted root in W shows its triangle-free
link has no cut leaving at most one uncut edge. Thus its degree d is at
least eight by [Sender](../Sender.md), and its link has independence
number at most d−4. Indeed if three positions cover all edges, put those
three together opposite the rest when they span at most one edge. If
they span a path, every remaining position sees at most one side of
its bipartition by triangle-freeness. Thus each codegree at this root
is at most d−4.

Mark just the eights in W light, putting all of P in the heavy class.
As in Path20, the two-star and four-star tests for light edges and
diamonds, and the triangle, pair and endpoint tests of
[TenPrice](../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/TenPrice.md)
restore only stars in W. Their starting colourings exist by minimality
and each change preserves the prescription. The only properties needed
of the neighbours marked heavy are that they are outside the tested
light positions and are counted as heavy in the prices. Thus at roots
in W the local inequalities of TenPrice apply through degree 13,
including its direct bound at 13.

For a crossing edge e between W and P let p be its codegree, r the
number of common neighbours on P, and C its TenPrice charge if its W
end is light, zero otherwise. Summing the local inequalities on W
cancels internal prices. With t denoting a vertex's triangle count,

    104 Σ_W t ≤ 488w + 1680X + Σ_e C − L,

where L ≥ 0 is the summed local slack. A triangle meeting P has either
one or two path vertices, giving 104 Σ_P t = 52 Σ_e (p+r). Use
312T ≥ 312(m−1) to deduce

    760w + 312 ≤ 1524X + Σ_e (C + 52(p+r) − 156) − L.

Each crossing summand is at most

    328 + 30r − 118 max(0,4−p) + 28 [p=9].

Indeed at a light end p ≤ 4 and the number of common heavy neighbours
is at least r. At any other end p ≤ 9. The price table check is in
[Path26.py](Path26.py). A p of nine requires a degree-13 root in W.
Its link has at most 37 edges by TenPrice, so its slack is at least
488+1680·5−104·37−276·13 ≥ 3·28. This pays for all such exceptions.

## Using the three path links

Each path edge has a common neighbour in K. Otherwise take a good
colouring of Q−v, swap colours to prescribe the other edge, restrict
and recolour the triangle-free edge. Let x,y be the codegrees in K
of ab,bc respectively. Write d for degree in K at a path vertex.
It is at most 12 since v is missing.

At a or c the link is nonbipartite. Otherwise start with a good colouring
off this endpoint giving the other path edge the prescribed colour,
and orient the bipartition of the spokes to agree on the required edge.
Hence d ≥ 5 and the link has at most

    t* = 2d−5 + floor((d−5)²/4)

edges. This is the shortest odd cycle bound of TenPrice. For a shortest
odd cycle of length s every outside position has at most two neighbours
on it, and Mantel bounds the rest. Also every independent set misses
at least three cycle vertices, so x ≤ d_a−3 and y ≤ d_c−3. At d = 5
the link is a five-cycle and the corresponding codegree is two.

At b the link cannot admit a bipartition putting a,c on the same side,
since then both spokes can be prescribed at once starting from a good
colouring off b. Thus d ≥ 4, as a,c are nonadjacent. Use t* = floor(d²/4)
there and x,y ≤ d_b−2.

At each path vertex put f equal to its number of neighbours in W and
h equal to the sum of the codegrees on its incident path edges. Thus
f is d−1 at the ends and d−2 in the middle, and h takes values x,x+y,y.
For the incident crossings, Σ r = h and Σ p ≤ 2t*−h. Consequently
their total charge after paying the degree-13 exceptions is at most

    B(f,h,t*) = 328f + 30h − 118 max(0,4f+h−2t*).

Write B_P for the sum of these three bounds. We require
760(23−k)+312 ≤ 1524X+B_P.

## Omitted vertices and arithmetic

Now take all degrees and edges in Q and call eights light there.
Write E_U for the sum of degree excesses over eight on U. Set

    R = e_Q(O) − E_O,
    s_i = |N_Q(i) ∩ O| − (d_Q(i)−8)   for i in P,
    S = s_a + s_b + s_c.

The cut from O to W, of size 8k+E_O−2e_Q(O)−e_Q(O,P), is lost in K.
Hence X ≤ E_Q−8k+2R+S. Individually s_i ≤ min(k,8−d_K(i)).

For k = 2,3,4 use the small O cases of
[Path20, omitted vertices](../round4/Path20.md). They count only
O and P, using K₄-freeness and the all-light diamond exclusion in Q.
At k = 2, R ≤ 1 and equality implies S ≤ 3. At k = 3, R ≤ 3 and
equality gives an all-light triangle. A light path vertex then sees
at most one triangle member and a heavy one sees at most two, giving
s_i ≤ 1. At R = 2, O contains a triangle or is an all-light path,
giving s_i ≤ 2. At k = 4, R ≤ 4 and equality gives S ≤ 8.

For k = 5,6,7 Turán gives at most 8,12,16 edges on O respectively.
If O is all light, Mantel suffices unless there is a triangle. In that
case each other vertex touches it at most once, and the remaining
k−3 vertices span at most 1,3,5 edges respectively. For k = 6 or 7
attaining Turán equality with only one heavy vertex is impossible.
Deleting that vertex from the complete tripartite graph of part sizes
2,2,2 or 2,2,3 leaves a light diamond. Hence R ≤ 7,10,14 respectively.

Each line in the table gives upper bounds on R, each s_i and S for
one of these cases. Enumerate the three path degrees and x,y within
the ranges above. For each tuple use

    S* = min(S cap, Σ_i min(s cap,8−d_K(i))).

The upper column maximises 1524(E_Q cap−8k+2R cap+S*)+B_P.
Every maximum falls short of 760(23−k)+312.

| k | E_Q cap | R cap | s cap | S cap | Upper | Required |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 18 | 1 | 2 | 3 | 15538 | 16272 |
| 2 | 18 | 0 | 2 | 6 | 15252 | 16272 |
| 3 | 22 | 3 | 1 | 3 | 15184 | 15512 |
| 3 | 22 | 2 | 2 | 6 | 15252 | 15512 |
| 3 | 22 | 1 | 3 | 9 | 15204 | 15512 |
| 4 | 24 | 4 | 4 | 8 | 14420 | 14752 |
| 4 | 24 | 3 | 4 | 12 | 13352 | 14752 |
| 5 | 24 | 7 | 5 | 15 | 13352 | 13992 |
| 6 | 24 | 10 | 6 | 18 | 10304 | 13232 |
| 7 | 24 | 14 | 7 | 21 | 10304 | 12472 |

The minimum failure suffices because any larger induced failure omits
fewer vertices. Run `python3 -B critical_transfer/round5/Path26.py`
from `order67_unified_interval` to replay all table and crossing-price
checks with integers. This proof uses the cited computer-assisted local
and path lemmas. The new argument is unformalised.
