# Adjacent classes and one-sided constraints

**Result.** At first-failure order one may prescribe any edge of an adjacent pairing and, in odd order, any singleton outside it. Keeping individual bare contacts gives a triangle-free comparison even when the corresponding full parity equations are inconsistent. Every set of at most three classes selected by this comparison has safe representatives. The remaining obstruction is an incompatibility of triangle choices along alternating paths on the selected classes.

Use one four-clique-free graph $G$ of order $M(C)+1$ and safe cap at most $C$ at the least failing cap, with $M(c)=R(3,c+1)-1$. A safe set avoids bare edges and triangles. Only the stronger prescription in section 1 uses the earlier separator and merge results. Sections 2 to 5 work on any given adjacent pairing.

## 1. Choosing the pairs

For positive $a,b$ take disjoint triangle-free extremizers of orders $M(a),M(b)$. Pick one vertex $u,v$ in each respectively. Add $uv$ and a new vertex joined to the two **old** neighbourhoods. The latter union is independent even after adding $uv$. An independent set containing the new vertex cannot attain both old caps. An old maximum avoiding an anchor's neighbourhood must contain that anchor. This proves
$$
                       M(a+b)\ge M(a)+M(b)+1 .
$$

For a separator $Z$ with $q\ge2$ remaining components let $a_i$ be their intrinsic safe ranks. The union of intrinsic safe sets is originally safe, so $\sum a_i\le C$ and every $a_i<C$. Smaller-cap comparison and iteration give
$$
 M(C)+1\le |Z|+\sum_i M(a_i)\le |Z|+M(C)-q+1 .
$$
Thus $q\le |Z|$. In even order this gives Tutte's condition. In odd order delete any specified singleton first. Removing $s$ further vertices leaves at most $s+1$ odd components and their count has the parity of $s$, hence at most $s$. This proves the basic matching claim, including free choice of the singleton.

**Prescription of an edge.** Use the inherited [ordinary merge and comparison through twelve](../111-synthesis/Bridge.md) and [exclusion of separators of size at most three](CoupledSeparators.md) in the minimum-marked first failure. In fact
$$
                          q\le |Z|-2\qquad(q\ge2).
$$
For $q=2$ this is the separator result. For $q\ge3$ and some $a_i\ge3$, start with that rank. Each ordinary merge adds at least two beyond disjoint union since the larger input is at least three. This gives $|Z|\ge2q-1$. If all $a_i\le2$, then $\sum_i M(a_i)+q\le3C$ using $M(1)=2,M(2)=5$. For $C\ge13$ one has $M(C)\ge3C+1$ by the [13-vertex circulant and remainder graphs](PoolTransfers.md#5-pricing-the-remaining-alternatives). Indeed $C=4h+t$ gives at least $13h+3t-1$. This proves the claim.

Delete the endpoints of the prescribed edge, and in odd order also the chosen singleton. For any further deletion of $s$ vertices the number of odd components is at most $s+1$ by the stronger bound, including when at most one component remains. Parity gives at most $s$. Apply Tutte and restore the prescribed pair. Thus one can, for example, arrange for a chosen triangle to use a repeated class, with its tip as the singleton in odd order.

## 2. Keeping the actual contacts

Fix the matching $M$ and let $H$ consist of $M$ and **all** original bare edges. A triangle in $H$ could use no bare edge and cannot consist of matching edges. Therefore Ramsey order gives an independent selection of $r=C+1$ distinct classes in $H$. We may change the chosen representatives. Call a set of classes *admissible* if it has a transversal independent in $H$.

A bare contact across two classes excludes any other contact sharing either endpoint, since the other class is an edge. Thus bare contacts form a partial matching. Two bare contacts impose a parity equation on selected bits. On a triangle of full equations an inconsistent sum would give a triangle of forbidden bit pairs, hence of bare edges. This verifies the full-match consistency in the [parity construction](RamseyDecoding.md).

A lone bare contact forbids just one choice of two bits. Completing each such contact to a matching can introduce fictitious triangles. For example use classes $a_0a_1,b_0b_1,c_0c_1$ with crossing edges $a_0b_0,b_0c_0,c_1a_1$ only. These are bare, but matching completion imposes three inequalities on a triangle. Retaining one-sided constraints also handles a singleton without completing its contacts.

## 3. The exact three-class statement

Two classes always admit safe choices. For three double classes there is always a bare-free transversal. If there is a single bare contact between the first two classes, fix a representative in the third. It leaves at least one choice in each of the first two. Failure forces both endpoints of that single contact, by bare contacts to their two mates. At most one representative in the third class can do this. If there is no single contact, the full equations form a forest or a consistent triangle.

For two double classes and singleton $s$, the only possible failure is that $s$ has bare contacts to $a,b$ in the two classes and their mates $a',b'$ have a bare contact to each other. Indeed a full matching cannot obstruct two forced choices, since then $ab$ would be bare too, giving a triangle with $s$. The obstruction is a five-cycle
$$
                       s,a,a',b',b,s
$$
with three specified bare edges and two matching edges. It actually occurs on a bare pentagon. Such a triple is never admissible in $H$.

Finally, if a bare-free transversal of three classes is an original triangle, switch any doubled representative to its mate. It cannot have a bare edge to either remaining point since each saw the old representative. It cannot see both, since the four vertices would form a four-clique. Thus **every admissible triple is decodable**, including with a singleton. A minimal insoluble set inside an admissible projection has at least four classes.

## 4. An exact test for decoding a selected set

For a point $x$ write $\bar x$ for its mate. Give a singleton a formal dummy mate and require the real singleton whenever its class is used. Build a digraph on positions. For each bare edge $xy$ in distinct classes insert
$$
                    x\longrightarrow\bar y,\qquad
                    y\longrightarrow\bar x .
$$
On a class set $X$ retain only its classes. A path corresponds to alternating bare steps and matching steps. Paths of length zero count. The singleton pin is treated as a separate request.

On an admissible $X$ a set of requested positions extends to an independent transversal exactly when no request reaches the mate of any request, including itself. Include the singleton request when applicable. Necessity is propagation. For sufficiency close the requests under reachability. If this reaches opposite positions from two requests, reversing and complementing one path gives the forbidden path. Otherwise overwrite any existing independent transversal on the forced classes. A newly violated bare edge would have forced the opposite choice at its other endpoint.

For every original triangle using three distinct selected classes choose one position $x$ to avoid, requesting $\bar x$. Then $X$ has a safe transversal **if and only if** these choices can be made without a forbidden path. One direction follows by choosing an omitted point of each triangle in a safe transversal. The other follows by closure. Equivalently build one list of up to three requests per triangle and forbid two entries together whenever one implies the opposite of the other. Remove self-conflicting entries and include the singleton pin. All conflicts arise from the same restricted digraph.

There is also a uniform sufficient test. Choose one omission per triangle in advance, active only when its three classes are selected. For each pair of records (possibly equal), test each simple directed path from the first request to the mate of the second. Include the singleton record with its one-class support. Reject these designations if the union of path classes and both record supports is admissible and has size at most $r$. This is exact for the designated choices on all admissible projections of size at most $r$. Necessity uses that union itself, and sufficiency follows by restricting a conflict to a simple path. Passing gives a safe set of size $r$ directly by Ramsey order. Different choices for different projections can still succeed if the uniform test fails.

## 5. Why adjacency alone is insufficient

For each of three triangle vertices $x_i$ take a disjoint odd cycle of length $2t_i+1\ge5$ with root $y_i$ and add $x_i y_i$. Use the three root edges as pairs and match each remaining even path consecutively. The root edges are compulsory in every perfect matching by oddness. All edges except the central triangle are bare.

In a transversal of all classes, choosing $y_i$ would require $t_i+1$ independent points of its cycle. Thus all three $x_i$ are forced. The projection is admissible since the triangle is absent in $H$, but it cannot be decoded. It is minimal. Omitting a central class permits alternating choices in all remaining paths. Omitting a path class removes two consecutive vertices from that cycle and permits an alternating choice including the root on the remaining odd path. This avoids the central triangle. Equivalently each root has a directed implication path to its mate around the cycle. The obstruction uses arbitrarily many classes.

Writing $h=\sum_i t_i$, the order is $2h+6$ and the safe rank is $h+2$. Each cycle contributes at most $t_i$ and the triangle at most two, attainable together by avoiding the roots. Disjoint edges and pentagons give $M(h+2)\ge 2(h+2)+\lfloor(h+2)/2\rfloor$. This graph has a cut vertex and lies below first-failure order. It only refutes a guarantee from adjacency and admissibility alone. The first-failure question is whether the freedom to choose a matching can always yield a decodable Ramsey selection. No such choice theorem is proved here. [Checks](adjacent_classes.py) test the local statements and the decoding criterion.

## Verification

Run **python -B adjacent_classes.py**. Construct **Decoder(classes, g)** with edges encoded as frozensets, using an ordered sequence of adjacent pairs and optionally one singleton. None is reserved. For a set of zero-based class indices, **solve(selected, False)** tests admissibility and **solve(selected)** searches the triangle omissions and returns safe representatives if possible. Both use bare status in the full original input. The implementation computes reachability, checks for a mutually reachable pair of opposite literals (the standard two-clause inconsistency criterion), and extends consistent requests by greedily fixing remaining bits. If both choices at a free class failed, each would imply its opposite or conflict with an already forced bit. The latter would force a choice by reversed implication, and mutual implication was excluded.

The three-class checks enumerate graphs containing the specified matching on the classes alone. Among 2,827 four-clique-free inputs with three double classes, all triples decode. With a singleton, four of 220 inputs are inadmissible, exactly as in section 3. The symbolic proof also covers external tips. The cycle examples check minimality on 9, 12 and 18 classes. These are local checks of paper arguments, with no new order bound or formal verification.
