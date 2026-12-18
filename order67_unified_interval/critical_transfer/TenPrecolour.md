# Link precolouring at degrees eight, nine and ten

**Result.** Under the [transferred order-24 hypotheses](Order24.md), the local calculation reduces 2,392 ten profiles to 907. [Frontier.md](Frontier.md) then removes eight more populations using compatibility across edges. All calculations here use Q alone.

## Small complements of an all-blue set

Suppose X is triangle-free and the prescription colouring its edges blue fails to extend to a good colouring on the induced subgraph on X and W, chosen with W minimal. As in Sender.md each member of W has degree at least eight there. The pivot-free head rule colours X blue. By the earlier census on ten positions, the only possible exceptions at size at most ten after padding by isolates are a graph containing K₃,₃,₃, excluded anywhere in Q by checkpoint 08, and the graph J. See Section 3 of the 46-high proof. Thus |W| ≥ 10, with equality requiring J.

Write J as an independent triple A joined to D, a K₃,₃ with one edge subdivided. The six original vertices of D each have six neighbours in J inducing a K₃,₃. In the link of such an original vertex x call its neighbours outside J the extras. They all lie in X. Each extra can see at most one side of this K₃,₃. Delete x and extend the prescription by minimality. At x give the spokes to one side red, the other blue. Extras seeing the red side receive blue, all remaining extras red. The only possible monochromatic triangle uses two blue extras, since all edges among extras are blue. Therefore two adjacent extras see the red side. Interchange the roles of the sides. At least four extras are required, with two adjacent ones seeing each side. In particular, no one extra can see an entire side since its partner must see a disjoint nonempty subset by triangle-freeness of the link. Counting contacts from the six originals, the triple and the subdivision vertex gives e(W,X) ≥ 24+3+3 = 30.

Suppose |W| = 11 and z in W sees an independent subset of X. Colour X together with z blue. The prescription still fails, and the preceding argument forces W minus z to be J and minimal for this enlarged prescription, because a smaller complement always works. In J the neighbours of z form a triangle-free set of size at most five. Indeed, if z sees any of A, the D contacts are independent and number at most three. This follows directly since an independent set of originals lies on one side or consists of the two old ends of the subdivided edge, and the new vertex misses only two originals per side. Six contacts would therefore include all of A and at least one original, impossible by the preceding full-side restriction. With no contacts in A, six or more in D omit at most one vertex. Some original among the contacts has all three of its D-neighbours present, also impossible. Thus the number r of contacts of z in J satisfies r ≤ 5, giving

    e(W,X) ≥ 30 − r + (8 − r) ≥ 28.

Such a z always exists at e(W,X) ≤ 21. Two further cases guarantee it when the prescription fails.

* If X has at most three edges, it is bipartite. If every vertex in W sees an edge in X, label each by one such edge. Equal labels form an independent set by K₄-freeness. Use two vertex colours for X and three different vertex colours for W. The edges of the resulting K₅ of colours can be coloured with a blue five-cycle and its red complement, choosing the two colours used in X adjacent in blue. Pulling back gives the forbidden extension.
* If |X| ≤ 4 the only additional case is a four-cycle. Write X as the complete bipartite graph on a,b versus c,d. Give a,b the vertex colours 0,2 and c,d colour 1. Assuming all W see an edge in X, a vertex seeing c gets colour 3 if it sees b and colour 2 otherwise. A vertex missing c gets colour 4 if it sees a and colour 0 otherwise. Each colour class in W shares one X edge, respectively bc, ac, ad, bd. The assignments avoid coincidences on crossing edges. Pull back the blue cycle 012340 and its red complement as above.

Consequently |W| ≥ 12 whenever e(W,X) ≤ 21, or whenever e(W,X) ≤ 27 and either of the last two conditions holds.

## Forcing omissions

Let v have degree n in {8,9,10}, link S and remaining set R of size 23−n. Write t for the number of edges in S and s for the sum of the degrees of its vertices minus 8n. For M edges of Q, put B=2(M−96). Then

    e=e(R)=M−8n+t−s,       e(S,R)=7n+s−2t,       weight(R)=B−(n−8)−s.

Here weight is degree excess over eight in Q. Every member of R has at least one neighbour in R, or it could copy v after deletion. At a ten the contact bound 4+D in checkpoint 11, D=28+s−2t, raises this minimum to d=max(1,4−D). Use d=1 otherwise.

Select X inside S such that colouring all of Q[X] blue permits the spokes at v under every completion to Q[S]. This prescription cannot extend to Q minus v. Take W minimal for failure as above. Delete from S minus X every eight. Also delete each nine having degree five in S. If retained it would have degree eight in X together with W and retain the five common neighbours with v as an independent set in its link. This is impossible. Each w in W has a link with at least two uncut edges in any bipartition by the extension test after deleting w. A triangle-free eight-link satisfying this cut test has no independent five by the critical-link bound. Now repeatedly delete a nine with one deleted neighbour and a ten with two, since v was lost already. All deleted positions Z are outside W.

For |X|=3 the induced graph must be a path. A prescription with at most one edge would extend to Q minus v by minimality and colour interchange. By [Path18](Path18.md), using checkpoint 08 to exclude K₃,₃,₃, the induced graph on X and W has at least nineteen vertices. Thus |Z|≤4. If r vertices of R are omitted then r≤4−|Z|. At least

    P(r) = max(0, rd−2 floor(r²/3))

edges join the omitted positions in R to the retained ones by the minimum degree and the K₄-free edge bound. Each retained member of R can lose at most its weight in neighbours. Therefore

    e(Z,R) ≤ weight(R) + max over 0 ≤ r ≤ 4−|Z| of (r |Z| − P(r)).

This also holds if W omits further positions of S. In counting losses we only use Z and the omitted positions in R.

## Enlarging the prescription

Now for any original size of X add all unpeeled positions of S minus X to X, and prescribe all its edges blue. The same deletions work since none of the added positions was used as a deleted neighbour. The enlarged prescription still permits the spokes under every completion. Take a fresh smallest W for failure. We now have W contained in R. Set c=e(X,R), the sum over the enlarged X of Q degree minus one minus link degree. In this paragraph Z=S minus X.

Try all r=0,…,13−n omissions from R. Write w=23−n−r. At least L=max(ceil(rd/2), rd−r(r−1)/2) edges of R meet the omitted vertices, and at least P(r) go from them to W. Say X is simple here if it has at most four vertices or at most three edges.

* At w=10 require c≥30 and e≥31+L since J has 31 edges.
* At w=11 require c≥28 for simple X and c≥22 in every case.
* Use g=12 for w=10 or for w=11 with simple X. At w=10 the six originals have degree ten in X together with W. In the latter case we can move z into the blue set as above. The same six vertices of J have degree ten in the unchanged union. Elsewhere use g=0.

The following inequalities are necessary for at least one r.

    8w+g ≤ 2(e−L)+c,
    7n+s−2t−c ≤ B−(n−8)−s−g + r|Z| − P(r).

The first counts degrees in W. The second counts the contacts of Z into R, charging losses as before. The six vertices responsible for g when positive cannot afford any losses, and their weight of twelve was included in the original allowance.

## Exhaustiveness of the tests

For each link assign the spokes in all ways. An edge with identically coloured spokes must receive the opposite colour. The other edges are free. Mark all permitted colouring words. The C++ subset calculation tests whether all submasks of the free positions outside Q[X] are marked. The Python calculation instead intersects the set of blocked colourings with the prescribed colour at each edge in X. Both keep inclusion-minimal successful X. Testing a subfamily gives necessary conditions regardless of whether larger prescriptions would cut further.

Both calculations independently derive all remaining labelled rows and the least M in 105–108 for each. All tests are monotone in M. The five counts on each line below correspond to those four minima and exclusion at all four values. These are labelled tests before applying the population counts.

| n | 105 | 106 | 107 | 108 | Excluded |
|---|---:|---:|---:|---:|---:|
| 8 | 6,282 | 214 | 480 | 1,100 | 7,122 |
| 9 | 25,875 | 11,705 | 7,089 | 16,759 | 324,300 |
| 10 | 6,548 | 4,842 | 23,029 | 59,520 | 7,385,110 |

The 163,443 surviving rows are compared individually. For each triple (t,j,k) of link edges, nine neighbours and ten neighbours at a ten, tenPrecolour.txt records the five counts. Requiring some supporting row by M gives tenPrecolour.csv. Its 907 profiles split as 25,181,371,330 by M.
