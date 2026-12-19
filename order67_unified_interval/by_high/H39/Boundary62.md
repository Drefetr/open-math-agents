# At least 62 edges outside a failed blue prescription

**Lemma.** Let F be a finite K₄-free graph and X a vertex set inducing a triangle-free graph. Assume either

* F has at most 23 vertices and X has at most 13, or
* X has at most 9 vertices, with F of arbitrary order.

If no red/blue edge colouring of F without monochromatic triangles gives blue to every edge of F[X], then

    e(F) ≥ 62 + e(F[X]).

In particular, F need not be critical or initially colourable. The second term counts all prescribed edges, including any that would be redundant. The proof is computer-assisted outside Lean. The argument extends the minimisation in `critical_transfer/round11/Proof.md` at the comparison revision. Paths in the proof are relative to `order67_unified_interval` unless stated otherwise.

## The movable prescription

Write W for the complement of X, w for its size and c for the number of crossing edges. Suppose the number of edges meeting W is at most 61. Keep the edges in X fixed. Delete edges touching W as long as failure persists and discard isolated vertices of W. Every remaining edge touching W has at least two common neighbours, since a colouring without it must forbid both colours on restoration. Every vertex in W has a triangle-free link in which every bipartition leaves at least two uncut edges. Otherwise restore it with opposite spoke colours on the two sides, choosing the orientation to avoid a monochromatic triangle on the possible exceptional edge. Deleting a nonisolated vertex in W allows the starting colouring by edge minimality. The seven-position result of `critical_transfer/Sender.md` gives degree at least eight. Thus

    61 ≥ e(W)+c ≥ 4w + c/2.

In the second case of the lemma, w≤15. At w=15 there are at most two crossing edges. Every triangle crossing the cut has two crossing edges, so a nonempty cut here contradicts the two-common-neighbour property. At zero we may discard X, since it is triangle-free and its prescribed colouring is then separate. In all cases at most 23 vertices remain.

Whenever a member of W sees an independent set in X, move it into X and minimise again. The prescription becomes stronger, no triangle enters X and the number of edges meeting W cannot increase. By the ten-position extension in `critical_transfer/round3/Local.md`, we cannot reach w≤10. Indeed a move from eleven would leave at most thirteen positions in X. Stop when every W vertex sees an edge of X. Then c≥2w and 61≥5w, leaving w=11 or 12.

## Star conditions and twelve outside positions

Call the degree-eight vertices of W light and treat all other vertices, including X, as heavy. We use the order-independent eight- and nine-link seeds of `critical_transfer/round3/Seeds.py`, exactly as justified under **The link tests** in the Round 11 proof. Only the graph and the heavy mask are used. The starting colourings for the restorations exist by minimality of the edges touching W. The tested stars are all centred in W and every changed edge touches W, so keeping all prescribed edges fixed is permitted.

In each seed try every subset of heavy positions as X neighbours and require that subset to span an edge. The checker verifies three immediate consequences.

* A light centre has at most five light neighbours.
* At a light centre with exactly two X neighbours and five light neighbours, the sole remaining heavy neighbour has at least three neighbours among those five lights in the link.
* At a nine with exactly two X neighbours and at least six light neighbours, each of these lights sees at most two other lights in the link.

Suppose w=12. Twice the edge bound gives

    Σ over W of (degree−8) + (c−24) ≤ 2.

If all are light then some vertex has just two X neighbours and six light neighbours, impossible. If W contains one heavy then c≤25, so at least ten lights have exactly two X neighbours. All ten must see the heavy. Its degree is at most ten and it needs at least two contacts in X, impossible.

Otherwise W consists of two nines and ten lights, all with two contacts in X. Each light must see a nine. At most fourteen incidences to the lights are available at the nines, so some light sees just one nine. This pair must have at least three common lights by the second seed consequence. The nine has at least six light neighbours, contradicting the third consequence.

## Eleven outside positions and the same X columns across links

By the head criterion of `critical_transfer/round4/Sparse.md`, the induced W graph must be among the 1,001 exceptional graphs of the eleven-position census, an imported computation documented in `../order67_exchange45/README.md`. As in Round 11, the codes in `../order67_exclude45/residual11_exc.txt` encode edge ij for i<j in bit j(j−1)/2+i.

For each W graph try every possible light mask L. At internal W degree d, a light needs d≤6 and every heavy has total degree at least max(9,d+2). The degree sum on W is at most 61+e(W). First use the Round 11 signature of each position of the induced W link, recording light status, degree and light-neighbour count in that link. A light centre requires a matching eight-seed signature. A heavy centre needing at least nine but lacking a matching nine signature must use at least ten. Try every further promotion of nines to ten allowed by the remaining degree budget. All degrees at least ten are left unrestricted in the next tests.

For each centre i still assigned degree eight or nine, map its labelled W neighbours bijectively to the W positions of a candidate seed. Require exact induced adjacencies and light status. Record one slot per X neighbour, with mask the subset of W neighbours of i adjacent to that X vertex. Keep repeated masks with their multiplicities. Thus the real graph gives one surviving tuple per such centre.

A single X vertex has a column K, its subset of W neighbours. Whenever i belongs to K and has a tuple, that tuple must contain the slot mask K intersected with the W neighbours of i. Start with all nonempty columns. Drop columns without compatible tuples and tuples with any unsupported slot. For each adjacent pair of tested centres require the counts of slots containing the opposite position to agree, since both count the common X neighbours. Iterate and branch on the tuple at one centre until each tested centre has a fixed tuple. Actual assignments survive along at least one branch. Columns supporting different slots need not be simultaneously realisable.

## Colour check at every leaf

Give every edge in X blue. At unrestricted centres use all red crossing edges. At each tested centre select at most one slot for blue and colour its remaining crossing edges red. This handles every triangle meeting X twice. Require a good colouring on W and use these sufficient conditions at each W edge ij.

* For a blue edge, at least one end has no selected slot containing the other end. This rules out a blue triangle with any common X neighbour.
* For a red edge, require at least one tested end. Require either zero common X neighbours or exactly one with a blue slot at one end. Thus there is no red triangle through X. A single tested end suffices to know the common count.

The Boolean search only proposes colourings. The checker verifies these conditions on each actual returned assignment, including triangles of W, without relying on a negative solver answer. In a real graph choose any matching from the listed slots at each tested centre to its actual X neighbours respecting the masks. The conditions work for every such matching.

The replay checks 1,001 W graphs, 387 graph/light-mask cases after the first bounds, 449 degree cases and 88 colourings at surviving leaves. This contradicts every possible failure at the stated budget.

## Application to a closed neighbourhood

In an edge-minimal witness of order 28 take centre x, H its neighbourhood, start v in H and forced omissions x and z with v in z⊆H. Use the failed prescription on X equal to the neighbours of v outside H and x. The failure persists on F obtained by deleting x and z when these are absent from a fixed minimal failure. Hence the lemma applies at |X|≤9. If |F|≤23 and the witness has maximum degree twelve, enlarge X by the surviving common positions N(v) in H outside z, giving at most eleven vertices in the enlarged prescription. For each such position c, the edge vc has another common neighbour besides x. That neighbour lies outside H by K₄-freeness, hence in X. The enlarged edge count therefore increases by at least the number of added positions.

Another start at the same centre may force v to survive in a strong link with exactly eight remaining neighbours, all in X. Then X contains a strong eight-link and thus at least ten edges by the eight-link list. This uses two implications on the same prescribed set without asserting simultaneous deletions in a single failure.

## Replay

Run `python3 -B Boundary62.py PATH_TO_SEEDS` here with assertions enabled. The argument can be the seeds file or its containing directory. A second argument optionally gives the eleven-position census path. The checker pins both input hashes. Only the Python standard library is required for this step.
