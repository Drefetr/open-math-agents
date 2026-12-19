# Pure vertices surviving a root selection

Let T be any safe set, Z the vertices outside T with no ambient neighbour in T, and k = 13 − |T|. Work in a K₄-free host without a safe fourteen. All edge labels, including those in induced subgraphs, are inherited from the host. Then every safe subset of Z has size at most k. Every vertex has at most k neighbours in Z, since its neighbourhood is safe.

Choose D ⊆ Z of size d containing no ambient bare pair. Take Y to be **any** collection of pure vertices of Z outside D. They need not be independent. The following are simultaneous upper bounds. The first four columns after k,d report the saturated base classes, visits including repetitions, maximum size of Y, and maximum size when it is required to be independent.

| k | d | Classes | Visits | Any Y | Independent Y |
|---|---|---:|---:|---:|---:|
| 7 | 14 | 48 | 215 | 1 | 1 |
| 7 | 13 | 1,316 | 3,898,469 | 3 | 3 |
| 6 | 12 | 1 | 64 | 0 | 0 |
| 6 | 11 | 17 | 1,961 | 1 | 1 |
| 6 | 10 | 25 | 418,348 | 5 | 5 |
| 5 | 9 | 2 | 5 | 1 | 1 |
| 5 | 8 | 4 | 2,772 | 3 | 3 |
| 4 | 7 | 1 | 1 | 0 | 0 |
| 4 | 6 | 1 | 243 | 3 | 2 |

The cases (7,14) and (6,12) recover the pure special cases of the earlier [extension theorem](../five/Caps.md). There the bounds apply even to arbitrary additional vertices. Here the whole table uses purity. For example at (6,11), a single surviving pure vertex must have two or three neighbours in D. At (5,9) it must have exactly three.

At (7,13), if two pure outsiders are independent and both have at most two contacts into D, then both have exactly two and their contact masks are disjoint. Three independent pure outsiders each have at least three contacts. If three pure outsiders each have at most two contacts, they must induce a two-edge path, each must meet exactly two positions, and the three contact masks must be disjoint. These statements use all the rows at the corresponding keys in the CSV.

## Using a common incidence matrix

For active support A of order a let a₀ count its vertices in Z and τ be the size of any vertex cover of the bare edges on A ∩ Z. Take D to be the complement of that cover inside A ∩ Z. One may also use any subset of this D. In particular each row with limit L gives

    |Y| > L  implies  a₀ ≤ d − 1 + τ,
    |N(T) ∩ A| ≥ a − d + 1 − τ    when T lies outside A and |Y| > L.

Here Y can contain all pure vertices outside A that lie in Z. A bound B on the total number of bare edges inside A can replace τ. For example if at least four pure exterior vertices survive a six, it hits at least 13−B, 15−B or 16−B active vertices at a = 25, 27 or 28 respectively. For a seven with two surviving pure vertices, replace these lower bounds by 15−B, 17−B and 18−B.

Given a larger independent pure family S, every root of S outside T is itself a survivor whenever T ⊆ S. For each subset T use the same original incidence columns. Add every other pure outsider missed by T. For instance, for eight independent pure roots and any six of them, the two omitted roots must pass the pair test below with the actual common base and contact masks. The CSV allows an early rejection even if only their two contact counts and their union size are known. A projected row alone establishes no host.

## Proof and verification

The [enumerator in Caps.cpp](../five/Caps.cpp) and its proof supply the saturated K₄-free graphs on d vertices of triangle-free cap k. Here cap means no induced triangle-free subset has size greater than k. This condition holds on D because D has no bare pairs. Every candidate D can first be completed to a saturated graph on the same vertices, since adding edges preserves that condition. From each enumerated completion, `remove_edges` tests every subgraph retaining the cap, with repetitions across completions. Deleting uv can create a new triangle-free (k+1)-set only through both endpoints. If deletion breaks the cap, any further weakening with that deletion still breaks it. The recursion partitions choices by the last removed edge in the current list and passes only earlier edges to the child.

For y ∈ Y put Qᵧ = N(y) ∩ D. This is independent, as a triangle through y would contradict purity. All members have degree below k in D before adding y. The induced graph on D outside Qᵧ must have triangle-free cap k−1, by adding y. These tests give the initial option list. Every base size in the table exceeds the previous cap maximum F(k−1), so no empty option passes.

Enumerate these options in nondecreasing list index, allowing repetitions, and try every adjacency pattern on Y, adding one vertex at a time. No two adjacent vertices of Y may share a contact. The graph on Y is triangle-free. Respect degree k everywhere in D ∪ Y. For each independent nonempty I ⊆ Y require

    D outside the union of Qᵧ for y in I has triangle-free cap k − |I|.

In fact a larger triangle-free subset there extends safely by I. In particular every pair for which the remaining base contains a triangle-free (k−1)-set must be adjacent. This is impossible for a pair sharing a contact. Testing the new independent subsets containing the newly inserted vertex suffices by induction. All tests survive deletion of vertices in Y, so a failure precludes all larger extensions at that branch. The verifier asserts that no branch reaches one above its tabulated limit. Reaching a listed maximum means only that the local conditions permit it.

Run from this directory with C++17 and Python 3.10 or later, assertions enabled.

    g++ -O3 -std=c++17 PureResidual.cpp -o /tmp/pure-residual
    /tmp/pure-residual > /tmp/PureResidual.csv
    cmp /tmp/PureResidual.csv PureResidual.csv
    python3 -B CheckPureResidual.py

The C++ replay prints the table and row counts to standard error. The CSV lists all 252 surviving projections for nonempty Y. Its key is k, d, |Y|, edge count on Y, sorted contact counts as a digit string, and size of the union of the contacts. A missing key at a tested (k,d) forbids that combination. The visit count includes repetitions. The last columns give one local witness as decimal masks for the adjacency rows on D, the Qᵧ rows on D, and the adjacency rows on Y. Bit zero denotes the first vertex in its own part. The Qᵧ rows follow the order of Y and may appear in a different order from the sorted digit string.

The Python checker independently inspects those local witnesses, including every choice of an independent subset in Y and every completion to k+1 in D. Completeness of the forbidden entries uses the C++ search. Edges in the displayed interior may be marked through absent ambient witnesses. The tests impose neither that realisation nor criticality.
