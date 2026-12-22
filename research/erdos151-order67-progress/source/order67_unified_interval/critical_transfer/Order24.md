# What a 24-vertex core would require

**Update.** This file describes the inputs to [Frontier.md](Frontier.md), which removes eight further populations. The current table is [frontier.csv](frontier.csv).

Let H be between 33 and 43 inclusive under the [host hypotheses](README.md). Let C support an edge-minimal noncolourable marked subgraph Q with 24 vertices. All degrees in the tables below are in Q. Write a,b,f for counts at degrees eight, nine, ten, respectively, M for edges, T for triangles.

**Necessary conditions.** Every such Q has maximum degree ten and T ≥ M+1. The first assertion uses the existing order-43 calculations through checkpoint 44ThreeHeavy and the [precolouring argument](Sender.md). The [strict inequality](Strict.md) is independent of those calculations once the degree and edge bounds hold. The distribution list is a relaxation. No realisation of a listed distribution is established.

| M | Possible f | Minimum sum of link edges | Imported ten profiles |
|---|---|---|---|
| 105 | 1–6 | 318 | 364 |
| 106 | 1–9 | 321 | 637 |
| 107 | 1–10 | 324 | 776 |
| 108 | 4–9 | 327 | 615 |

Here b=2(M−96−f) and a=24−b−f. This leaves 31 populations. The table `ten44.csv` is the unchanged input from checkpoint 44ThreeHeavy, including the distinction between individual tens and possible maximisers. Its last column is a flag, not an exclusion of nonmaximising vertices. At each ten the number of neighbours of degree at least nine is at least three and its link spans 11–16 edges. With j nines, k tens and t edges in that link the residual thirteen positions span M−80+t−j−2k edges.

## Dependency check for the order-43 continuation

Numbers and short titles refer to `order67_exclude43/Order67Continue43_*.md` in the project's continuation snapshot through 44ThreeHeavy. The audit uses those files even if a shorter Git history is checked out. The snapshot of `order67_three/Transfer.md` also audits 01–14Links. The signed deletion argument in Order67Middle is unnecessary.

1. **Exterior.** The 43 vertices of Y outside C include at most ten original lows. The [order bound](README.md) gives a good colouring of Y together with any specified thirteen vertices of C. Use a common colouring within a simultaneous comparison. There is no assumption about extending an already fixed colouring to more vertices.
2. **01–12.** Read the inner class as C and count contacts into Y in G. The orientation restrictions on twelve-sets in 01 concern Q. The private index shifts by three. The sharpened bounds in 02–03 use actual incidences, degree at most thirteen, and private-group compatibility. Summing corrected coverage gives 19A+2f′+8g′+14u ≤ 537 for ambient inner excess A, counts f′ and g′ of inner tens and elevens, and unused capacity u. If A≥28 then f′+2g′≥4, impossible. Hence G[C] has at most 109 edges. The tight exchanges use actual exterior contacts and bareness. The ensuing residual calculations give Δ(Q)≤10, a triangle in every twelve-set, and complementary minimum degree two for a triangle-free eleven-set. The mixed-edge estimates and further coverage bound give 103≤M≤108. The thirteen-position residual at a ten cannot use the earlier order-23 catalogue directly.
3. **13Links–18Exchange.** At a ten all thirteen residual positions fit in the common colouring. Joint checks constrain the comparison graph, ambient contacts and Δ(G). Link completion applies inside Q. The 13Census conclusion that every eleven-set contains a triangle is specific to maximum nine. At nines or eights the full residual may have fourteen or fifteen positions. For a single addition or a pair, preselect the needed candidates by contact and adjacency tests before colouring. For the three additions in 18Exchange without marked singles, take an inclusion-minimal subfamily carrying at least eleven centre occurrences. Each position has one or two labels, so this uses at most eleven positions. Apply the whole three-addition argument to this subfamily in a single colouring. Its hypothesis depends only on that occurrence count and the ambient contacts.
4. **19Five–28Contacts.** The five-set arguments use the safe-set bound on the retained 21 vertices of C and actual contacts. Use the corrected two-use argument of 20Five in place of the historical single-use assertion in 19Five. For simultaneous additions use the corrected 24Coverage test. Its default choices for adjacent marked pairs use ambient nonadjacency before any colour choice. The relevant two-position tests can therefore be made on preselected positions. In 26Relations and 28Contacts use the same preselection for three additions. The conclusions include at least four contacts in C for any safe five in Y, and at least 31 vertices of Y reached from any 21 vertices of C.
5. **29Corners–44ThreeHeavy.** The corner and recolouring filters, rank estimates and remaining profile tests use Q with these constraints. The maximum-nine result of 31Sixteen gives t−h≤8 at a nine, where h is its number of nine neighbours and t its link size in edges. The two surviving maximum-nine populations have (a,b)=(6,18),(4,20). Checkpoints 43No104 and 44ThreeHeavy leave 33 populations counting those two. The new precolouring lemma excludes both. The bound T≥M+1 applies throughout the remaining table, without assuming any extension across Y.

The historical calculations are dependencies. In the continuation snapshot the checksums and the recorded outputs of replayFive23.sh, replay43.sh and replay44.sh were checked separately. The numerical replay here does not require that snapshot.
