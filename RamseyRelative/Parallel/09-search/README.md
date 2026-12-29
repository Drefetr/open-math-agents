# Exact small-host test for the seven sites

**No separation in the two domains below.** Both give genuine examples with four bipartite outside transversals and **no independent outside transversal in any orientation**. Every allowed edit, including keeping the anchors, works on every such example. This is a finite result. The general one-deletion question is open here.

| Domain | Inputs satisfying both outside conditions | Successful orientation/edit cases | Failed |
|---|---:|---:|---:|
| One extra vertex joining two components, order 63 | 1,114,844 | 107,025,024 | 0 |
| One pair per nonedge per shore, orders 62–116 | 697 | 106,616 | 0 |

Counts are labelled inputs. Each case fixes the sign, shore and exact membership erased, if any. The proofs below cover the families by shared certificates. The unrestricted Boolean solver separately checks six hosts. A **negative control** of order 85 fails all four zero edits and succeeds on 124 of 132 one-contact edits. It fails the required bipartite test on every orientation. An abstract example defeats every edit but cannot be a genuine host.

Base and refreshed tip of `research/ramsey-relative-recurrence` were both
`abf2f98c4966e44b27619648dad3607abbbc4330`. The GitHub comparison was identical, zero files changed. Work is confined to `RamseyRelative/Parallel/09-search/` on `research/rr-09-search`.

## Reproduction and input

Run in this directory with standard-library Python 3.10+ and assertions enabled. [Checks.txt](Checks.txt) is actual output. No solver installation, build or sampled graph is needed.

~~~sh
set -e
out=$(mktemp -d)
(
  for f in local_bound family slots check; do
    echo "python3 -B $f.py"
    python3 -B "$f.py"
  done
) > "$out/checks"
diff -u Checks.txt "$out/checks"

python3 -B -c 'from compact import compact; import json; print(json.dumps(compact(True)))' > "$out/input.json"
python3 -B decide.py "$out/input.json" > "$out/result.json"
python3 -B decide.py "$out/input.json" --verify "$out/result.json"
# verified 104 tests
~~~

The JSON object has integer `n`, `cap`, `root`, a list `terminal` of distinct labels, undirected pairs `edges` on labels 0 through n−1, and triples `sign` giving both endpoints and 0 or 1 for **exactly** the ambient marked edges with both ends terminal. Order of endpoints is immaterial. The bridge input above has all labels terminal. Replace it by any host in that format. Other constructors include `family.base()`, `compact.compact()`, and `slots.build(5, [(0,2),(0,3),(1,3),(1,4),(2,4)])` for the negative cycle control.

[decide.py](decide.py) emits a JSON dictionary keyed by sign/shore/test. Shore 0 contains the smallest link label, with endpoints increasing within each shore. Tests are `ind`, `bip`, `keep`, `x-i` and `z-i`, with i an original exterior label. Each success contains `rows` in site order **x,y,z,u,v,w,t**, or the one or two outside rows. Bit i of each integer mask denotes label i. Each failure contains a `refutation`. Verification reconstructs the entire list of questions and rejects skipped cases.

## Exact decision and proof replay

[host.py](host.py) computes triangles by ambient common neighbours. On each edge its common neighbourhood must be independent, exactly the K₄ test. An edge is bare iff the common neighbourhood is empty. A triangle anywhere can mark a terminal edge, even through a removed vertex. Every terminal triangle must split. We check the one bare and four marked terminal neighbours of the root and the alternating induced link cycle. On each sign we construct the side from the bare edges and that sign alone, then induce its exterior J on the same P of N−6 labels.

The cap check searches the **entire ambient graph** for a set of size C+1 avoiding bare pairs and triangles. Include or exclude a vertex. Inclusion introduces a binary conflict on the other two vertices of each triangle through it. At any node a matching of current conflicts costs at least one omitted label per edge. These are exhaustive branches and a safe upper bound. The cap is an upper bound for general inputs. In the constructed hosts a signed exterior top plus the old root attains it.

Put b=C−1 and m=C−3. Every independent set in a side is ambient-safe, since no bare edge occurs and every terminal triangle has an edge in that side. Adding the root gives α(J) ≤ b. Each original anchor row hits every top, and each shore union hits every near set. Otherwise adjoin the root and the missed anchor or both shore mates safely, as in [Split](../../Alternating/Split.md). The generator checks these facts separately on both signs. It never uses them on edited rows.

The Boolean variable (s,i) means i is in the row at s. The fixed variables specify X and X′ exactly. Binary incompatibilities exclude J-edges within a row and coincident memberships across each of
`xy yz xv zv yt uv vw wt tu`. This is precisely triangle-freeness because both the site graph and J are triangle-free. Overlap elsewhere is allowed.

Enumerate **all 27** independent site sets S, including the empty one. For each independent I in J of size C+1−|S|, require

$$
  \bigvee_{s\in S,\ i\in I} (s,i).
$$

A missed clause gives C+1 independent vertices. Conversely, in any violation take the sites used and trim the exterior part to this size, unless the sites alone already violate the cap. Ranks above |P| or at least C are empty by the checked bound. A rank zero has the single empty trace, making an empty clause. A negative rank would already fail with the sites alone. Here C ≥ 4 and the site rank is four. Only b, b−1 and m can matter. This is the full test even for changed anchors, extending [Seven §1](../../Private/Seven.md). Swapping x and z fixes every other site and every site edge as a set of edges, so covers the other anchor order including the corresponding erasures.

The neighbourhood of a site is independent in a successful graph. Thus |Y|+3 and |V|+4 are at most C, including after edits. The nonedge yv forces Y ∪ V to hit all tops. Its points avoid X ∪ X′ and its size is at most 2m−1. For the separate outside tests use one or two independent rows in the original complement Z, requiring their union to hit the tops. A union of two independent sets induces a bipartite graph even with overlap. Conversely any bipartition gives two such rows.

**Completeness and trust.** The solver eagerly enumerates the ranks, simplifies fixed literals and merges duplicate positive clauses. At each step split a live membership true/false. The true branch removes covered clauses and forbids all binary conflicts. Empty live list permits setting everything else false. An unsatisfied clause with no available variable closes a branch. There is no time cutoff or restricted alphabet.

Replay uses neither the clause list nor the solver's independent-set generator. A node `[site,label,yes,no]` demands both branches on an available membership. A leaf `[S,I]` gives bit masks of independent sets witnessing an overfull set. Replay checks its cardinality and verifies directly that every possible hit is absent and fixed out, excluded earlier, or incompatible with a chosen row entry. Outside leaves instead require a top and the full row index set. A positive replay constructs the actual induced J plus seven sites and checks triangle-freeness and absence of a size C+1 independent set. The result has order N+1. No ambient safety claim is used after rewiring.

[check.py](check.py) compares against literal five-row products on every labelled triangle-free exterior on 0–3 points at C=4 and all ordered independent anchors, even invalid old anchors. There are 71 negative and 206 positive cases, plus 554 outside comparisons. It checks the safe-set generator against all subsets on all 1,024 labelled graphs of order five, exercises an externally marked terminal edge, and rejects corrupted inputs and proofs. The general solver is exponential in the worst case. A resource error gives no verdict.

## A useful sufficient condition

Write the seven rows as

$$
                 X, Y, X', K, V, K, T .
$$

Suppose K,T are disjoint independent rows, K hits every lower trace and T every near set. Suppose Y,V are independent outside the edited anchors, jointly hit every top, and avoid T,K respectively. These rows work for **any** zero or one edit with those properties. Indeed every site set using u or w is paid for at the lowest required rank by K. A remaining set using t has size at most three and is covered by T. The remaining four sites induce a four-cycle. Its only independent pairs are xz and yv. One unchanged anchor still covers xz. Singletons require no new test.

There is a second useful test when D is an old opposite row and meets the two anchors in just one incidence. Erase it and take Y empty, V=T=D, U=W=K. It suffices that K be independent off D and hit every lower trace. Here the triples xzt are covered because any near set newly missing both anchors contains the erased point in D. The pairs vt, xt, zt and yv are covered by D. All other obligations follow as above. This test does not assume independent outside blockage. [family.py](family.py) minimizes α off such a K on the 54-point base exterior for every directed choice. It suffices to try maximal independent sets off D by monotonicity. The pivot recursion branches over the pivot and its nonneighbours in the complement graph, since every maximal clique contains one of these. The minimum residual ranks are 15 and 17 on the two signs. These minima concern this sufficient test on the base alone.

## The bridge search

[compact.py](compact.py) and `family.base()` specify the entire input, including a literal table of cross edges. We compressed the two guarded modules of [Example](../../Bipartite/Example.md) by sharing four centres and grouping guard contacts. Labels 0,1 are the root and bare neighbour, 2,3 and 4,5 the shores. Write B for the old 54 exterior labels 6 through 59. The base has order 60, exact safe cap 22, and 214 safe maxima with 114 different intersections with B. Each signed exterior has rank 21. For each orientation a 21-set lies entirely in its two old rows. Thus this base fails all outside tests.

Add the bare edge 60–61, giving the order-62 control. Now add vertex 62 with neighbourhood consisting of 60 and an arbitrary ambient-independent subset D of B. This is the entire search domain, with the supplied signing unchanged. All added edges are bare. Cap 23 holds **iff** D hits every old safe 22-set. If it misses one, add 61 and 62 to that set. Conversely a violation needs two of the three new vertices, necessarily 61 and 62, and hence an old safe maximum avoiding D. Every accepted D is nonempty, and the two old exteriors are connected. The program counts candidates by deletion and inclusion with a mask of unmet sets, and independently traverses all ambient-independent choices. It obtains 4,249,546 candidates, 1,114,844 accepted and 3,134,702 rejected.

For either sign every top meets the edge 60–61. Otherwise it needs 62 and 21 old exterior points, and could gain 61. Each endpoint by itself occurs as the **entire outside projection** of a top by appending it to the old 21-set inside the anchors. Thus both endpoints are forced. This proves all four bipartite tests and excludes all four independent tests. With Y={60}, V={61}, use K,T from `PROTECT` in family.py. Off K and T the old signed ranks are 16 and 17. The three new labels contribute at most two, enough for the sufficient condition.

In fact the repair persists for **any good signing with the required link** on each accepted bridge. The two disjoint ambient-independent rows R,S in `fan_search` each hit every ambient-safe 19-set inside B. Use Y={61}, V={60}, K=R ∪ {61}, T=S. Off K the new labels contribute at most one since 60 sees 62. Off T they contribute at most two. The old portions are safe in the original host. The respective totals are at most 19 and 20, so the lower and near tests hold. This stronger repair claim needs no assumption that independent blockage persists on changing signings.

## Pairs indexed by nonedges

**Classification.** In [slots.py](slots.py) choose a labelled triangle-free graph Q on 2 through 8 targets with complement degree at most three. These orders cover all possibilities from order two up, since adjacent vertices have disjoint neighbourhoods and minimum degree is at least |Q|−4. Write t for the number of nonedges here, distinct from the site named t. The resulting host has

$$
                  N=60+|Q|+4t,\qquad C=23+t .
$$

In every orientation the original outside tests reduce to Q being edgeless for independence, or bipartite for two rows. For each edit the **full direct test is equivalent to existence of a bipartite transversal outside the edited anchors** in this family. More explicitly,

| Target graph | Edit | Direct test |
|---|---|---|
| Bipartite | Any allowed edit | Yes |
| Nonbipartite | No edit | No |
| Nonbipartite | Erase a base contact | Yes exactly for the 21 contacts of the shore's contained top in B |
| Nonbipartite | Erase the endpoint of a pair adjacent to a, whose mate is adjacent to b | Yes exactly when Q minus b is bipartite |

**Construction.** Add Q to the base. For each shore d put one bare adjacent pair, called a slot, at each nonedge of Q. Index its two endpoints by bits 0,1 in increasing target order. Join each endpoint to its target and to the corresponding row `ROWS[2*d+bit]` on the base. Each of the four rows contains just the corresponding anchor on the boundary. Between any slot of shore 0 and any slot of shore 1 insert a perfect matching.

* At intersecting nonedges match so endpoints seeing a common target never meet. In particular, equal indices match opposite bits.
* At disjoint nonedges match equal bits if the first index is lexicographically earlier, and opposite bits otherwise.

The four rows are pairwise disjoint and ambient-independent. Slot mates have disjoint neighbours outside the pair. The matching rule prevents triangles at targets, and the targets seen by any slot endpoint form a singleton. The program checks all new edges for empty common neighbourhood in every input. Hence the original K₄ check, markings and signing stand unchanged.

**Counting lemma.** In a safe selection let k be the number of chosen targets. They are independent in Q. At least $\binom{k}{2}$ slot indices are unavailable on **both** shores. At an index occupied on both shores the selected bits must coincide. Two such doubled indices cannot be disjoint as target pairs, because the two cross matchings then have opposite parity. A pairwise intersecting family of two-element sets is contained in a star or a triangle. At most three indices can therefore be doubled. The contribution of targets and slots is bounded by

$$
         t+k-\binom{k}{2} + \#\{\text{doubled indices}\}.
$$

This is at most t+1 on a single shore and t+4 when both shores supply endpoints. The same bounds hold for either signed independent-set calculation.

**Cap and rank checks.** Using both shores suppresses a whole attachment row of each shore from the base selection. For the four possible pairs of rows, `check_core` verifies the following upper bounds by exhaustive rank tests on the base. The first numerical column also applies with no slots selected.

| Quantity on the remaining base labels | No loss assumed | One row of each shore excluded |
|---|---:|---:|
| Ambient safe size, including boundary | 22 | 19 |
| Signed rank on B | 21 | 17 |
| Signed rank on B off K | 16 | 15 |
| Signed rank on B off T | 17 | 16 |

Adding the preceding contributions proves the ambient cap 23+t. A signed top of size 22+t must use one or two targets, a 21-set in B and slots on at most one shore. For each shore take its 21-set contained in the anchors, any single target and one available endpoint of each slot of that shore. The checked 21-set misses both attachment rows of that shore. This constructs a top whose entire outside projection is just the specified target. Adding the old root gives exact safe cap. These tops force all targets, and every top meets the targets. This proves both original outside tests.

The two bottom lines bound the full signed ranks off K and T by 19+t and 20+t respectively. They certify the sufficient condition for **every** edit once Y,V have been found. In particular any bipartite Q provides Y,V directly as its two colour classes.

**Nonbipartite cases.** For unchanged anchors or a deleted base contact outside the contained 21-set, all the singleton forces persist. Deleting a contact j of that set frees j. The base check supplies a second point outside the old anchors hitting every base top missing j. Put the two points in separate rows Y,V, choosing the order avoiding T,K respectively. This hits every enlarged top.

Now release a slot endpoint touching target a with mate touching b. For every target except b one can choose the mate in the singleton construction. Hence all targets other than b are forced. If Q minus b is bipartite, colour it together with the released endpoint, a leaf at a, putting that endpoint in V. Put also in Y the exterior base point q printed by `check_core`. It is outside the original anchors and T, and has no target neighbours. Every top still missed by the selected targets uses b alone, and so occupies all t slots of a single shore. On the anchor shore this forces the released endpoint. On the opposite shore its base part misses at least one of that shore's attachment rows, since a slot endpoint is present. The intersection defining q hits all such base tops. This gives the remaining positive rows. Here t is positive since this case has nonbipartite triangle-free Q.

**Enumeration.** The recursion branches on every unordered pair, dropping only edges that close a triangle and nonedges taking a complement degree past three. It counts 892 labelled graphs. Of these 3 are edgeless, 697 are bipartite with an edge, and 192 are nonbipartite. The last group has 23,808 successes and 6,624 failures including unchanged anchors. Each host has 96+8t orientation/edit cases. The code constructs successful rows and checks conflicts for each, with exhaustion for negative cases supplied by the forcing argument. `classify(n, nonedges, check_core())` reconstructs every answer, using sorted zero-based target pairs. The general solver independently agrees on all 112 and 136 cases of the four-cycle and five-cycle respectively.

## A necessary local restriction for any search

Here assume **no independent outside transversal in any orientation**. Each link vertex w has at least four ambient marked neighbours in P. Adjacent link vertices cannot both attain four. Consequently the sum of the four marked exterior incidence counts is at least 18. Equality forces counts 4,4 opposite 5,5.

To prove this, let E be w's bare exterior contacts and X its marked ones. Index the opposite vertices $c_i$ so $wc_i$ has sign $1-i$. On sign s a top avoiding E must contain an edge of sign $1-s$ inside X. Otherwise adding the root and w is safe, exceeding the cap. Any sign-s independent subset of X outside both opposite rows covering all such edges would therefore give an independent outside transversal together with E. No point of E sees X, by bareness. Also there must be a centre with both spokes to w and $c_s$ of sign s, since otherwise w's whole row is outside the opposite anchors.

[local_bound.py](local_bound.py) enumerates necessary local patterns by sorted triples of signs to $w,c_0,c_1$, with −1 for absence. The latter two contacts, if present, are marked through w. It enforces split triangles, forbids edges between common neighbours of w and a single $c_i$, checks triangle-freeness inside X, and tests all independent covers just described. It allows markings witnessed outside the terminal set. Below four there are no survivors. At four the only possible profile is

~~~text
(0,0,-1)  (0,1,-1)  (1,-1,0)  (1,-1,1)
~~~

On each incident link edge the two common contacts have constant colour at w and different colours at the other end. This contradicts the same profile at that end. The script also gives the conditional five-contact patterns and an equality model for these local conditions only. That model supplies neither the cap nor the required tops.

## Controls, limitations and remaining question

* [Blockage/search.py](../../Blockage/search.py) checks a genuine safe cap and a different extension problem on the old sides. [Its certificate](../../Blockage/certificate.py) cross-checks the masks and the selected deck in a Lean draft. Running our decision test on its alternating signing finds independent outside transversals and success on all 32 direct cases.
* [Bipartite/example_host.py](../../Bipartite/example_host.py) checks local losses, signed structure, particular witnesses and row conflicts. Its full cap argument is in the accompanying mathematics. [Components/forcing.py](../../Components/forcing.py) checks prescribed projections and flips. [plant.py](../../Components/plant.py) checks planted skeletons without the separation step or a global cap. [flips.py](../../Components/flips.py) checks component systems and restricted attachments. No such partial check substitutes for the cap and full row search here.
* The [abstract selector](../../Bipartite/Selector.md) actually resists **every one-contact deletion** in its displayed anchors. In its path of bags L,S,H,R of sizes 2,m,m,2, assume by symmetry any deletion is in L. Both R points remain anchored. To hit the top S ∪ R one of Y,V must use S. That row misses the entire top L ∪ H, since S is complete to it. If it is Y then U and W must each hit L ∪ H and hence miss S. The lower trace S defeats xzuw. If it is V, then Y must meet L ∪ H and so misses S ∪ R. Now U and W must each meet S ∪ R and hence miss H, another lower trace. The same reasoning covers no edit. The checker replays complete refutations for m=3,4,5. The degree obstruction in Selector §4 precludes this exterior in the genuine setting.

**Residual gap.** The paired construction forces target points, but the rest of the exterior always leaves two disjoint rows K,T with enough rank loss to handle every lower and near test. The bridge family even has signing-independent rows. A counterexample with four bipartite transversals has to defeat this simultaneous choice for every viable colouring on all orientations. Neither the 60-vertex base nor the odd-cycle control meets those transversal hypotheses. These searches do not prove that one deletion always suffices, or rule out a compact witness in a different family. No extremality, noncolourability, or Ramsey numerical comparison is assumed.
