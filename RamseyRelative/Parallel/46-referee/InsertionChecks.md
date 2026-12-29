# Replaying the insertion separation

The follow-up continues [cbda63ad550f1bf2c650203a852daaafc17bab23](https://github.com/Drefetr/open-math-agents/commit/cbda63ad550f1bf2c650203a852daaafc17bab23) on research/rr-46-referee. At refresh the source research/rr-36-synthesis still matched the reference `382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b`. [Replay](Replay.md) records the isolated checkout, exact inputs and original controls. Those controls are unchanged.

[Insertions](Insertions.md) is a mathematical proof of the live theorem. Its imports from the previous report are the sender argument, the single-copy selector with simple switches, and the interpretation of the adaptive trials. The proof requires no independence-number oracle, numerical endpoint or 13-vertex switch lemma. No new Lean verification is claimed.

## A small control with exact edit costs

This graph tests the outer obstruction independently of the large inner construction. It has **no live roots or senders**. The numbers below specify a fixed exhaustive certificate family, checked directly from the adjacency graph in [insertion_checks.py](insertion_checks.py). No search transcript is trusted.

* Take two classes 0–33 and 34–67 with the unequal-label cross edges. Each private layer is a complete bipartite graph with two shores of size three. Its six labels start at 68 or 74. The first three are shore 0. The targets 80–111 form the matching of consecutive pairs starting at 80. Each sees both class points of its own label (subtract 80). Labels 32 and 33 are free.
* Use shore 1 as the default prescription. Labels 0–7 prescribe shore 0 in layer 0. Labels 16–23 prescribe shore 0 in layer 1. A prescription in layer $i$ is seen by the opposite class. All other prescriptions are default. Each block of eight labels covers four matching edges, enough to charge three selected private points and leave a spare edge. This compresses the allocation of §2 for this test.
* The independent pair uses rows $\{32,66\},\{33,67\}$. For two erasures remove $68$–$71$ and $74$–$77$ and take the four endpoints. For one erasure remove $0$–$50$, insert $80$–$71$ and $96$–$77$, and take $0,50$ and both 0-shores. Keep the pair and use no new internal edges. The checker tests triangle-freeness and computes the exact rank on all four graphs by component splitting and include/exclude recursion.

**Exhaustive obstruction certificate.** For the unchanged graph and every single old erasure the checker marks a pair vulnerable exactly if it is a nonedge with no retained common neighbour. Any legal insertion must have this property. This is an overestimate for multiple insertions, so an independent set with no vulnerable pair is safe from every such change.

1. The four sets made from a whole class and either corresponding shore are immutable tops. In an intact private block any independent row misses a whole shore and therefore must hit that class. If one block loses an edge, the other class is still compulsory, and every contact there excludes a whole shore of the damaged block. This forces both classes in all cases.
2. Exhaust the nonempty class projections allowed after the erasure, or before any edit. Each opposite contact permits at most two class points. For a fixed projection, every other class point and every neighbour of the projection is forbidden to the row. Use **all** sets made from one class minus one point, either corresponding shore, and the target of the missing label if present. Without the target these are immutable nears. With a target they are tops before insertion.
3. When a candidate top lies wholly in the forbidden set, the new row must destroy it by an insertion. With unlimited additions and no erasure, one immutable such top excludes the projection. With a single erasure, the intersection of the vulnerable-pair lists of **all** such tops must be nonempty for one insertion to suffice. When there are no missed tops in this family the checker retains the projection.
4. For every remaining multiset of three projections, even allowing different hypothetical insertions when filtering the three projections, two share a class point and miss a common immutable near. They cannot be joined and that near with them violates the cap. This excludes every internal graph and every enlargement of the rows. It uses only necessary conditions, so it cannot discard an actual triple.

## Reproduction

From the checkout root, on Linux with standard-library Python 3.12.16 and assertions enabled, run

```bash
set -euo pipefail
unset PYTHONOPTIMIZE
d=RamseyRelative/Parallel/46-referee
tmp=$(mktemp -d)
(ulimit -v 1048576; ulimit -t 120; timeout 180s python3 -B "$d/insertion_checks.py") > "$tmp/insert"
diff -u "$d/InsertionChecks.txt" "$tmp/insert"
```

Limits are 1 GiB of address space, 120 CPU seconds and 180 wall seconds. A local replay took about ten seconds. [InsertionChecks.txt](InsertionChecks.txt) gives the output. All 1,424 choices of the erased edge were checked, with 51,782 initial projections and 6,846 surviving projection triples tested for an unavoidable conflict. With no erasure the two remaining projections give four triples with repetition. A timeout or failure to reproduce the output is inconclusive.
