# Eleven-anchor replay audit

This is a computational audit of the eleven-anchor local-adjacency replay at
`Drefetr/open-math-agents` commit
`bd98292575188b4356e04fbd81075f715d67d508`. It leaves the upstream algorithms and
source files unchanged. It does not prove the at-most-thirteen-high theorem and
its JSON output is not a Lean proof certificate.

## Reproduce

Use Python 3.11 or later, with its standard library and assertions enabled. No
external Ramsey catalogues, SAT solvers, or Python packages are required.

```sh
python -B audit_eleven_anchor.py --source-root /path/to/pinned/open-math-agents --output-dir evidence
```

The script verifies the Git blob hashes of the eight-file Python import closure
before importing it. The source checkout may contain additional files; only the
listed unchanged sources are used. Do not pass `-O`, which disables assertions in
the upstream checker. For integration into the main repository, retain the audit
script, this README, and the evidence files; the staging `upstream/` copies are
unnecessary once `--source-root` points to the pinned checkout.

## Completed checks

1. **Original replay:** the original public `main()` passes its own assertions:
   52 numerical profiles and one distinct surviving local pattern.
2. **Independent numerical enumeration:** a histogram implementation, with four
   private-group counts summing to eleven, reproduces exactly the same 52
   profiles. It independently implements the numerical formulas, but assumes
   their mathematical necessity. Effective-sum counts are 1 at 71, 10 at 72,
   and 41 at 73.
3. **Independent residual coverage:** the audit constructs every labelled graph
   of orders 4, 5, and 6 as an adjacency matrix: 33,856 graphs in total. It tests
   K4-freeness and the absence of an independent triple directly. For all eleven
   order/edge ranges present in the profiles, the accepted edge masks are exactly
   the union of all relabelling orbits of the upstream representatives. Distinct
   representatives have disjoint orbits.
4. **Meaningful failure checks:** deliberately removing a residual representative
   and deliberately duplicating an isomorphism class are both rejected. This
   tests the coverage comparison, not just successful output matching.
5. **Local adjacency replay:** every profile and its residual representatives
   undergo the unchanged upstream `scan`. The audit records representative visits
   and survivor occurrences per profile as structured evidence.

The surviving pattern is

```text
effective sum = 73
residual vertices = 5
residual edges = 5
private-group histogram (c0,c1,c2,c3) = (0,2,0,9)
two unsaturated-anchor link masks = (31,31)
minimum cross cost = cross budget = 45
```

In this encoding, both unsaturated anchors meet every residual vertex. The nine
saturated anchors have no residual contacts. The residual is triangle-free. The
graph-level conclusion therefore uses the erase-two/add-five construction; the
existing `Order67PrivateGroups.safe_fourteen_of_erase_two_and_link` lemma supplies
its general safe-set step. A separate terminal wrapper connects the explicit
two-full-link configuration to that lemma. This audit does not establish that
every actual graph gives a surviving encoded configuration.

## Outputs

- `evidence/eleven_anchor_evidence.json`: deterministic inputs, complete profile
  records, per-range labelled graph and orbit counts, fault-detection outcomes,
  and the final local pattern.
- `evidence/upstream_replay.log`: exact stdout from the original entry point.
- `evidence/manifest.json`: input blob hashes, SHA-256 hashes, expected totals,
  output hashes, and unproved bridges.
- `evidence/run_metadata.json`: Python version and exact local replay command.
- `evidence/numerical_profiles.json`: convenient export of the 52 normalized numerical
  tuples for separate formalization; the same data is represented in the main
  evidence file.

## Soundness obligations still outstanding

The critical direction is **actual bad graph implies an admissible encoded
candidate**. Equality of program outputs does not supply that implication.

The numerical encoding needs graph proofs for the residual size bound, all
private-group size bounds, the effective-sum identity, elementary edge floors,
cross-edge cost bounds, uniqueness credits, and the special six-vertex/six-edge
matching adjustment. A Lean enumeration theorem on these numerical assumptions
is useful separately from proving that every graph satisfies those assumptions.

The ordinary-link screen needs proofs for its link-size and uniqueness caps,
clique restrictions, saturation contacts, degree capacity, and its sorted
same-size-anchor representatives. The small residual graph representative
coverage is exhaustively cross-checked here, but the anchor and private-neighbor
canonicalizations have not received an independent coverage audit here.

The private-group screen needs proofs that every safe-set rejection corresponds
to an actual safe fourteen-set and that every real arrangement within the
degree budget is admitted before such rejection. In particular, omitted unknown
contacts must be handled conservatively. Minimizing groups separately is a lower
bound on joint cost; it is valid only after the per-group feasibility and cost
conditions have been established. The numerical headroom used to cap each
group's search must cover every arrangement within the total budget.

Finally, the remaining encoded pattern must be mapped back to the exact graph
premises of the terminal safe-set lemma. This last bridge is distinct from the
safe-set lemma itself. No external catalogue completeness claim is discharged
or needed by the particular finite local replay audited here.
