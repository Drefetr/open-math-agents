# Order 67 certification checkpoint

This package advances verification of the claimed safe-fourteen result for
67-vertex `K₄`-free graphs with at most thirteen vertices of ambient bare degree
at least six. It is based on research commit
`bd98292575188b4356e04fbd81075f715d67d508`.

The complete bounded theorem remains open in this package. The deliverables are
a separate conditional bounded assembly, a numerical profile coverage theorem,
a graph lemma for the eleven-anchor exceptional pattern, and an independent
computational audit of the small residual enumeration.

## Components

| Component | What it establishes | What remains outside it |
|---|---|---|
| [`Order67BoundedReduction.lean`](../Order67BoundedReduction.lean) | The safe-set and transversal conclusions for at most thirteen highs follow from explicitly supplied bounded case proofs. | The case proofs themselves. There is no hypothesis for fourteen or more highs. |
| [`Order67ElevenAnchorProfiles.lean`](../Order67ElevenAnchorProfiles.lean) | The stated integer constraints at effective sum at most 73 admit only the listed 52 profiles. | Deriving those constraints from an arbitrary eligible graph; the subsequent adjacency exclusions. |
| [`Order67ElevenTerminal.lean`](../Order67ElevenTerminal.lean) | An independent eleven-set with the specified two-anchor support of a disjoint five-set yields a safe fourteen-set. | Showing the replay encodes every graph configuration and reaches that pattern. |
| [`replay/audit_eleven_anchor.py`](replay/audit_eleven_anchor.py) | Reproduces the 52-profile replay and independently checks residual isomorphism coverage against all 33,856 labelled graphs of orders four, five and six. | Formal graph-to-profile, anchor-link and private-group pruning proofs. Its JSON is computational evidence. |
| [`lean/check.py`](lean/check.py) | Builds the selected modules using pinned dependencies and records theorem types and actual axiom dependencies. | Discharging the explicit hypotheses of conditional theorems. |

## Recorded verification

All three new Lean modules compiled under pinned Lean 4.33.1. The final integrated
audit passed for all nine selected declarations: eight use exactly `propext`,
`Classical.choice`, and `Quot.sound`; the profile-length theorem uses no axioms.
No selected declaration depends on `sorryAx` or any additional axiom.

The [recorded evidence](lean/evidence/README.md) includes the
[passing report](lean/evidence/report.json) and
[full theorem types and axiom output](lean/evidence/axiom-audit.log).
The delivered source, runner and pin-file hashes match that report. The final run
reused twelve previously checked objects after checking their source dependency
closure and object hashes, freshly compiled the terminal graph module, and reran
all nine statement/axiom checks.

## Interpretation of the eleven-anchor components

The profile list and its arithmetic premises were independently compared with
the original Python enumerator and a separate histogram enumeration. Both
comparisons produced the same 52 tuples.

The original eleven-anchor replay has one surviving local pattern: effective
sum 73, five residual vertices, private-group histogram `(0,2,0,9)`, and two
full ordinary anchor links. The terminal graph lemma shows that the associated
graph configuration contradicts the absence of a safe fourteen-set. The lemma
does not require the reported residual edge count of five.

## Reproduce the computational audit

From the repository root, use Python 3.11 or newer with assertions enabled:

```sh
python3 -B certification/replay/audit_eleven_anchor.py \
  --source-root . --output-dir /tmp/erdos151-replay
```

The audit checks the pinned Git blob hashes of its eight imported source files
before executing them. It needs no external catalogue, SAT solver or Python
package. Expected results:

- 52 numerical profiles: one at effective sum 71, ten at 72 and forty-one at 73;
- 33,856 labelled graphs enumerated across orders four through six;
- 2,943 admissible labelled graphs in 24 isomorphism classes across the eleven
  order/edge ranges used by the profiles;
- 105 profile/residual-representative visits and one surviving local pattern;
- deliberate missing-representative and duplicate-orbit faults rejected.

See the [replay instructions and evidence](replay/README.md) for the exact
interpretation and remaining soundness obligations.

## Reproduce the Lean checks

On Linux x86-64 with Python, Git, `tar`, `zstd`, network access and sufficient
temporary disk space:

```sh
python3 certification/lean/check.py --bootstrap \
  --work-dir /tmp/erdos151-certification
```

The [Lean instructions](lean/README.md) describe other platforms, reuse of an
existing pinned environment, and individual targets. The runner writes its
report on success and failure. A successful axiom audit accepts only
`propext`, `Classical.choice`, and `Quot.sound`, as applicable. The theorem types
are recorded alongside the axiom lists so that explicit assumptions remain
visible.

## Next proof obligations

The [dependency audit](DEPENDENCIES.md) fixes the bounded target and identifies
the inherited packing, catalogue, locality and case dependencies.

For the eleven-anchor slice, the next bridge is:

> An actual eligible graph with no safe fourteen-set and effective bare sum at
> most 73 gives an encoded configuration accepted by every necessary-condition
> screen in the finite replay.

That bridge must justify the numerical inequalities, sorted anchor-link
representatives, private-neighbour search bounds, and every safe-set pruning
test. It must also connect the sole surviving encoding to the graph premises
of `safe_fourteen_of_eleven_two_full_links`.

A fully Lean-checked effective-sum bound of 74 additionally needs a certified
finite adjacency exclusion result, including the anchor and private-group
enumeration. This could be a direct Lean proof or proof certificates accepted
by a verified checker. The present Python replay and independent residual-orbit
audit do not supply that theorem. Both the graph-to-encoding bridge and the
certified finite exclusion are needed to complete the graph-level result.

Afterward, the broader bounded theorem still needs the inherited cases through
twelve highs and every thirteen-high independence case. The fourteen-high and
fifteen-high investigations are separate from this checkpoint.
