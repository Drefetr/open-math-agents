# Clean graph-bridge and residual-lemma replay

`report.json` records a successful clean rebuild of eight local Lean modules
and independent axiom audits of nine declarations. The graph proof is the
conditional one-profile theorem described in
`../../ORDER67_EIGHT_MARK_BRIDGE_SCOPE.md`; the residual lemmas justify the
arithmetic consequences used in the separate all-leaf encoding.

Lean was the official 4.33.1 release at full commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Mathlib and all eight dependency
revisions were checked, as was tracked-source cleanliness. Every local module
was rebuilt into a fresh directory before `Audit.lean` was compiled. The
allowed axioms were only `propext`, `Classical.choice` and `Quot.sound`.

The report's repository head is the commit whose sources were compiled;
later commits may record these receipts and documentation. Every source and
log has its own SHA-256. `axioms.log` includes the actual printed theorem
types. Empty module logs mean compilation produced no diagnostics.

`scope-audit.json` is the separate reproducible Python check of the profile
witness and nonempty terminal-support family. It is not Lean verification
and makes no assertion that all exclusion-theorem premises hold together.

Use `tools/replay_order67_formal.py` from the contribution checkout to repeat
the rebuild and axiom audit; see `../../ORDER67_CERTIFICATION_HANDOFF.md`.
