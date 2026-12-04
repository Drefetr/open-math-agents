# Stopped unrestricted-certificate attempts and small controls

`attempts.json` is the scope and status summary. All three listed proof searches
have stopped without a complete refutation. Each has `proof_checked: false`
and `certificate_checked: false`. No complete checked certificate for the
unrestricted fourteen-eight-spoke formula is contained in this directory.

The original native GlueCard4 formula separately returned UNSAT. Its captured
terminal output and fixed native-formula fingerprint are recorded in
`native-gluecard4-result.json`; that run did not generate a proof certificate.

The `binary`, `guided`, and `sparse` files preserve exported-instance metadata,
run commands, logs, return codes, and elapsed times. `attempts.json` includes
the exact size and SHA256 of each CNF and partial LRAT trace. The large formulas
and partial traces are not committed. A partial LRAT trace does not certify
UNSAT, regardless of its size.

`native-proof-controls/` contains only small synthetic controls for the
alternative native-DRUP-to-LRAT route. Three control refutations were checked
by DRAT-trim in RUP-only mode, by LRAT-trim, and by Lean. The inactive-guard
control was satisfiable. The same native traces failed RUP checking against
the compact binary-counter control encodings. These controls establish an
interface and verification behavior; they do not certify the unrestricted
formula or establish full-size resource feasibility.

Reproduce the small controls with `Order67AllLeafNativeProofCheck.py` and the
commands recorded in `native-proof-controls/controls.json`. The main workflow,
tool pins, encoder identities, and mathematical scope are documented in
`ORDER67_ALL_LEAF_CERTIFICATION.md` at the repository root.
