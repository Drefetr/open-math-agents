# Reproducible order-67 incidence certificates

`Order67CertificateManifest.py` packages the 778 formulas for ten through
fourteen vertices of type `(9,7)` from research commit
`e571622c506979b9f7a4736a5a1ded5c94a5e06a`. It preserves the existing generators;
their exact SHA-256 hashes are checked before generation and replay.

## What this checks

The mathematical scope is order 67, exactly fourteen high vertices, ordinary
independence twelve, maximum bare degree nine, and no eight-spoke high. A high
has at least six bare neighbors; a bare edge lies in no ambient triangle.

| `(9,7)` count | Marked geometries | All-eleven formulas | Mixed formulas | Total |
| ---: | ---: | ---: | ---: | ---: |
| 10 | 77 | 77 | 77 | 154 |
| 11 | 110 | 110 | 110 | 220 |
| 12 | 162 | 162 | 162 | 324 |
| 13 | 33 | 33 | 33 | 66 |
| 14 | 7 | 7 | 7 | 14 |
| Total | 389 | 389 | 389 | 778 |

Each entry records the marked edges, path/cycle components, terminal profile,
exclusive-low reserve, physical-low bound, and whether the exported formula
contains only high constraints or the full low-incidence constraints. At counts
twelve through fourteen the original generator may certify a weaker high-only
formula. That choice is explicit; it is not inferred from a filename.

The manifest records exact compressed and uncompressed CNF/LRAT hashes and
sizes; the generator and transitive local source hashes; the source commit;
Python, PySAT and solver provenance; solver commands, exit codes and logs; and
Lean checker build/replay commands, binary hashes, logs and results. Original
source files and checker build evidence are included in the package.

`verify` regenerates each CNF from the pinned source and recorded semantic
profile, compares its exact bytes, then executes the compiled Lean LRAT checker
on the matching formula/proof pair. It rejects missing and duplicate profiles,
changed geometry, altered sources or artifacts, unexpected extra formulas,
failed solver/replay exits, and incomplete build/check evidence. It does not
accept a solver status or a self-reported manifest status as a substitute for
replaying a proof.

Replay freshly rebuilds the checker from the trusted runner checkout using the
explicitly supplied Lean toolchain. It rejects a substituted packaged checker
source and requires Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` as
well as version 4.33.1. A pre-existing `build.json` or executable is not accepted
as proof of what was compiled. The supplied Lean/`leanc` installation remains
an explicit trusted input; use the official verified toolchain release.
Pinned Python generator source is compiled directly from its checked bytes;
the loader never executes a package-provided bytecode cache.

This is **formula certification, not an end-to-end Lean graph theorem**. The
following obligations remain visible in every manifest:

- The predecessor packing, Ramsey and terminal-catalogue inputs.
- The written map from an actual graph to every encoded constraint and the
  coverage of the normalized cases.
- The exclusive-low reservation argument and its witness preservation.
- The analytic exclusion of four outside seven-spoke highs in the mixed
  ten-mark branch.
- The analytic reasons for omitting isolated marks and two-vertex paths at
  thirteen marks, and all paths at fourteen marks.
- Counts one through nine, and the separate eight-spoke exclusions, which are
  outside this package's scope.

The graph reductions are in the manuscript sections beginning “Ranks with a
seven-spoke degree-nine high and no eight-spoke highs” and ending “Twelve through
fourteen seven-spoke degree-nine highs.” Supporting Lean lemmas do not erase
the remaining written-to-formal obligations. The checker is an executable use
of Lean's verified LRAT implementation; this command does not construct a
standalone kernel theorem about the original graph.

## Environment

Use Lean 4.33.1, Python 3.12, `python-sat==1.9.dev25` and `six==1.17.0`.
Generation uses CaDiCaL 3.1.0 with LRAT output. The reviewed solver source tag
resolves to `6b3d70b9ce00ecbce3f829bab76d185f0e92618c`. All executable hashes and
actual versions are recorded, so an installed command with the same name is
not silently treated as the same solver.

Install the Python dependencies in an isolated environment:

```sh
python -m venv .venv-certificates
.venv-certificates/bin/python -m pip install python-sat==1.9.dev25 six==1.17.0
```

On Windows the environment interpreter is
`.venv-certificates/Scripts/python.exe`. Supply explicit paths to the installed
CaDiCaL, Lean and `leanc` executables as needed.

## Generate, replay, inspect and archive

Run the following from this repository. Output paths may be outside the
checkout; the package contains copies of every local source dependency.

```sh
python Order67CertificateManifest.py build-checker \
  --lean /path/to/lean-4.33.1/bin/lean \
  --output /path/to/checker-build

python Order67CertificateManifest.py generate \
  --cadical /path/to/cadical \
  --output /path/to/seven-spoke-certificates --jobs 2

python Order67CertificateManifest.py verify \
  --output /path/to/seven-spoke-certificates \
  --checker-build /path/to/checker-build \
  --lean /path/to/lean-4.33.1/bin/lean --jobs 2

python Order67CertificateManifest.py inspect \
  --output /path/to/seven-spoke-certificates

python Order67CertificateManifest.py archive \
  --output /path/to/seven-spoke-certificates \
  --archive /path/to/seven-spoke-certificates.tar.gz
```

Use the same virtual-environment interpreter for every Python command. Replay
requires the recorded Python and package versions; their paths and platform
build hashes are provenance, while exact regenerated CNF hashes determine
whether another installation reproduces the formulas.

Generation records a per-profile receipt and updates `manifest.json`
incrementally. Repeating the same generation command resumes completed,
hash-verified entries and recovers receipts written just before an interruption.
The original solver binary must be unchanged when resuming. Partial output is
labelled incomplete and cannot pass full coverage verification. A run limited
with `--marks 14` is explicitly a fourteen-mark package; it cannot be mistaken
for the complete 778-profile family.

CNF/LRAT pairs are individually gzip-compressed after the solver exits. Replay
expands one pair into a temporary directory and validates its uncompressed
hashes before checking it. This bounds disk use without losing the exact
solver-input/proof bytes. `archive` accepts only a fully replayed package and
writes a deterministic tar/gzip container plus a SHA-256 sidecar.

`inspect` checks hashes and complete profile coverage; it **does not replay
proofs**. Use `verify` after receiving an archive from another machine.

The existing `Order67FourSevenSpokeLRAT.lean` directory modes are preserved.
The new `--pair FORMULA.cnf PROOF.lrat` mode checks one exact pair and fails on a
parser error or rejected derivation. It is the entry point used by the manifest
runner.

## Negative verification tests

```sh
python -m unittest -v test_order67_certificate_manifest
```

To include the real solver/checker mutation tests, set
`ERDOS151_TEST_CADICAL` to CaDiCaL and `ERDOS151_TEST_CHECKER` to the compiled
checker before running the tests. These check a valid UNSAT pair, rejection
when its formula is changed to a satisfiable one, and rejection of a broken
derivation on a nontrivial UNSAT input. The package tests deliberately mutate
coverage, hashes, source provenance, metadata, proof presence and paths.
They also reject a substituted checker source and a matching Lean version
with the wrong source commit, and ignore a forged timestamp-valid Python cache.

The tiny test fixtures validate failure behavior; they are not incidence
certificates and are never included in a research certificate package.
