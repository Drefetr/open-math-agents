# Unrestricted fourteen-eight-spoke certificate

The target is the unrestricted incidence formula in
`Order67FourteenHighTwelveAllLeafExact.py` at research revision
`e571622c506979b9f7a4736a5a1ded5c94a5e06a`. It fixes one witnessed terminal by
matching symmetry and imposes **no bound on the number of terminal supports**.
It retains all terminal flags, nonmate coverage, private-pair conditions,
directed overlap, residual bounds, and six distinct eligible deficient lows.

The original formula contains 61,630 variables, 450,376 ordinary clauses, and
15,686 native cardinality constraints. `Order67AllLeafCNF.py` now exports all of
these constraints to ordinary DIMACS CNF. `Order67AllLeafCertificate.py` runs
CaDiCaL with LRAT output and checks the resulting pair with both Lean's LRAT
checker and the separate C program `lrat-trim`.

## Current certification status

The ordinary-CNF export is complete and pinned below. Certificate generation
and checking are separate stages: an exported formula or a partial LRAT file
does not establish UNSAT. Read the resulting `certificate.json`; only
`"status": "checked"` together with `"certificate_checked": true` records
successful complete checks by both checkers. Time-limited or failed attempts
retain their logs and remain explicitly incomplete.

A fresh replay of the original native GlueCard4 formula returned UNSAT. The
first ordinary-CNF proof attempt reached its 1,200-second limit without an
UNSAT result, the 600-second assumption-guided attempt remained incomplete,
and the sparse residual augmentation also reached its 1,200-second limit
without an UNSAT result. These outcomes reproduce the native solver result but
do not yet provide a checked certificate for the unrestricted formula.

A certificate accepted by both checkers establishes unsatisfiability of the
unrestricted exported formula. The graph-to-incidence reduction remains the written argument in
the manuscript, together with the existing Lean lemmas on matching
normalization, terminal flags, and discarded-low witnesses.

## What the exporter verifies

The exporter builds the original native formula with a recorder in place of
the solver. A subclass separately records each inequality before the native
implementation expands its guard into repeated literals. The exporter checks
equality of both complete ordered clause streams and both complete ordered
native-cardinality streams. It also checks the expected sizes and SHA256
fingerprints of the original streams.

Repeated signed literals are counted with their full integer multiplicities.
Identical signed-literal multisets share binary sum circuits. Every AND, XOR,
and majority gate is encoded in both directions. Bounds are ordinary binary
comparisons, with a negated guard prefixed to their clauses. Thus the auxiliary
variables extend exactly those original assignments satisfying the recorded
constraints. In particular, a false guard leaves the associated inequality
inactive; its fully defined sum circuit has an extension for every assignment.

The arithmetic self-test checks the emitted clauses using an independent SAT
solver under every original-variable assignment in the small cases. It covers
20,690 assignments, including repeated literals, negative and complementary
literals, both signs of a guard, empty inputs, impossible and vacuous bounds,
and shared counters with different bounds and guards.

## Pinned instance

| Item | Value |
| --- | --- |
| Original ordinary-clause stream SHA256 | `8df4acc3ae40bffb14287f96d666b4221a11f2619611c62af70b30a0ef693df1` |
| Original native-cardinality stream SHA256 | `4776bbe018a954bc088523d72abb3bfa653817b94c8023b5117904236c94a5d8` |
| Guarded-cardinality stream SHA256 | `d6139774888424d0d604dfcb5fbfb14f0cdd029f65b69b5b4d4fb548f34588b4` |
| Ordinary-CNF variables | 2,159,762 |
| Ordinary-CNF clauses | 10,276,667 |
| Ordinary-CNF bytes | 248,450,197 |
| Ordinary-CNF SHA256 | `60853064b74c669967ced832298328d1d8fd545593bcc91705afa67eed38273f` |
| Shared sums | 6,532 |
| Shared gates | 2,098,132 |
| Encoding | `shared-equivalent-binary-adder-v1` |

Stream hashes use compact JSON with separators `(',', ':')`. The CNF hash is
over the literal ASCII bytes of the exported file, including its padded
80-byte DIMACS header. The exporter rejects a changed instance, and the
checking driver requires the pinned CNF hash when reusing an export.

## Reproduction

The recorded run uses Python 3.12, `python-sat==1.9.dev25`, CaDiCaL 3.1.0 at
commit `6b3d70b9ce00ecbce3f829bab76d185f0e92618c`, and `lrat-trim` at commit
`423194927df747528d5b7364806b5b77b2660c12`. The encoding does not require a
pseudo-Boolean encoding package beyond PySAT. The Lean checker is the compiled
`Order67FourSevenSpokeLRAT.lean` executable with `--pair CNF LRAT` support,
using Lean 4.33.1. The driver records actual executable hashes and versions.

Install the Python dependency in an isolated environment:

```text
python -m pip install python-sat==1.9.dev25
```

Check the encoder and export without solving:

```text
python Order67AllLeafCNF.py --self-test
python Order67AllLeafCertificate.py all-leaf-certificate --export-only
```

Build CaDiCaL and `lrat-trim` from the commits above, and put their executables
and the compiled Lean checker on `PATH` or pass their full paths. Generate a
proof and run both checkers:

```text
python Order67AllLeafCertificate.py all-leaf-certificate --reuse-cnf --cadical cadical --lrat-checker lrat-trim --lean-checker seven-spoke-checker
```

An optional `--time-limit SECONDS` limits CaDiCaL wall time. Its default is zero,
meaning no solver time limit. A non-UNSAT exit cannot be recorded as a checked
certificate. Existing proof files are not overwritten; use another output
directory for a fresh attempt or retain and rename the prior attempt first.

Check an existing completed proof against the pinned CNF:

```text
python Order67AllLeafCertificate.py all-leaf-certificate --check-only --lrat-checker lrat-trim --lean-checker seven-spoke-checker
```

`lrat-trim` must return **20** and print `s VERIFIED`; its return code zero does
not certify a refutation. It checks the original proof and writes a trimmed
proof with normalized identifiers to `unrestricted.trimmed.lrat`. The Lean
checker must return zero and report that it accepted this proof against the
same pinned CNF. `certificate.json` records both outcomes, both proof hashes,
the formula hash, source-closure hashes, commands, logs, runtimes, and executable
identities. Normalizing identifiers is useful for incremental CaDiCaL traces;
it does not alter the target formula.

## Optional assumption-guided search

`Order67AllLeafGuided.cpp` is an alternative search driver using CaDiCaL's
public API. It asks bounded queries under individual temporary assumptions,
keeps learned clauses, then calls `solve` on the original formula **with no
assumptions**. Only this final unconditional solve can return the code 20 used
for a complete result. A small satisfiable control whose chosen assumption
fails confirms that failed assumptions alone are not reported as a refutation.
Its small pigeonhole refutation was independently accepted by `lrat-trim` and
Lean after proof normalization.

One useful input list is the existing support-choice clause for mark one:
variables 59 through 100. These are all 42 options in that existing clause, not
a restriction on the number of terminal supports. The list guides search;
the final ordinary LRAT certificate must still refute the same pinned CNF.

Compile against the pinned CaDiCaL checkout:

```text
g++ -O3 -std=c++11 -I cadical/src Order67AllLeafGuided.cpp cadical/build/libcadical.a -o all-leaf-guided
```

Its arguments are `CNF LRAT ASSUMPTIONS SECONDS CONFLICTS_PER_ASSUMPTION`;
`ASSUMPTIONS` is a text file containing whitespace-separated nonzero literals.
Use a fresh proof output path. Any produced proof still requires the two
independent checks described above; a time-limited run remains incomplete.

## Entailed sparse residual bounds

`Order67AllLeafSparseCNF.py` preserves every clause of the pinned binary CNF and
adds redundant bounds with more direct cardinality propagation. For each
residual support, let `X` count selected nonempty low-copy indicators meeting
the support and `Z` count those missing it. There are 1,006 candidate nonempty
copy indicators; the original formula permits at most 53 to be true. The two
lists partition those indicators, so `X + Z <= 53`.

The original formula contains `X >= 53 - maximum`, which entails
`Z <= maximum`. Each original smaller-residual guard implies
`X >= 54 - r`, which entails the guarded `Z <= r - 1`. The exporter verifies
the exact physical-copy partition, the original total upper bound, and every
original guard and contact lower bound before adding its consequence. It
checks all 576 partitions and adds 3,328 such bounds. These arithmetic
implications, including Boolean-selection versions for disjoint finite sets,
are proved in `Order67ResidualCardinality.lean`.

The sparse bounds use one shared truncated PySAT totalizer per missed-copy
list. Their upper-bound use only requires the forward counting implications;
the exact count assignment supplies auxiliary values whenever the bound holds.
An exhaustive SAT-versus-arithmetic test passes 24,704 original-variable
assignments, including shared counters with distinct guards and bounds.

| Augmented instance | Value |
| --- | --- |
| Variables | 2,679,958 |
| Clauses | 13,074,995 |
| Bytes | 320,719,437 |
| SHA256 | `b12cf5a417ed1f63a110cbd598cb40d29d63f70c1f2ef883bfed2d5a1e237a64` |
| Encoding | `shared-binary-plus-sparse-residual-totalizers-v1` |

Generate it in a separate directory and run the same certificate checks:

```text
python Order67AllLeafSparseCNF.py --self-test
python Order67AllLeafCertificate.py all-leaf-sparse-certificate --encoding sparse --base-cnf all-leaf-certificate/unrestricted.cnf --cadical cadical --lrat-checker lrat-trim --lean-checker seven-spoke-checker
```

When reusing or checking an existing export, the driver identifies either
pinned encoding from its export record and enforces its exact hash. The
augmented formula has no additional mathematical hypothesis: its sparse bounds
follow from checked premises already present in the original native formula.
Its proof status remains separate from the export and arithmetic checks.

## Native proof-logging continuation: small controls only

`Order67AllLeafNativeProofCheck.py` validates a possible alternative route:
GlueCard4 native cardinality reasoning can emit a DRUP trace, which can be
checked against an appropriate clausal encoding and converted to LRAT.
Three nontrivial UNSAT controls passed: opposing thresholds (20 conflicts),
five pigeons in four holes (27 conflicts), and signed/repeated weighted
constraints under two guards (7 conflicts). A satisfiable inactive-guard
control returned SAT.

For each UNSAT control, `drat-trim` checked the trace in RUP-only mode against
a sequential-counter encoding and exported LRAT; `lrat-trim` and Lean then
independently accepted the normalized LRAT proof. The control encodings have
49–94 clauses, and the C LRAT checker's reported maximum resident set was
20 MB. The run used `drat-trim` commit
`2e3b2dc0ecf938addbd779d42877b6ed69d9a985`, built with
`gcc -D_DEFAULT_SOURCE drat-trim.c -std=c99 -O2 -o drat-trim`.

```text
python Order67AllLeafNativeProofCheck.py native-proof-controls --drat-trim drat-trim --lrat-trim lrat-trim --lean-checker seven-spoke-checker --compare-binary
```

The same three traces failed RUP checking against compact binary-counter
encodings. Equivalent formulas need not support the same unit-propagation
proof steps. Consequently this continuation cannot assume the existing compact
binary CNF will check the full native trace. A dry sizing of a shared exact
totalizer alternative gives about 64.9 million clauses, materially larger
than the binary export. Full-scale proof logging and checking have **not**
been performed; the small controls establish the interface and proof-logging
behavior, not resource feasibility for the unrestricted instance.
