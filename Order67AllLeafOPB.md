# Direct pseudo-Boolean certificate route for the unrestricted all-leaf case

This route exports the **exact original unrestricted native formula** for the
fourteen-eight-spoke branch. It introduces no support cap, new assumptions,
redundant strengthening constraints, or auxiliary variables. **The checked
certificate for this research formula remains unresolved.** Two bounded
proof-logging attempts reached their limits without a complete refutation.
The successful small controls below establish the exporter's tested algebra
and the checker's positive/negative behavior; they are not a certificate for
the research formula. The separately reproduced GlueCard4 UNSAT result did
not produce a proof certificate.

## Exact exported instance

| Quantity | Value |
| --- | ---: |
| Original Boolean variables | 61,630 |
| Ordinary clauses | 450,376 |
| Native weighted cardinalities | 15,686 |
| OPB constraints | 466,062 |
| Added variables | 0 |
| OPB bytes | 45,664,556 |

The OPB SHA-256 is
`c98071e545e95497c15983e93c15571b57b3d0cef2f721546a77d01f2c433229`.
The original ordered clause and native-cardinality stream hashes are,
respectively:

```text
8df4acc3ae40bffb14287f96d666b4221a11f2619611c62af70b30a0ef693df1
4776bbe018a954bc088523d72abb3bfa653817b94c8023b5117904236c94a5d8
```

`Order67AllLeafOPB.py` calls the independently checked recorder in
`Order67AllLeafCNF.py` and requires these fingerprints. It converts a clause to
the inequality that at least one literal is true. For every native at-most
constraint it uses the identity

\[
\sum_{j=1}^{m}\ell_j\le b
\quad\Longleftrightarrow\quad
\sum_{j=1}^{m}(1-\ell_j)\ge m-b.
\]

Repeated literals are retained as integer coefficients. In particular, repeated
guard literals are not deduplicated into unit coefficients. The exporter parses
every written OPB line back into its signed-literal multiset and bound and
compares it with the original stream; it also checks the header and EOF.
There are 768 exhaustive small Boolean controls for positive/negative literals,
duplicate weights, guards of either polarity, boundary bounds and clauses.
An independent source review found no conversion issue.

The header includes `#equal= 0 intsize= 64`, as required by the pinned
RoundingSAT proof-logging parser. Internal solver preprocessing may report
fewer active constraints; the exported file and proof header retain all
466,062 input constraints.

## Completed bounded attempts

Both attempts used the exact OPB hash above and the same pinned RoundingSAT
binary. The second enabled the binary's native LP solver; its log confirms LP
initialization. No input constraints changed between attempts.

| Attempt | Limit | Observed wall seconds | Outcome | Partial proof bytes |
| --- | --- | ---: | --- | ---: |
| LP disabled | 900-second solver limit | 911.836 | Exit 4, `s TIMELIMIT`; proof concludes `NONE` | 386,581,012 |
| LP enabled | 600-second hard wall limit | 600.052 | Wrapper killed solver at deadline; no proof conclusion or end marker | 2,441,216 |

The first partial proof has SHA-256
`8a57423aaf80e490ad9faff0134a7413dbee39639ea7af33c5a2deb67045417b`.
The second has SHA-256
`186ae5a4ed82a66f189ec1b4a25c56491cac5b77ef4ab01520c4668eb3691049`.
These hashes identify incomplete outputs; neither output is a certificate.
The pinned checker was not run on either known incomplete proof.

Exact commands, input identities, elapsed times, exit/timeout status, log
hashes, proof hashes, sizes and final fragments are in
`certificates/erdos151-all-leaf-pb/attempt-lp-disabled.json` and
`attempt-lp-enabled.json`. The corresponding solver logs are stored beside
the receipts. The large partial proof files are excluded from the repository.

The remaining requirement is a complete refutation for this exact input,
successfully checked with the gate described below. These time limits do not
contradict the separately reproduced native solver's UNSAT result, and they
do not settle the certificate requirement. No further search variant was
started after the second checkpoint.

## Reproduction

From the integrated repository, using the same Python 3.12.16 environment with
`python-sat==1.9.dev25` and `six==1.17.0`:

```sh
python Order67AllLeafOPB.py --self-test --output evidence/unrestricted.opb
```

For separate worktrees, `--recorder-root PATH` selects the directory containing
`Order67AllLeafCNF.py` and its dependencies.

### RoundingSAT

The official source is pinned at
`d4edbf7908a9bb951fd181940919e0f3ac7ab1ee`. The official Linux static build used
here embeds `d4edbf7` and has SHA-256
`cf115250c7539000b39b950d53ddf9d1dfd4ca0d004caf52038a116e7efe3ed5`.
Its proof format is VeriPB 2.0. Download/build instructions and OPB syntax are
in the project's [pinned README](https://gitlab.com/MIAOresearch/software/roundingsat/-/blob/d4edbf7908a9bb951fd181940919e0f3ac7ab1ee/README.md)
and [input-format documentation](https://gitlab.com/MIAOresearch/software/roundingsat/-/blob/d4edbf7908a9bb951fd181940919e0f3ac7ab1ee/InputFormats.md).

```sh
roundingsat --lp=0 --time-limit=900 \
  --proof-log=evidence/unrestricted.pbp evidence/unrestricted.opb
```

This reproduces the initial single-threaded configuration, with LP disabled.
The second configuration was:

```sh
roundingsat --lp=1 --verbosity=2 --time-limit=600 \
  --proof-log=evidence/unrestricted-lp.pbp evidence/unrestricted.opb
```

For the recorded second attempt, Python's
`subprocess.run(command, timeout=600)` also enforced the hard wall deadline;
the solver's own time limit alone was not used as a wall-clock guarantee.
Both commands operate on the original formula. A solver's UNSAT line,
successful exit, or partial proof file is not sufficient evidence of a
checked refutation.

### VeriPB 2.3.0

The checker uses official `version2` source commit
`b0d55dc87b5aaf55b14747be564a8e9060c081f3`. This older Python/C++ implementation
supports the emitted 2.0 proof format and avoids installing a Rust toolchain.
Use the [pinned official checker instructions](https://gitlab.com/MIAOresearch/software/VeriPB/-/blob/b0d55dc87b5aaf55b14747be564a8e9060c081f3/README.md).

The recorded Linux build used Python 3.12.16, GCC/G++ and installed GMP/GMPXX/zlib
development libraries. The Python build pins were:

```text
setuptools==75.8.2
wheel==0.45.1
Cython==3.0.12
pybind11==2.13.6
setuptools-git-versioning==1.13.6
packaging==26.4
```

For example, after checking out the pinned source and creating an isolated
environment:

```sh
veripb-env/bin/python -m pip install setuptools==75.8.2 wheel==0.45.1 \
  Cython==3.0.12 pybind11==2.13.6 setuptools-git-versioning==1.13.6 packaging==26.4
CC=gcc CXX=g++ veripb-env/bin/python -m pip install --no-build-isolation ./VeriPB

veripb-env/bin/veripb --requireUnsat \
  evidence/unrestricted.opb evidence/unrestricted.pbp
```

The explicit GCC selection avoids inheriting an unavailable `clang++` from
the local Python build configuration. The installed verifier's 51-file hash
inventory is recorded in `tool-provenance.json` under
`certificates/erdos151-all-leaf-pb/`. Linux or WSL is the documented environment
for these commands.

## Controls and trust boundary

The controls in `certificates/erdos151-all-leaf-pb/controls/` include a genuine
two-variable UNSAT proof, a satisfiable alteration of its formula with the same
constraint count, and a broken derivation. The pinned checker with
`--requireUnsat` accepted the genuine case and rejected both negative cases
with exit code 5. Commands, outputs and source/tool identities are recorded
beside them.

A completed research proof must pass `--requireUnsat` with exit zero and the
explicit `s VERIFIED UNSATISFIABLE` result against the exact OPB hash above.
Successful checking would provide an independent pseudo-Boolean certificate.
It would **not** be a Lean LRAT replay, a CakePB kernel check, or a theorem
formalizing the original graph-to-formula reduction. The
[VeriPB project](https://veripb.org/) documents the separate formally verified
CakePB backend; that backend is not part of this run.
