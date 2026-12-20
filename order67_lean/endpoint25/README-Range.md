# Original 25-high endpoint and the seven remaining counts

The Init-only interval consumer is checked. The graph adapter has a kernel
check in a temporary public-module build. The genuine historical endpoint
and the closed application still need their ordinary import check.
Only `full` tests that application. No fixture defines the historical theorem.

## Interfaces

Use namespace `Erdos151.Order67.Endpoint25`, with `Host` from `Exterior41`
and host predicates from `Reduction`. All occurrences refer to the original
host on Fin 67. In particular, no completion or colouring premise enters
the small endpoint.

```lean
SafeThrough (k : Nat) : Prop :=
  ∀ {G : SimpleGraph (Fin 67)}, G.CliqueFree 4 → Adapters.highCountOn G ≤ k →
    ∃ T : Finset (Fin 67), 14 ≤ T.card ∧ Adapters.SafeOn G T

transport_iff (k : Nat) :
  SafeThrough k ↔ ∀ G : Host, K4Free G → Cap G → highCount G ≤ k → False

fromSafe25 : SafeThrough 25 →
  ∀ G : Host, K4Free G → Cap G → highCount G ≤ 25 → False

-- Pending genuine import in Applied.lean.in
Historical.exclude25 :
  ∀ G : Host, K4Free G → Cap G → highCount G ≤ 25 → False

Fixed (n : Nat) : Prop :=
  ∀ G : Host, K4Free G → Cap G → ¬ Colourable (marked G) → highCount G = n → False

seven_iff (small : ∀ G : Host, K4Free G → Cap G → highCount G ≤ 25 → False) :
  (∀ G : Host, K4Free G → Cap G → ¬ Colourable (marked G) → 33 ≤ highCount G) ↔
  (Fixed 26 ∧ Fixed 27 ∧ Fixed 28 ∧ Fixed 29 ∧ Fixed 30 ∧ Fixed 31 ∧ Fixed 32)
```

* `Range.lean` proves `cap_iff_missing`, the equivalence `step_iff n`
  splitting a safe-set theorem at the last count, and `from24and25`.
  The latter still takes the safe-set result through 24 and the exact-25
  contradiction as inputs. `RangeCheck.lean` supplies the importing tests
  and `assemble`. It applies `Threshold.combine` to `(seven_iff small).mpr cases`
  and the unchanged exterior and reduced-slice premises. This step needs
  no lower-bound conjecture, witness order, density or comparison input.
* `Equivalence.lean` rewrites on the same graph using
  `ofSimple_toSimple`, `highCount_eq`, `k4free_iff`, `cap_iff` and
  `cap_iff_no_fourteen`. The reverse implication uses `ofSimple`.
  `lower33_iff` expresses the first premise of `Threshold.combine` equivalently
  as exclusion on the inclusive interval 26 through 32 given `SafeThrough 25`.
  `Boundary.lean` tests the expanded implicit graph binder, accepts equality
  at 25, checks that a mere bound of 26 fails, then proves equality at 26
  under that bound. These are type checks, with no assertion of a witness.
* `Applied.lean.in` imports the actual historical module. `count_eq` and
  `safe_iff` compare both definitions for every Fin n. `translate` handles
  the implicit graph parameter. `AppliedCheck.lean.in` independently checks
  both signatures, the 25 and 26 tests and transitive axioms. Both templates
  stay outside all verified imports until a completed narrow build is supplied.

## Dependency evidence

The initial fork tip was `08d6ae0c445c50623651dec4d40955f84c3c9d5a`,
21 commits after `6be97b7fe59748a78929ef85a2ca8cd6c7f404a1`.
The declaration in `Order67G11TwentyFive.lean` (SHA-256
`2f934b7d8af7884f9f781d90623d242d06fd911f7ace2960abc62ec3f8361926`) is

```lean
Erdos151.Order67.safe_fourteen_of_at_most_twenty_five_high :
  ∀ {G : SimpleGraph (Fin 67)}, G.CliqueFree 4 → Erdos151.Order67.highCount G ≤ 25 →
    ∃ T : Finset (Fin 67), 14 ≤ T.card ∧ Erdos151.Order67.Safe G T
```

The three direct imports are `Order67G11TwentyFiveAssembly`,
`Order67G11TwentyFiveCases` and `Order67G11TwentyFour`. The proof uses
`G11.TwentyFive.exclude67` at equality and the earlier safe-set theorem
below 25. Assembly imports `Order67G11TwentyFiveReduction`, where
`small` is private and `one_requirement` is public. Its proof already
uses the constructors for `Satisfied`. The broad failure in
`Order67G11FrontierReduction` at 89 and 93 is outside this import graph.
The old 81-module partial report supplies no completed endpoint.

One path runs from TwentyFour through `Order67G11ZeroFloor`,
`Order67G11CoreCharge`, `Order67Generalisation12ChargeGeneral`,
`Order67Reduction` and the four archived OMAReductions in reverse suffix
order (`R2_H2_R2_H2_R1_H2_R3`, `R2_H2_R2_H2_R1`, `R2_H2_R2`, `R2`).
The last imports `FormalConjectures.ErdosProblems.«151»` and `Mathlib`.
No proof here invokes the conjecture. The archived R2 uses `type_of%`
for the type of the upstream variant.

Every run produces an ordered `narrow.txt` with each source SHA-256,
module and direct imports, including the external imports. The 720
repository sources and four archive sources give 1,403 internal edges.
The pinned inventory digest is
`c7846e67c408884401961c5f6358905127a864f2d70c8721a48e3d49c94cb4b1`.
The 40 shared focused inputs are listed in `shared.txt` with joint digest
`bcfbdaa00c39f0113efa589260ab05332399e60528b0717fd545491cdc9a785d`.
Archive extraction validates the hash from the pinned dependency manifest.

## Replay and observed results

Run from the repository root. Use Lean 4.33.1 at
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Each run requires a fresh
external directory and retains its own sources, logs, hashes and objects.
No build output is written to the checkout. The checker uses one Lean job
at a time with `-j1 -s65536 -DElab.async=false -DwarningAsError=true`.

```bash
export LEAN=/absolute/path/to/lean
R=$(mktemp -d)
CHECK=order67_lean/endpoint25/VerifyRange.py
python3 -B "$CHECK" range "$R/range"
# For the next two commands use the pinned Mathlib package search path.
python3 -B "$CHECK" adapter "$R/adapter"
python3 -B "$CHECK" public "$R/public"
```

* The ordinary Init-only `range` build passed all 38 modules in 31.148 s.
  Six axiom reports passed, including the importing `assemble` theorem.
* Ordinary Mathlib attempts received signal 9 at `Order67BareEdges`
  (117.248 s) and on separate attempts at `adapters.Basic` (69.049 s
  and 57.854 s). The host OOM counter was increasing. These attempts
  produced no Lean source diagnostic.
* The separate `public` diagnostic uses scratch copies with `module`,
  public imports and an exposed public section. Two private helper names
  in TwoTriangles are made public for that copy. The shared files in Git
  are unchanged. All 24 sources through Boundary matched these transforms
  after serial compilation with retries. Successful times include 60.774 s
  for Basic, 52.291 s for Graph, 42.107 s for Equivalence and 7.963 s for
  Boundary. It passed all six reports and both count tests.
* The additional Spelling namespace is generated from just the two
  definitions in the pinned `Order67Reduction.lean`, with the endpoint
  still an explicit argument. The public-module check passed in 272.350 s.
  This verifies `rfl`, `Iff.rfl`, translation and the parameter application.
  The generated public source SHA-256 is
  `6baffdf69e76a2985b88b5ec8538101050148c7792d5b91d296a8cb05d6c47d7`.
  Neither the adapter Project fixture nor a stand-in theorem is imported.
* All 16 actual reports list only `propext`, `Classical.choice` and
  `Quot.sound`. The audit also rejected a missing report and an extra
  axiom in mutated test logs. No claim is made for the historical axiom
  set or the closed application until `full` succeeds.

## First failure and narrow repair

There was no compatible cached 151 object or TwentyFive object. Importing
the real archived R2 gave `1:0: error: unknown module prefix 'FormalConjectures'`
in 0.280 s. The official 151 source gave
`16:0: error: unknown module prefix 'FormalConjecturesUtil'` in 0.243 s.
Following that dependency through FormalConjecturesForMathlib to its
Combinatorics.Additive.Coset module, Lean received signal 9 after 181.921 s
on the full Mathlib import. An independent attempt on the historical
Cases branch checked 35 modules (146.062 s combined), then
`Order67G11TwentyThreeTablesData` received signal 9. Neither branch
completed. No unrelated broad build was started.

The minimal repair is to build the missing official dependency with
adequate memory or restore compatible objects, then complete just the
TwentyFive target. Use the pinned formal-conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with the package revisions in
`order67_lean/build/dependency_manifest.json`, including Mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474`. Use the same Lean and Lake.
With a clean package environment and the range output above, run

```bash
export FORMAL=/absolute/path/to/formal-conjectures
test "$(git -C "$FORMAL" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd "$FORMAL" && LEAN_NUM_THREADS=1 lake build FormalConjectures.ErdosProblems.151)
export LEAN_PATH=$(cd "$FORMAL" && lake env python3 -c '
import os
paths = os.environ["LEAN_PATH"].split(os.pathsep)
print(os.pathsep.join(dict.fromkeys(os.path.abspath(x) for x in paths if x)))')
python3 -B Order67G11Rebuild.py --revision HEAD --lean "$LEAN" \
  --formal "$FORMAL" --reductions "$R/range/red" --target Order67G11TwentyFive \
  --out "$R/narrow"
python3 -B "$CHECK" full "$R/full" --narrow "$R/narrow"
```

Use absolute package paths in LEAN_PATH. The full check rebuilds the
ordinary adapter first, matches source and external object hashes and
runs `VerifyNarrowBuild.py` before loading the two templates. It uses
no diagnostic objects. Only then can `Historical.exclude25` supply
`small` to `seven_iff`. The seven original exclusions and the other
premises of `Threshold.combine` remain separate obligations.
