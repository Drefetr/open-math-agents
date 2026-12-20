# Original graphs through 25 highs

**Status.** The parameterised bridge and the original-host consumer passed. The unconditional `exclude25` binding remains unverified. The first missing dependency and recovery commands are below.

The target is the original host on its original labels. No marked colouring, Ramsey bound, signing, completion, degree bound or exterior hypothesis enters the transport. The namespace is `Erdos151.Order67.Endpoint25`. In the statements below open `Erdos151.Order67.Reduction` and use `Exterior41.Host`, the existing abbreviation for `Graph (Fin 67)`.

## What the consumer needs

```lean
def Through25 : Prop :=
  ∀ G : Host, K4Free G → Cap G → highCount G ≤ 25 → False

theorem floor26 (small : Through25) (G : Host) (k : K4Free G) (c : Cap G) :
    26 ≤ highCount G

theorem lower33 (small : Through25)
    (middle : ∀ G : Host, K4Free G → Cap G → ¬ Colourable (marked G) →
      26 ≤ highCount G → highCount G ≤ 32 → False) :
    ∀ G : Host, K4Free G → Cap G → ¬ Colourable (marked G) → 33 ≤ highCount G
```

[Original.lean](Original.lean) and [OriginalCheck.lean](OriginalCheck.lean) use the same G throughout. The latter imports Lower33 and Integration06 and supplies `lower33 small middle` directly to `Threshold.combine`. Its separate reduced-host inputs and slices remain explicit. No assumption on individual witnesses is made here.

[Transport.lean](Transport.lean) proves `transport` and the converse in `endpoint_iff` for an interface between two graph representations. The right side is exactly `Through25`. The left side supplies a safe finset of size at least 14 at counts through 25. [Bridge.lean](Bridge.lean) specialises this to the adapter API.

| Interface field | Adapter theorem | Use |
| --- | --- | --- |
| back | ofSimple_toSimple | Rewrite ofSimple (toSimple G) to G |
| four | k4free_iff | Obtain CliqueFree 4 |
| count | highCount_eq | Preserve the count of vertices of bare degree at least six |
| cap | cap_iff | Transport the cap to finsets |
| noFourteen | cap_iff_no_fourteen | Refute the supplied safe finset |

```lean
def Safe25 : Prop :=
  ∀ {G : SimpleGraph (Fin 67)}, G.CliqueFree 4 → Adapters.highCountOn G ≤ 25 →
    ∃ T : Finset (Fin 67), 14 ≤ T.card ∧ Adapters.SafeOn G T

theorem exclude25_of_safe (endpoint : Safe25) :
    ∀ G : Host, K4Free G → Cap G → highCount G ≤ 25 → False

theorem exact_statement : Safe25 ↔ Through25
```

[Consumer.lean](Consumer.lean) expands the theorem parameter and checks equality at 25. At 26, `fail_if_success` tests a direct attempted application, then antisymmetry proves that the count can only be 26. The independent numeral check refutes the proposed weakening of the inequality. None asserts that an obstruction at 26 exists.

## Historical source and audit boundary

Start revision `08d6ae0c445c50623651dec4d40955f84c3c9d5a` descends from Lower33 `6be97b7fe59748a78929ef85a2ca8cd6c7f404a1` by 21 commits. Their diff contains only other packages under order67_lean. The project tree had no AGENTS.md. The pinned build metadata is in [dependency_manifest.json](../build/dependency_manifest.json).

[Imports.txt](Imports.txt) records the transitive project closure in dependency order, one line per module with SHA-256, module name and every direct import in source order. The 720 repository files and four archived reductions give 724 sources and 1,403 internal import edges. External libraries are leaves of this inventory. The archive hash and four regular members are checked before the comparison. The three direct imports of [Order67G11TwentyFive.lean](../../Order67G11TwentyFive.lean) are Order67G11TwentyFiveAssembly, Order67G11TwentyFiveCases and Order67G11TwentyFour. Assembly reaches Order67G11TwentyFiveReduction. The separate Order67G11FrontierReduction and Order67G11Audit are absent. The earlier failure constructing TwentyFive.Satisfied at lines 89 and 93 has no bearing on this path. The historical 81/724 run had no completed endpoint object.

One route to the definitions runs from Order67G11TwentyFive through Order67G11TwentyFour, Order67G11ZeroFloor, Order67G11CoreCharge and Order67Generalisation12ChargeGeneral to [Order67Reduction.lean](../../Order67Reduction.lean). Its public `highCount` and `Safe` use the ambient [Order67BareEdges.lean](../../Order67BareEdges.lean). They agree by `rfl` and `Iff.rfl` respectively with the adapter definitions. The other import follows the four archived OMAReductions back to Mathlib and FormalConjectures.ErdosProblems.«151». The open conjecture proof cannot serve as an input. Only the actual endpoint's transitive axiom report can settle this check.

The required declaration is public in namespace `Erdos151.Order67`. The input file has Git blob `858c2e67cc654cb0819b72481cd443694db79afd` and SHA-256 `2f934b7d8af7884f9f781d90623d242d06fd911f7ace2960abc62ec3f8361926`.

```lean
theorem safe_fourteen_of_at_most_twenty_five_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 25) :
    ∃ T, 14 ≤ T.card ∧ Safe G T
```

The equal branch calls `G11.TwentyFive.exclude67` with the cap deduced from failure of the conclusion. The strict branch uses the through-24 endpoint. No private lemma, transversal endpoint or conjecture is an argument of the adapter.

## Reproduce

Use Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and Python 3.10 or later. Run at repository root. Use an absolute path for LEAN. Each check uses a fresh external output directory and preserves its logs. Supply a new path with `--out` to choose it. All checks are serial with `-j1 -s65536`. The checker treats warnings as errors in the adapter and relation checks and rejects missing or additional reports and axioms outside propext, Classical.choice and Quot.sound.

```bash
P=order67_lean/endpoint25
python3 -B "$P/check.py" --plan
python3 -B "$P/check.py" --original
```

The original-host consumer needs only Init. For the Mathlib checks use the pinned package libraries on LEAN_PATH. The `--bridge` check compiles the 26-module adapter closure and separately checks a generated type probe. The lower-memory `--public` alternative uses Lean's module system for temporary copies. It prefixes the module header, makes the direct imports public, and adds an exposed public section. Only `samePair` and `samePair.flip` in TwoTriangles lose the private qualifier because the exposed definition `withoutEdge` refers to them. No proof body changes. Every copy stays outside the checkout. These two checks have **no** imported historical proof.

```bash
export LEAN_PATH="$(find "$FORMAL/.lake/packages" -type d -path '*/.lake/build/lib/lean' | sort | paste -sd:)"
python3 -B "$P/check.py" --bridge
python3 -B "$P/check.py" --public
```

The probe extracts only the two definitions from Order67Reduction and the binders and conclusion from Order67G11TwentyFive. It puts these in a separate Probe namespace and accepts the declaration as a theorem parameter. This checks both reflexivity lemmas and the application to the expanded signature. It supplies no proof of the extracted statement. The old Project.lean.in fixture is never used.

### Genuine import

Use a clean, prebuilt Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and all nine pinned packages. Set FORMAL and LEAN to absolute paths. The first command validates the inventory and extracts the reductions. The second builds exactly that frozen target. Use a machine with enough available memory for the full Mathlib import. An empty directory avoids modifying earlier partial manifests or logs.

```bash
set -eu
P=order67_lean/endpoint25
W="$(mktemp -d)"
python3 -B "$P/check.py" --plan --out "$W/plan"
python3 -B Order67G11Rebuild.py --revision HEAD --target Order67G11TwentyFive \
  --lean "$LEAN" --formal "$FORMAL" --reductions "$W/plan/red" --out "$W/narrow" \
  >"$W/narrow.log" 2>&1
python3 -B "$P/check.py" --live --formal "$FORMAL" --build "$W/narrow" --out "$W/live"
```

For an existing compatible narrow build use the final command with its build path. The checker compares the current inventory and the manifest revision, checks the compiler and external pins, then invokes VerifyNarrowBuild.py to validate all 724 dependency keys, sources, objects, logs, endpoint types and axiom reports. The official source is pinned separately. Both external object hashes must agree with the narrow manifest. For local hashes different from the historical Windows build, the driver also checks package Git revisions and tracked source changes. The live run shares the verified Order67BareEdges object and builds the adapter consumer before the historical binding. It never generates Probe. Only three templates are enabled, in this order.

1. [Names.lean.in](Names.lean.in) imports the real Order67Reduction and applies the adapter bridge to an explicit theorem parameter in the historical vocabulary.
2. [Endpoint.lean.in](Endpoint.lean.in) imports Order67G11TwentyFive and passes the fully qualified declaration to `of_historical`. The intended export is `Erdos151.Order67.Endpoint25.exclude25 : ∀ G : Host, K4Free G → Cap G → highCount G ≤ 25 → False`.
3. [CheckEndpoint.lean.in](CheckEndpoint.lean.in) imports that result, checks both boundaries and requests five axiom reports, including the original historical theorem and the final export.

The templates have no effect on ordinary imports until checked. Promote them to .lean only after this run succeeds.

## Verification record

Lean reported version 4.33.1 on Linux at the commit above. The release archive SHA-256 was `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`. The pinned Formal Conjectures manifest matched the nine package revisions. The 8,690 Mathlib and package cache modules included Mathlib.olean with the published hash `35ab1ec9b0fad25ed6f1f267d045812c90505d81472bcaafb6b93d0e05938ff7`. No compatible historical endpoint or official problem object was present. An existing local Order67Reduction object came from a proof extraction with a substituted import. It was excluded.

The working volume started with about 70 MiB free. A private sparse checkout and external build volume with 19 GiB free kept existing work and logs intact. The broad audit remained paused. No historical file or shared interface was edited.

| Check | Result |
| --- | --- |
| Inventory | 724 sources, SHA-256 `c7846e67c408884401961c5f6358905127a864f2d70c8721a48e3d49c94cb4b1`, 3.341 s |
| Init-only integration | Fresh `--original` check of all 40 modules in 66.091 s. All six reports passed, including transport, endpoint_iff and Threshold.combine. |
| Ordinary Mathlib build | First stop in adapters/Basic.lean after 181.633 s, SIGKILL. A separate retry ended the same way after 156.949 s. No Lean source error was printed. |
| Public-module adapter | All 26 sources and the probe succeeded under the public-copy transformation. Successful per-module times totalled 352.744 s across serial runs with retries. All generated sources were compared byte for byte to the driver's transformation. |
| Bridge and consumer | 58.100 s and 29.827 s in that run. All seven reports passed. Both boundary tests passed. |
| Isolated source probe | 86.736 s. All four reports passed. The two unused proof binder names have leading underscores for the warning check. The generated public probe SHA-256 was `5a945f35bb4bfb7234c87a95bf6170970f0111fac14e61810f7826a05834a044`. |

All 17 reports from the two consumers and the probe contained exactly propext, Classical.choice and Quot.sound. The four reports in the separately imported Lower33 module also used only those axioms. The audit parser rejected 16 negative tests involving missing, repeated, placeholder or extra axioms.

### First unresolved dependency and recovery

The real route reaches the pinned Formal Conjectures source through OMAReductions. The first archived file imports FormalConjectures.ErdosProblems.«151» and Mathlib. The official module in turn imports FormalConjecturesUtil, which imports FormalConjecturesForMathlib. Its line 57 imports FormalConjecturesForMathlib.Combinatorics.Additive.Coset. That source has only `public import Mathlib`. It was chosen as the first direct test of the full library after the focused consumer passed.

The unchanged Coset.lean, SHA-256 `711dbbbf380dc98db33f598ec69e7e233d398d562ab7de668be95aea8a989737`, terminated by SIGKILL (subprocess return code −9) after 280.497 s, with 175,709 major page faults. No object or Lean diagnostic was produced. The machine was under memory pressure. This does not identify a proof error. The 724-module plan succeeded, but the first missing external objects prevented building the historical endpoint. There is no fresh historical or assembled axiom report.

Minimal reproduction from the pinned Formal Conjectures source tree with the library path above and a private output directory follows.

```bash
cd "$FORMAL"
OUT="$(mktemp -d)"
M=FormalConjecturesForMathlib/Combinatorics/Additive/Coset
mkdir -p "$OUT/$(dirname "$M")"
"$LEAN" -j1 -s65536 -DwarningAsError=true --root="$FORMAL" -o "$OUT/$M.olean" "$M.lean"
```

The minimal recovery is to reuse a complete, compatible official-problem cache or finish that target on a host with more available memory before the genuine import commands above. With Lake and the pinned checkout, the external target is `lake build 'FormalConjectures.ErdosProblems.«151»'` with the scheduler set to one job. Recheck the package pins. No patch to FrontierReduction is relevant. The only mathematical input still needed for `exclude25_of_safe` is `Safe25`. The first consumer can use `floor26` immediately when the live binding passes. The later `lower33` application also needs the 26–32 argument.
