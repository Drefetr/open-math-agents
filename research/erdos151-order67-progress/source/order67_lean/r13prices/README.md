# Round 13 prices for the order-67 transfer

**The fourth field is proved for all 196,927 emitted rows.** In
`Erdos151.Order67.R13`, [Prices.lean](Prices.lean) exports

```lean
theorem prices_checked : Nonpositive (book filteredRows rates)
```

The theorem has no graph hypothesis. `filteredRows_length` checks the total.
For every member, `row_spec` gives degree, length, sorted tokens, token
bounds, even ordered link count and the inequality. The net adjustment in
`book` is the signed sum of charges. Degree and link terms enter the score.

The fetched comparison commit was `02424758be60e12bb98985a76fb1b838c0d8c092`.
The [published interface commit](https://github.com/Drefetr/open-math-agents/commit/dbf8f5bc2262cef58ec504eda49a6354e5998f62)
has the same directory tree as local commit `b4584b05291b17d98291c0fbe1905c0cf2dd7d9b`.
The import `order67_lean.r13prices.R13Interface` depends only on the existing
[Exterior41](../exterior41/Exterior41.lean) chain. Its locked LF source has
SHA-256 `8caf2c65195475ba782d6afbaa64dfdb67e643353b23e05dc33531d68ab33590`.
[Probe.lean](Probe.lean) is its separate synthetic orientation test.

## Using the result

* For variable rows and rates import `order67_lean.r13prices.R13Interface`.
* For the concrete list and rates import `order67_lean.r13prices.Data`.
  [RateTable.lean](RateTable.lean) provides `rates_positive : PositiveRates rates`
  for **all** natural a, b, k at thresholds 1 through 9. `rates_of_mem`,
  `rates_of_absent`, `quote_spec`, `priceKeys_nodup` and `priceRows_length`
  describe the ordinary source. Every query checks all four coordinates
  even when an out-of-range key shares a search index with a genuine one.
* To address rows import `order67_lean.r13prices.Membership`. Apply
  `mem_filteredRows.mpr` and choose the disjunct for degree 8 through 12.
  Supply a block in the corresponding list, a zero-based index less than
  its count, and equality to the addressed row. See `first8_mem` in
  [Boundary.lean](Boundary.lean). `Deck.mem_expand` proves both directions,
  `Deck.get_token` identifies the token at any position, and `book_of_mem`
  constructs the projected triple. No price check appears in admission.
* For the numerical theorem and conditional join import
  `order67_lean.r13prices.Prices`. The [consumer](Consumer.lean) checks
  the direct use of `joinInputs` and the three-premise theorem
  `inputs_of_survival` on the same host and catalogue.

The next consumer supplies these fields of [Inputs](../exterior41/Transfer.lean).

| Field | Evidence still required on the same G |
|---|---|
| Private groups (12) | For each individual witness Q of order at most 26, prove `PrivateInput G Q` using the selected set and comparison in [Private](../exterior41/Private.lean). |
| Prescription failure (13) | For such Q with `AllCaps Q`, give `Failure65 Q` as in [Prescription](../exterior41/Prescription.lean). |
| Graph survival (14) | Give `Survival G filteredRows rates`, including `Starts Q → Covers (book filteredRows rates) Q`. Use the coverage certificate for this exact list and `rates_positive`. |

With those premises `inputs_of_survival` gives `Inputs G (book filteredRows rates)`.
The consumer applies `Exterior41.order27` under `K4Free G`, `Cap G` and
`Room G`. [Room30](../integration/Room30.lean) supplies room at 30 highs
given K₄-freeness. The numerical proof has no high-count assumption and
does not establish graph coverage, the order floor in isolation or an
endpoint exclusion. It imports no concurrent graph work.

### Compatibility with the published survival proof

A separate private consumer imported `order67_lean.r13survival.WithData`
from `2746c6e9dcff5eba1873382b86a20ce4f1bf4e73` together with
`order67_lean.r13prices.Prices`. Lean accepted the following use of the
common interface in `Erdos151.Order67.R13` with `Reduction Exterior41` open.

```lean
theorem join14_15 {G : Host} (h4 : K4Free G) (c : Certificate filteredRows)
    (groups : ∀ Q, Witness G Q → order Q ≤ 26 → PrivateInput G Q)
    (failure : ∀ Q, Witness G Q → order Q ≤ 26 → AllCaps Q → Failure65 Q) :
    Inputs G (book filteredRows rates) :=
  joinInputs groups failure (survival_filtered h4 c) prices_checked
```

The transitive axioms were `propext`, `Classical.choice` and `Quot.sound`.
The join still requires a coverage certificate for this exact list.
The price modules remain independent of the survival proof.

## Kernel verification

[Data.lean](Data.lean) concatenates `rows8` through `rows12` in replay order.
Each is the flat map of a fixed list of blocks. A block stores its count
and a natural number containing that many rows, least significant first.
The width is 12 times d bits per row. Each successive 12-bit field is a
zero-based dictionary index. Equal tokens occupy separate positions.
Dictionary entry j occupies the 72 bits starting at 72j.

| Bits | Meaning |
|---|---|
| 40–71 | Complete token t |
| 36–39 | Generator stores the common-neighbour count. Lean checks bit 36 for parity and ignores 37–39. |
| 0–35 | 2³⁰ + C · common(t) + charge(r,d,t) |

[Engine.lean](Engine.lean) decodes the high field without consulting the
cached arithmetic. For every dictionary entry `wordTest` checks the token
bounds and recomputes the low field and required parity bit using the
actual common-degree digits. [Digits.lean](Digits.lean) proves both token
and five-digit round trips, each digit at most eight on a valid token,
and supply and demand at most nine. `links` uses the full sum of the
digits. The signed zero-threshold term switches sign with orientation.
A positive threshold is included exactly when the supplied or demanded
amount reaches it. Demand uses the reversed key.

Each low field is at most 2³². Twelve such fields cannot carry into bit
36. [Words.lean](Words.lean) proves `sum_words` using this fact. The test

```text
sum(words) mod 2^37 ≤ d · (2^30 + 3 · C) − A
```

forces parity zero and implies
`A + C · (links − 3d) + net ≤ 0`. [Soundness.lean](Soundness.lean)
proves the range extension, row invariant, block traversal and list
concatenation rules. Each `FamilyD` joins contiguous dictionary ranges
starting at zero and all the individual block proofs against the same
`blocksD` list, then checks the exact length. `Sound.nonpositive` applies
the result to every triple admitted by the public existential `book`.

The `RowsD` modules hold data, `CheckDPartNN` hold bounded kernel reductions
and `CheckD` imports the parts. A range proof checks at most 64 dictionary
entries and a block proof checks at most 512 rows. Each part has at most
six such proofs. There are 3,798 dictionary words, 392 blocks, 78 checking
parts and 2,020,698 token positions. A single-module attempt at degree 9
was killed at 2,008,960 KiB peak RSS. The split build checks every family.

## Reproduction from the repository root

Use Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` on PATH
or set LEAN to the absolute path to that executable. Use Python 3.11 or
later. The serial driver follows the actual imports, treats warnings as
errors and accepts only `propext`, `Classical.choice` and `Quot.sound` in
the transitive axiom reports. It uses one fresh LEAN_PATH root and needs
neither Mathlib nor a historical build.

```sh
p=order67_lean/r13prices
python3 -B "$p/check.py" --target interface
python3 -B "$p/check.py"
```

For a private reconstruction by the survival author, the following
prepares the data, rate proofs and address lemmas without the row checks.
Build subsequent modules into the same private root.

```sh
p=order67_lean/r13prices
private=$(mktemp -d)
python3 -B "$p/check.py" --target data --output "$private/objects"
export LEAN_PATH="$private/objects"
python3 -B "$p/Decode.py" "$private/filtered"
(cd "$p" && sha256sum -c Generated.sha256)
```

[Decode.py](Decode.py) reconstructs the exact LF stream, including the
space at each row end, directly from the emitted dictionaries and block
literals. It checks the digest and refuses to overwrite an existing
output. To regenerate sources independently, recover the pinned archive
as in [manuscript §9](../../order67_unified_interval/manuscript/README.md).
Use a clone containing both bundle prerequisites. This extracts only
the historical Round 13 sources to private storage.

```sh
set -eu
p=order67_lean/r13prices
manifest="$PWD/$p/Generated.sha256"
private=$(mktemp -d)
bundle=order67_unified_interval/manuscript/Round17.bundle
echo "40f4d4383b309541c848a2dc6fa685e81a624d9d88e6b16fd5b5a3ccf8b0ff6b  $bundle" | sha256sum -c -
git bundle verify "$bundle"
git fetch "$bundle" HEAD
test "$(git rev-parse FETCH_HEAD)" = 1a9cb153674c52b2dcffd1f548fa3be8e15a7915
mkdir "$private/r13"
git archive FETCH_HEAD:order67_unified_interval/critical_transfer/round13 | tar -xC "$private/r13"
python3 -B "$p/Decode.py" "$private/filtered"
python3 -B "$p/Generate.py" "$private/r13/Prices.json" "$private/filtered" "$private/source"
(cd "$private/source" && sha256sum -c "$manifest")
python3 -B "$p/Replay.py" "$private/r13" --filtered "$private/filtered"
```

For the full local replay, set LINKS to a directory containing the
pinned `seeds` and `catalogue` inputs and use the same archived sources.

```sh
python3 -B "$p/Replay.py" "$private/r13" --links "$LINKS"
```

[Replay.py](Replay.py) pins the source files, runs the C++17 generator
with **123**, the matcher, the independent Python matching audit and
the archived exact price verifier, then compares all 95 generated files
byte for byte. The `--filtered` route skips generation and matching.
[Generated.sha256](Generated.sha256) records each generated source hash.
The regenerated bytes, price extraction, strict lexicographic order and
uniqueness of complete rows are external checks. The arithmetic and
membership theorems concern the actual Lean definitions. Neither the
seed census nor graph-to-row coverage is inferred from a hash.

## Evidence

| Input | SHA-256 |
|---|---|
| seeds | `8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a` |
| catalogue | `e4a25aab130ba8121227b15d9bbd20daad471bba24c79b163735a4bb4afc327c` |
| raw | `5bf16e9a630aa8f26b2f806dc54241810491959406619370e9a47d98c79d8581` |
| filtered | `d785c2ea1f5073a9eac021113def19675d98f13bb6fa3c8ee6c904d331322c73` |
| Prices.json | `5e0c13f4587a3529f2b436f05fbabfeecde3b12773a85289cb9a82ca67f0d0c6` |

The initial 987,091 rows gave 395,672 distinct rows, then 199,725 and
196,927, stable on the next pass. Of 649 price entries, the two signed
sentinels give A = 7,426,554 and C = 27,834,010. The B key is absent,
giving zero. The 647 ordinary keys comprise 419 skew prices, including
148 negative ones, and 228 prices at positive thresholds. No signed
sentinel is converted to a natural key. No price search was run.

| d | Rows proved in Lean | Dictionary words | Blocks | External maximum |
|---:|---:|---:|---:|---:|
| 8 | 10,305 | 500 | 22 | −98 |
| 9 | 41,509 | 859 | 83 | −98 |
| 10 | 31,588 | 1,247 | 63 | −97 |
| 11 | 113,503 | 1,173 | 223 | −96 |
| 12 | 22 | 19 | 1 | −98 |

The exact maxima are from `Verify.py` and an independent packed score
calculation. Lean proves nonpositivity. The negative tests include the
threshold 2/3 boundary, reversed skew and demand, invalid lookup keys,
a malformed sentinel, duplicate price key, noninteger price, negative
positive-threshold price, omitted first block, bad index, ordering,
trailing bits and corrupt digit. Replacing the signed (0,1,33,0) price
by 30,000,000 changes the first real row from −114,739,002 to +16,090,514.
`mutation_rejected` proves the resulting book violates nonpositivity.

The first pinned-input replay took 272.1 s to generate, 1.3 s to match,
10.5 s for the independent matching audit and 7.2 s for price verification.
The complete `Replay.py --links` run, including rebuild, mutations and
regeneration, passed in 299.0 s. The `--filtered` route passed separately.
A checkout with automatic CRLF conversion enabled retained all 95
generated hashes and decoded to the same complete filtered bytes.

For a fresh checkout of this commit, the local `.gitattributes` selects LF.
When applying the patch to a Windows checkout that predates those attributes,
Git can leave both old and new files in CRLF form even though the index has
the correct data. For that case use a clean, separate worktree created with
`git -c core.autocrlf=false worktree add` and apply the patch there with
`git -c core.autocrlf=false am`. The driver verifies the original LF bytes.

The fresh serial Lean run on Linux checked **138 modules in 438.5 s**
with peak child RSS **952,864 KiB**. All 23 transitive axiom reports
passed, one from Probe and 22 from Consumer. The public price and join
theorems use only `propext`, `Classical.choice` and `Quot.sound`.
