# Scope and replay

## Provenance

Source and actual base both equal [2769369847204c86047042aa5c5c99864268f210](https://github.com/Drefetr/open-math-agents/commit/2769369847204c86047042aa5c5c99864268f210). The initial refresh and the prepublication check of `research/rr-77-synthesis` showed no later changes. The destination `research/rr-80-completion` was absent and was created directly there. Direct Git transport failed TLS validation. The GitHub connector supplied the refs, pinned readings and publication route. A separate sparse checkout using cached Git objects verified the base and its tree `74de6b7f5a1b0aa5eb8c25ea9841e05582e2ac91`. The local source readings matched the connector blob IDs. Earlier readings were taken at their own commits, outside the checkout. No merged history or earlier build output is required.

All input paths below are under `RamseyRelative/Parallel/`.

| Folder | Pin | Files read |
|---|---|---|
| 77-synthesis | `2769369847204c86047042aa5c5c99864268f210` | README.md, Bridge.md, Checks.md |
| 37-descent | `79be93ee8aaaa694c942c6a3cce9547424869259` | README.md, Obstruction.md |
| 38-exchange | `0d417841f98731f6e04e6562298afb6010e1f94a` | README.md, Rigidity.md |
| 61-critical | `65c7c0d59dff685cf7f57bc167385a6d3b358608` | README.md, Obstruction.md |
| 63-cuts | `d14140d844702593c9aad92b248ca8e4cbdc2b38` | Cuts.md |

## Lean

The three modules use Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and only Init imports. Each is standalone. The replay treats warnings as errors, checks all 13 indicated axiom reports against the list `propext`, `Classical.choice`, `Quot.sound` and runs `leanchecker --fresh` including imports for each module. Build products go to a temporary directory.

| File | Checked statement and interface |
|---|---|
| [Stars80.lean](Stars80.lean) | In `RamseyRelative.Stars80.System`, use two endpoint maps for a simple edge set and a fixed admissibility predicate on vertex sets. `nested_filter` and `dispensable_iff_hit` are exact witness tests. Under `BreaksPairs` (any two erasures admit a witness), `exact_pair`, `unique_pair`, `no_third_edge` and `induced_star_forest` prove the support and endpoint conclusions. |
| [Completion80.lean](Completion80.lean) | In `RamseyRelative.Completion80`, `completion` takes an arbitrary pair-witness incidence relation and a finite legal family containing the empty set and closed under single removals. It selects a legal set with private witnesses and no further legal addition in a survivor. `private_injective` separates the charges. `fourteen_cover` and `unprotected_cover` check the 15 and 18 arithmetic bounds from order and rectangle-row inequalities. |
| [Slots80.lean](Slots80.lean) | In `RamseyRelative.Slots80`, `cover_mass`, `volume_identity` and `cover_count` prove the Boolean covering estimate. List each distinct trace once, fixing the allowed bit opposite the selected endpoint and using `none` on an empty slot. |

The graph inputs to these statements, the structural and Ramsey arguments in [README](README.md), and the graph applications and examples in [Exchanges](Exchanges.md) are paper proofs. There is no new formalized unrestricted comparison or finite-order endpoint. No solver premise or negative search result is used.

## Finite controls

[check.py](check.py) constructs the specified spanning example for one and two slots. One enumeration builds forbidden masks from triples and enumerates all fixed-size combinations. A separate recursion uses common neighbours for each selected adjacent pair and tests every possible safe extension in increasing order. They agree on the complete over-cap families of the base, the marked erasure and the matching repair. The recursion also checks every binary orientation against the exact predicted survivor. These controls use Python 3.12 without external packages. The proof for arbitrary slot count is independent of both checks.

From the repository root with the above toolchain on PATH, run

~~~sh
p=RamseyRelative/Parallel/80-completion
bash "$p/replay.sh"
# Finite controls alone
python3 -B "$p/check.py"
~~~

The two output lines are

~~~text
k=1 n=17 C=11 witnesses=2 per_orientation=1 after_matching=0
k=2 n=25 C=16 witnesses=4 per_orientation=1 after_matching=0
~~~

## Git verification

The expected diff consists only of additions in this directory. Check the fetched tip, its single parent, the file list and the complete diff with

~~~sh
base=2769369847204c86047042aa5c5c99864268f210
branch=research/rr-80-completion
git fetch --no-tags origin "refs/heads/$branch"
tip=$(git rev-parse FETCH_HEAD)
git ls-remote origin "refs/heads/$branch"
git log --format='%H %P' "$base..$tip"
test "$(git rev-parse "$tip^")" = "$base"
git diff --check "$base" "$tip"
git diff --name-status "$base" "$tip"
git diff "$base" "$tip"
~~~
