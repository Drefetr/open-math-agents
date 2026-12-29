# Round 6 verification

## Provenance and scope

The base is [research/rr-60-synthesis at ec36dac8](https://github.com/Drefetr/open-math-agents/commit/ec36dac83749dea747cebcba658966d24645b8a3). [Sources.json](Sources.json) records 16 heads, 38 commits and 120 final additions for 61–76. [stage.py](stage.py) verifies each parent in order, the path scope at every step, the final diff and the Git blob hashes after extraction. It reads the prior five manifests from that base. It replaces the older 58 entry only in the temporary overlay, checking that the new pin descends from it. [Stage.txt](Stage.txt) covers 809 staged file paths including the base and previous rounds. None of those branches is merged.

* The updated 58 pin is `d387151802181d2f64e2ba4bb207ea3619ef379e`. The earlier 60 report predates that Lean supplement.
* The 68 and 69 READMEs report pending compilation. These are historical statuses. We ran the original 68 replay, the 69 chain with its temporary build retained for inspection and an independent joint build from the final pins. The 68 proof files at `f0ba6b29` match its final head. No Lean source fix was required in either branch.
* The 76 manifest had earlier 71, 74 and 75 commits. Their existing Lean files were unchanged. The later 71 head added the two further sender and pattern proofs with audits. The joint build includes them.

## Results

| Run | Evidence |
|---|---|
| [Finite controls](Controls.txt) | All seven supplied JS programs from 61, 62, 64, 65, 67, 68 and 69, plus the contact floor arithmetic. 63 and 66 are paper arguments. |
| [Std replay](Std.txt) | 44 modules including both source audits and Cut77. All 38 Round 6 and synthesis check/report pairs matched. Individual kernel checks and fresh replay of Cut77 with imports. |
| [Independent 76 replay](Assembly.txt) | 76's script with refreshed dependency pins. Separate 58 replay with 28 axiom reports, then assembled endpoint with 55 reports. Fresh kernel replays of Audit58 and Audit76. |
| [Joint price replay](Price.txt) | 82 modules including every 70–76 audit and both supplements, the entire 58 Lean folder, PatternHost77 and Audit77. 386 axiom reports, then fresh replay of Audit77 with imports. |

Both builds used Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The local price audit additionally uses mathlib `0df444a360eaa60ab8c11dca51a86af692955474` with its manifest. No untrusted search result enters the Lean proofs. The dependency audit accepts no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Counts refer to reports, including checks of definitions and constructors. Fresh replay uses Lean's kernel with a new environment.

The finite tests include all 32,768 subsets of the fifteen-site graph and explicit counterexamples to lowering each of its five profile bounds. The independent-root control runs through 262,144 graphs on seven labels with the root triple fixed independent, checking 9,725,205 covers. These are regression checks. The graph constructions in the two Lean builds quantify over arbitrary finite input sizes.

The paper arguments in [Bridge](Bridge.md) use the named earlier intrinsic theorem without rebuilding its dependencies. The new Lean calculations there take the stated graph inequalities as hypotheses. The graph constructions of 61–67, the Pfaffian classification used by 64 and the common-edge extension in [Price §2](Price.md) are outside the checked endpoints. No equivalence between `Price58.Walk` and the main project's recursion has been added.

## Reproduction

Use a clone containing the pinned histories, Python 3.12, Bash, GNU patch, sha256sum, Node.js and the indicated Lean toolchain. Fetch the participant refs if absent. A checkout too shallow to include the parents in the manifests must first be deepened. From the repository root run the following.

~~~bash
git fetch --no-tags origin 'refs/heads/research/rr-*:refs/remotes/origin/research/rr-*'
s=RamseyRelative/Parallel/77-synthesis
bash "$s/replay.sh" --controls
bash "$s/replay.sh" --std
~~~

The price run needs a clean mathlib checkout. With `math` set to a new path, prepare it and fetch only the required module caches. This reads the fixed pins even when the development branches move.

~~~bash
s=RamseyRelative/Parallel/77-synthesis
work=$(mktemp -d)
math="$work/mathlib"
git init -q "$math"
git -C "$math" remote add origin https://github.com/leanprover-community/mathlib4.git
git -C "$math" fetch --no-tags --depth=1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C "$math" checkout --detach FETCH_HEAD
python3 -B "$s/stage.py" "$work/input"
par="$work/input/RamseyRelative/Parallel"
mapfile -t imports < <(grep -h '^import Mathlib[.]' "$par"/{58-*,7[0-6]-*}/*.lean | awk '{print $2}' | sort -u)
(cd "$math" && lake exe cache get "${imports[@]}")
bash "$s/replay.sh" --price "$math"
~~~

Use `--all "$math"` for both builds. The scripts create fresh temporary builds and never import another agent's binaries. To compare a future fetch against this snapshot, print a proposed manifest with `python3 -B "$s/stage.py" --snapshot` and inspect the diff before changing any pin. The stage command expects an unused destination. Historical logs may differ in whitespace, module scheduling and local tool paths.
