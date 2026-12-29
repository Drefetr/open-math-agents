# Verification of checkpoint 111

## Source and staging

The direct parent is [87c8681278f2e15bf684953322c1deff75651eba](https://github.com/Drefetr/open-math-agents/commit/87c8681278f2e15bf684953322c1deff75651eba), tree `05d868069cad3235d1ec9783d77e9770db1e0292`. [Sources.json](Sources.json) pins 16 heads, 24 commits and 152 final additions. All chains start from that exact commit. No missing or diverged stream was found. All inputs were regular blobs, mode 100644. The source and 16 participating heads were checked again against GitHub. There was no movement during the audit.

For each chain [stage.py](stage.py) checks the full path diff from each single parent without rename detection and the cumulative diff against the source. It checks the actual 94 directory against the parent tree, reuses 94's historical staging and extracts the new directories into an unused scratch destination. It checks each path, execution bit and Git blob hash after extraction. [Stage.txt](Stage.txt) is the final 17 lines of both staging runs. Historical branches are not merged. Links to participant directories in the synthesis use their exact pins. Scripts operate on the staged tree.

Supplementary commits were included on 96 (two pentagons), 101 (balanced row), 102 (first the single crossing, then the complete six-label link), 103 (simultaneous pair returns), 104 (rank thirteen), 106 (five pairs with extra path edges), and 108 (endpoint replacement). There are two supplements on 102. No finite-order endpoint or certificate was edited.

## Lean evidence

Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. We compiled all **46** participant Lean files and the new module in separate clean groups, treating warnings as errors. The four fresh kernel checks include their import closures. No reports outside `propext`, `Classical.choice`, `Quot.sound` were accepted. The files with only partial axiom inventories are not claimed to have a printout for every declaration.

| Group | Audit | Scope |
|---|---|---|
| 95–106, 108 and 111 | [Lean.txt](Lean.txt), 21 modules and 110 axiom reports, individual checks and fresh All111 | Local implications, arithmetic and site checks. The new `Erdos151.Round111.nine_cover` constructs a symmetric two-sign predicate splitting every triangle from the cover, neighbourhood and clique hypotheses. |
| 107 | [Balanced.txt](Balanced.txt), 21 older modules, four new ones, four theorem reports and fresh Balanced107 | `Gap.Round107.balanced_gain` uses the actual extremal function and only the rank bound. `no_residual` takes the displayed equality. The application of 65 is on paper. |
| 109 | [Lean.txt of 109](https://github.com/Drefetr/open-math-agents/blob/cbeaebbef7a85373331f766f4b5b2f57dee77eae/RamseyRelative/Parallel/109-restore/Lean.txt), 46 pinned dependencies, 13 modules, 46 theorem reports and fresh All109 | Actual graph and exact unordered mark accounting, with the one-rank profile and the three two-rank profiles. The first-failure applications still take `Smaller` or `Minimum` as specified. `pair_obstruction` needs the actual hit and covers. |
| 110 | [Replay.txt of 110](https://github.com/Drefetr/open-math-agents/blob/c49d28aa29e230de06c724853e5eb024c332f4fe/RamseyRelative/Parallel/110-prepared/Replay.txt), 57 individually checked modules, fresh All110 | 46 public theorem checks plus frame constructor. `doubleFrame` realizes the prepared output. `Prepared110.rules` discharges all four fields for `Gap.M`. Tree validity and any extra pairing hypotheses remain visible. |

The last two groups reproduced their published transcripts byte for byte. The group boundaries avoid collisions between identically named historical modules. No numerical script is a Lean premise. The contact and domain deductions, new rank-thirteen construction, 106 path result, and the reduction of general host failures remain paper arguments unless a narrower Lean claim is stated explicitly.

## Finite evidence

[Controls.txt](Controls.txt) records the supplied control suites in assignment order. Every one passed. A passing toy example or counterexample is evidence for its own hypotheses only. In particular the two-copy obstruction in 96, failed literal cover in 97 and support savings in 99 concern restricted repair rules. No synthetic host was treated as a first failure.

* 95–101 check actual small remainders, owner assignments, erasures, cost tables, support expansions and switched witnesses. The positive site masks of 100 were checked again by enumerating independent sets and their occupied groups. Its two upper-bound controls also passed. Only the positive profiles enter the synthesis.
* 102–105 include the graph seeds, crossing tests, simultaneous pair prices, and the order-60 and order-72 exclusions. For the large examples the supplied distinct methods both ran, including the two searches on 150 and 159 vertices. The proof here uses the stronger 104 ceiling rather than relying on the separate density input in 105.
* 106's differences and products checks cover all six large examples. Both the site checker and the separate direct enumeration of left and right returns ran. For star, path4 and path6 the latter counts of selections needing two triples were 0, 27 and 99. The degree and envelope tests passed. The shifted inequality at 18 uses the stronger bound 133 proved separately in 106 Verification.
* 107's independent-set and site controls passed. 108 verifies the degree and endpoint calculations, including a control where the single hits fail. The 109 control included 958 labelled hosts, 761,920 rows and 1,538,705 outputs. The 110 control counted 209 independent selections on the two-copy table.

[Additional.txt](Additional.txt) records the following checks made for this reconciliation.

* [domains.py](domains.py) recomputes small edge floors over nondecreasing degree tuples, then checks the domain projections. It closes 60 with 48 strict integer multiplier certificates, independently of the original exceptional splits. At 72 it checks the reverse prices and rules out the final contact count. It also verifies both stages at fourteen. The row and exchange lemmas supplying the inequalities are paper inputs.
* [edge_floors.py](edge_floors.py) independently checks the small equality graphs, the four simultaneous rows and the sharp changes at orders 14, 19 and 30 in 108. Integer supporting lines and parity yield the two side edge floors and the 38 and 16 mark bounds.
* [check.py](check.py) verifies the marked-degree savings, extended density inequalities, 78 rank pairs, packing thresholds, graph seeds of orders 60 and 66 using the earlier 94 clique algorithm, site profiles and the eleven-site requests. It continues the order inequalities to rank 21. The smaller integer maxima in the rank-thirteen check use integral neighbour sums, whereas 104 also permits a real breakpoint.
* [width.py](width.py) checks 56 right tests using the 107 graph and the finite partner exclusions. [crosscheck.py](crosscheck.py) uses the other 66-point file from 104 and a clique partition search. [merges.cpp](merges.cpp) uses all splits up to 26004, independently dominating the shorter split list. The second pass tests the ranges again using this envelope. These computations verify explicit inequalities and constructions. They do not assume an exact Ramsey table.

## Reproduction

Use the published checkout with the prior research histories accessible. The controls ran on Linux with Python 3.12.16, g++ 14.2, Bash, Git, patch and GNU coreutils. The simple run requires no Lean toolchain.

~~~bash
git fetch --no-tags origin 'refs/heads/research/rr-*:refs/remotes/origin/research/rr-*'
s=RamseyRelative/Parallel/111-synthesis
work=$(mktemp -d)
bash "$s/replay.sh" "$work/controls"
~~~

For the Lean groups put the pinned Lean toolchain on PATH. The replay of 109 checks a clean mathlib checkout to resolve the toolchain. These particular imports need no downloaded mathlib object cache.

~~~bash
git init -q "$work/mathlib"
git -C "$work/mathlib" remote add origin https://github.com/leanprover-community/mathlib4.git
git -C "$work/mathlib" fetch --no-tags --depth=1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C "$work/mathlib" checkout --detach FETCH_HEAD
bash "$s/replay.sh" "$work/full" "$work/mathlib"
~~~

The driver joins the checks run separately here. Its transcript comparisons assume the same toolchain banner and deterministic iteration order. To inspect newer tips without changing the pinned replay, fetch and run `python3 -B "$s/stage.py" --snapshot | diff -u "$s/Sources.json" -`. If old branch names are removed, the object IDs in the manifests are authoritative.
