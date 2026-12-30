# Provenance and replay

## Source boundary

The isolated branch starts at `6c673c32fa0c636a110600bbd9a2e112e86d5bea`, tree `c38886ba1f09be7e3548ca10433c69ad3e33b164`. Git transport returned HTTP 429. GitHub branch discovery and the public Git refs API identified the named heads. Local object stores supplied the histories at those exact IDs. The source and inputs matched on refresh. There was no pre-existing 128 branch, missing stream, conflicting path, out-of-directory commit or observed movement. No input was merged.

[Sources.json](Sources.json) contains each parent, raw per-commit diff (old and new modes, object IDs, status and path), final modes and blob IDs. There are 16 initial and 64 supplementary commits. Of 114 additions, 113 are mode 100644 and 126's replay.sh is 100755. [stage.py](stage.py) checks the whole chain from the common base and the cumulative addition set. It extracts original bytes with git cat-file into a new directory, including JointRepair and checkpoint 111 at the base. On Windows the Git modes are checked but POSIX execute bits cannot be verified on disk. The previous checkpoint is a provenance and paper dependency. Its entire earlier computational history was not rebuilt.

The older sources used for the comparison are pinned in [111 Sources](../111-synthesis/Sources.json). They include 99 README, 103 Pairs and Matching, 104 README, 107 README and Reuse, 108 README and Endpoints, and 110 README. These files were checked against their recorded blob IDs. The Lean dependency [Return](https://github.com/Drefetr/open-math-agents/blob/c916d9f8913a85ffe64ab36710e451eb3e782f6a/RamseyRelative/Parallel/78-return/Return.lean) is in [94 Sources](../94-synthesis/Sources.json), blob `b817a27b5da54e273317c2c0f91fa583402a08b6`. The replay verifies its SHA-256 independently.

## Reproduce

Use Git, Python 3.13 and Lean 4.33.1 with leanchecker on PATH. The shell example assumes a fresh checkout with the synthesis present. If refs have moved, obtain the exact objects listed in Sources from a retained clone. A branch name never overrides a pin.

~~~bash
set -eu
s=RamseyRelative/Parallel/128-synthesis
w=$(mktemp -d)
git fetch --no-tags origin 'refs/heads/research/rr-1*:refs/remotes/origin/research/rr-1*' refs/heads/research/rr-joint-repair
python3 -B "$s/stage.py" "$w/input"
curl -fsSL https://raw.githubusercontent.com/Drefetr/open-math-agents/c916d9f8913a85ffe64ab36710e451eb3e782f6a/RamseyRelative/Parallel/78-return/Return.lean -o "$w/Return.lean"
python3 -B "$s/replay.py" "$w/input" "$w/Return.lean" "$w/full"
~~~

For Python alone substitute `controls-only` for the Return argument and give a new output directory. To inspect freshly fetched heads without updating the pins use `python3 -B "$s/stage.py" --snapshot | diff -u "$s/Sources.json" -`. The snapshot recomputes histories from remote-tracking refs. Check the source separately with `git ls-remote origin refs/heads/research/rr-joint-repair`.

## Evidence

[Controls.txt](Controls.txt) records 60 script invocations in numerical order, including eight base scripts, 52 submitted scripts and helper modules that emit no text. All exited successfully with assertions enabled. A second run matched the transcript and the Python suffix of JointRepair/Checks.txt. The controls are specific calculations, not exhaustive checks of all host graphs. Stream 124 is a paper argument.

* The linked control at 21 has order 101 and input cap 51. The three old profiles give 52,52,52. The hub repair gives 51 and reduces marks from 619 to 311. There are 45 traces. Streams 116 and 117 obtain order 88 and cap 48 by different constructions. Stream 118 checks both blocked arms on all eight cuts in its separate three-shared example, then all six site selections after the replacement.
* In 119 the linked control has coverage 13 of 13, candidate size and rank 25, and rank 17 on the 23-point remainder by the block calculation. The required deficit is 47−17−25 = 5 with zero uncovered points. In 120 the two restricted domains lose zero and one marks respectively, neither inside D. The simultaneous erasure removes fourteen edges and blocks fourteen triangles. These tests explain why the local host cannot witness the remaining implication.
* The 113 order-863 control gives 296,297,296 and minimum six optional labels. The 114 saturation check counts 9,796 tests and 552 blocked. In 115 the fourth-label example at 308 has 2,151 marks before and after two copies. In 122 Rise reaches 144 from 143 under independent rows. Blocker at 201 reaches at least 91 from 90 under adjacent disjointness, then returns to 90 with the shared contact.
* The 121 tables have 366 independent lists and 30 tight hit patterns, with eighteen-site maxima 3,4,4,5,4,5,5,6. The two 123 controls verify the double and larger site tables. The 125 tables and singleton exception are reproduced. The implications attaching these tables to arbitrary hosts remain paper arguments.

[Lean.txt](Lean.txt) records 150 axiom reports from 24 compiled modules including the import-only Audit128. The fresh build used Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with warnings as errors. Comparing overlapping groups separately gives 37 reports for JointRepair, 37 for 126 and 113 for 127, exactly matching the pinned logs after joining wrapped axiom lists. Shared imports count once in Lean.txt. Only propext, Classical.choice and Quot.sound occurred. These are the submitted print inventories plus three new reports. They do not enumerate every definition.

The driver combines the checks run in stages here. Fresh kernel targets are Twenty, Guard, both modules of 126, all twelve modules of 127, Bridge128 and Audit128. The last checks the joint import surface. The comparison variables in Lean are explicit assumptions. In 127, Mixed.Failure requires order inequalities with offsets 14 and 19 at drops three and four, and minimum directed marks over all competing domains. Each unordered mark has two directions. Mixed.Input supplies actual minimum rows, not just three integers. In 128 only the drop-three comparison for the output type is needed, with the orientation, witnesses and union bound supplied. Neither proof establishes a matching in an arbitrary failure or discharges all of 121. The new extension of the singleton argument in Bridge is a paper proof.
