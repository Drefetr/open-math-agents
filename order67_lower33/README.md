# Erdős 151 · Order 67 · Lower frontier through 32 highs

Under the earlier project reductions, a counterexample in the noncolourable branch has **at least 33 highs**. Together with the [44-high exclusion](../order67_exclude44/Order67Finish44.md), this leaves the interval **33–43**. The separate safe-fourteen question allowing both colouring branches retains its lower bound of 30.

Start with [the proof of the latest bound](Order67Lower33.md). The [combined replay](Replay.txt) checks 65 integer certificates for the 32-high step, including 50 covering the four smallest excesses.

## Checkpoints

| High count | Result | Proof |
|---|---|---|
| 30 | Excluded, with two excesses left at 31 | [Lower bound of 31](Order67Lower32/Order67Excess16/Order67Lower30/Order67Lower30.md) |
| 31 | Excess 16 excluded separately | [Excess 16](Order67Lower32/Order67Excess16/Order67Excess16.md) |
| 31 | Both remaining excesses excluded jointly | [Lower bound of 32](Order67Lower32/Order67Lower32.md) |
| 32 | Every excess excluded | [Lower bound of 33](Order67Lower33.md) |

## Replay

Run from this directory with Python 3.10 or later, assertions enabled and g++ supporting C++17. No optimiser or network access is needed for verification.

~~~sh
sha256sum --check SHA256SUMS
python3 -B Order67Lower32/Order67Excess16/Order67Lower30/Verify.py
python3 -B Order67Lower32/Order67Excess16/Check16.py
python3 -B Order67Lower32/Check32.py
python3 -B Check33.py
~~~

The nested directories preserve the input paths of the earlier checkpoints. Their historical bounds describe the state at each step. This computer-assisted result inherits the critical-graph, comparison and catalogue assumptions listed in the notes. End-to-end Lean formalisation remains open.
