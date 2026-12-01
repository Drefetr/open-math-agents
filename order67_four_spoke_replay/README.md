# Four-spoke grade-eleven replay

This package checks the finite arguments for order 67 with fourteen high vertices, ordinary independence twelve or thirteen, maximum bare degree eleven, and a marked vertex $p$ of bare degree eleven with four low bare neighbors. The [written proof](../Erdos%20151%20Order%2067%20Proof.md#four-low-neighbors-at-degree-eleven-and-independence-twelve-or-thirteen) gives the hypotheses, the reduction to these finite cases, and the analytic exclusions.

Run the full replay from the repository root.

```text
python order67_four_spoke_replay/replay.py
```

The verified toolchain is Python 3.13.4, Node.js 22.17.0 and Rust 1.98.1 with the `wasm32-wasip1` target installed through `rustup`. The replay builds the Rust modules with `rustc +1.98.1` and uses the Python and Node.js standard libraries. On Windows, `py` can select the installed Python.

The driver creates a temporary build directory. To retain generated inputs, compiled modules, and census output, pass `--build-dir BUILD_DIRECTORY` with a directory outside the checkout. Each run creates a fresh subdirectory. To check one phase, pass `x`, `old-v`, `twelve`, or `eleven` as the first argument.

```text
python order67_four_spoke_replay/replay.py twelve --build-dir BUILD_DIRECTORY
```

| Phase | Assertions |
| --- | --- |
| `x` | The two existing checks for eight-spoke degree-ten highs $X$ examine 464 and 516 high graphs, respectively, and exclude all their candidates. |
| `old-v` | The old eight-spoke degree-nine checks reproduce four exact labels for twelves that retain $p$. The other old-$V$ modes have zero survivors. The conditional root-thirteen check also has zero survivors. |
| `twelve` | The three root-twelve swap scopes generate 71,253, 1,327,105, and 59,631 high projections. The middle scope leaves 151 labels after the high screen and 114 after refinement. All 114 integer certificates verify. |
| `eleven` | The census for the local bare eleven generates 25,562 graphs with an old $T$ and 2,992,951 without one. The first case has zero survivors. The second leaves 14 labels and five after refinement, all excluded by integer certificates with right-hand sides $(-3,-3,-4,-1,-1)$. |

`old_v_twelve_keep.json` records the four marked high graphs by adjacency masks and low bare degrees. The driver regenerates the records and checks equality. Each root certificate checker regenerates its inequalities from the refined high labels, then checks the saved positive integer weights column by column and verifies the negative right-hand side. The driver also checks the hashes of the generated binary enumerations, refined certificate inputs and saved weight files.
