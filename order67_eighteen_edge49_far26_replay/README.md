# Order-18 cuts with a 26-edge exterior

The replay rules out the 26-edge exterior at a selected degree-five vertex of a 49-edge graph on 18 vertices with no four-clique and no independent five-set. The checked graph reduction labels the exterior from the exact eight-element atlas and reduces the five-vertex neighborhood and crossing widths to 35 representatives. For each of the 280 pairs, a feasible crossing would solve the selected-row constraints. Lean checks the domains, lookup tables, and contradictions. [Graph reduction](../Order67FourFiveEighteenEdge49Far26Physical.lean) · [Width representatives](../Order67FourFiveEighteenEdge49Far26Orbits.lean) · [Case checker](../Order67FourFiveEighteenEdge49Far26CaseCheck.lean)

The manifest pins Lean 4.33.1, Mathlib, the Formal Conjectures revision, the normalized generator SHA-256, each group fingerprint, and the hash of every archived file. `cases/selected-rows.json` records the selected rows and checker choice for every computed case. Each group's ordered `manifest.json` lists its Lean modules. The archived sources include the adaptive subdivisions used to keep the largest checks within memory. [Manifest](manifest.json) · [Generator](../Order67FourFiveEighteenEdge49Far26Replay.py)

## Replay

From the repository root, verify the archive and optionally extract it to a new directory.

```text
python -B order67_eighteen_edge49_far26_replay/verify.py --extract far26-replay
```

Build the repository imports with the pinned toolchain, including `Order67FourFiveEighteenEdge49Far26Physical.lean`. Compile each group in the order given by its manifest, using `lean -j1 -M4000 -o` with the group output directory and the built imports on `LEAN_PATH`. Each group can be replayed independently. The generator's Windows runner implements this sequence for an extracted group with `--build-dir far26-replay/group00 --core 0`, using the repository's installed official toolchain and persisting the completed module list.

Add all eight group output directories and the assembly output directory to `LEAN_PATH`, then compile `assembly/Far26Coverage.lean`. The final theorem imports this coverage proof, the separate 27-edge exterior exclusion, the graph-level closure and the 50-edge construction. [27-edge exclusion](../Order67FourFiveEighteenEdge49Far27Verified.lean) · [Graph-level closure](../Order67FourFiveEighteenEdge49Closure.lean) · [Exact minimum](../Order67FourFiveEighteenExactMinimum.lean)

The compiled theorem `four_five_eighteen_exact_minimum` uses only `propext`, `Classical.choice`, and `Quot.sound`.
