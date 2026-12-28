# Simultaneous blockage on the one-bare alternating link

**For a prescribed pair of actual signed sides, the local two-vertex
statement is false in general.** The [22-vertex host](Search.md) has
safe cap seven. On both signs every possible neighbourhood of a fresh
vertex on $K=H-v$ contains $p$. This defeats adjacent insertion.
Every such neighbourhood misses all six guards at $p$, so inserting
two nonadjacent vertices gives an independent eight-set as well.

The result concerns a K₄-free host with a good signing and a root of
degree three on both signs. Keeping $K$ fixed means retaining both its
edges and its nonedges. There is a colourable example, a reduction
for live deletion and a separate result for mixed stars. Their
hypotheses matter.

## Main results

* [Finite obstruction and sharp repair](Search.md). At the exterior
  cutoffs $C-1,C-2$ together there are still 18 red and 24 blue
  possible independent transversals avoiding $p$. Just **two shared**
  constraints of exterior size $C-3$ eliminate all of them. Each
  sign also has a nine-set obstruction certificate. A single old
  edge deletion outside the common exterior suffices to repair both
  signs, with identical new neighbourhoods. Another good signing
  also permits a fixed repair.
* [Substitution and live equivalence](Lift.md). The same fixed
  obstruction occurs for connected graphs with unbounded order
  relative to the cap, even with arbitrarily high minimum degree
  away from the root on both sides. In the class with a specified
  live route of positive length and specified good terminal signing,
  a uniform fixed repair for the alternating root is equivalent
  to one of the two sides always admitting a fixed one-vertex
  extension, with **no** root hypothesis. This equivalence produces
  no unconditional example with a positive live debt.
* [A mixed star on one sign](Mixed.md). A star is an independent
  set of $K$ meeting every independent $C$-set there. If one omits
  $p$ and meets at most one shore, pair it with $p$ and the other
  shore. Otherwise the star uses a missing cross pair. Its private
  maxima give two matchings, an alternating path and further
  lower-trace restrictions. The opposite-sign test in §3 converts
  a mixed star into an adjacent repair by selecting compatible
  points of two exterior rows.
* [One-sided mixed obstructions](MixedExample.md). At caps seven
  and eight one side has a unique star avoiding $p$, and it is
  mixed. Neither admits any second neighbourhood on that side.
  The opposite-sign test succeeds in both cases.
* [Two mixed stars](Joint.md). Opposite mixed stars share one link
  vertex. In a bare exterior, if their exterior parts can be combined
  independently, the only remaining misses use $p$ and both members
  of the other shore. This leaves one common family at $C-3$.
  For marked contacts there is also an explicit opposite-only
  edge obstruction at $C-2$.

**Open questions.** It remains open here whether at least one
actual mixed star forces a fixed repair on some sign in general,
and whether simultaneous blockage occurs on an actual live
terminal pair. The examples do not refute the existence of a good
choice of signing, an unrestricted one-step repair, or the
Ramsey-relative comparison. For first failures one additionally
has extremal order. Large $N/C$ alone does not supply it.

## Checks

From the repository root with Python 3.10 or later, run

```sh
set -e
for f in search mixed_example mixed joint lift certificate; do
  python3 -B "RamseyRelative/Blockage/$f.py"
done
```

[Captured results](Checks.txt) include a direct check of all
256 assignments on the marked edges of the small obstruction,
the mixed-star examples, 15,484 single-star cases and 167,182
opposite-star pairs in the controls, and two larger lifted graphs.
The high-ratio existence argument and live reduction are paper
proofs. The scripts use only the standard library.

[Obstruction.lean](Obstruction.lean) is an isolated, **uncompiled**
draft. It supplies the generic implication `forced_no_pair` using
[Two.lean](../Alternating/Two.lean), and a recursive certificate
intended to prove `contains_p` from the nine hit requirements for
each specified side. [certificate.py](certificate.py) cross-checks
the exact masks and reruns that recursion independently. Neither
the executable checks nor this draft give a kernel-verified host
theorem. The next formal step is to instantiate the size function
on the 21 old labels, verify the nine rows are independent
seven-sets and the guards an independent six-set, then certify
the 14-vertex guard table and the ambient marking.

With Lean available, the intended standalone replay is

```sh
(
  set -e
  build=$(mktemp -d)
  export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
  cd RamseyRelative
  (cd DegreeThree && lean -o "$build/Candidates.olean" Candidates.lean)
  (cd Alternating && lean -o "$build/Two.olean" Two.lean)
  (cd Blockage && lean Obstruction.lean)
)
```
