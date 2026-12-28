# The private maximum and a four-cycle extension

**A single outside transversal now suffices.** This resolves the
unique case left by [Shared](../Shared/README.md). The full
alternating-root problem remains open when there is no such
transversal in either orientation of either sign.

Fix the one-bare alternating root, the two signed graphs of order
$N$, the common $N-6$ exterior labels $P$ and the original safe cap
$C=b+1$ with $b\ge3$. Choose a sign and let $J$ be its exterior
graph. A top is an independent $b$-set in $J$. All results preserve
the chosen induced graph on $P$. The other sign supplies information,
and need not have the same exterior edges. No arbitrary change to
the boundary is assumed to preserve safety.

## Main results

* [Pivot](Pivot.md) proves the single-transversal theorem. Given
  the two rows of one shore, an independent set outside both
  meeting every top is enough. A path and a four-cycle give a
  repair using the private tops through just one point. The
  matched rows of the other shore supply the extra hits. The
  old three-vertex path handles the common-row exception.
  One endpoint can now drop its near requirement in the diagonal
  partition test. A failure forces top-supported alternating walks
  at **all eight** directed endpoints.
* [Four](Four.md) gives a separate extension theorem. For $b\ge3$
  every triangle-free graph of independence number at most $b$
  with a vertex of degree at most six can gain **four** vertices
  at cap $b+1$, preserving every old adjacency and nonadjacency.
  Any graph blocking the four-cycle method must contain an
  induced cube minus a vertex at every choice of three spokes.
  The antichain argument and degree-six case are proved on paper.
* [Core](Core.md) shows that a disconnected signed exterior always
  pays in this setting, with a separate example explaining the use
  of three independent sites instead of a path.
* [Seven](Seven.md) gives an exact three-rank test for one
  seven-site graph. It can work even when there is **no**
  cap-$b$ extension by three sites of any shape. Its single-centre
  specialization uses the opposite-colour triangle witnesses
  as a row and handles the $C-3$ condition by one closed neighbourhood.
* [Middle](Middle.md) proves at least five marked exterior contacts
  at every link vertex in a failure, at least two of each colour.
  The four-contact step uses a short finite enumeration followed by
  the pivot. It also gives an abstract example with a unique outside
  row where no old middle-row solution exists. Both pivots work there.
* [Centres](Centres.md) couples the two signs when the common
  contacts have equal spoke colours. With singleton host
  intersections, on one sign every near trace hits the reduced
  support at least twice and every top at least three times.
  Independent $C-3$ traces missing that support are then maximal
  in the entire exterior.

## Residual question

A counterexample to arbitrary repair would require two connected
exteriors. On each sign and for **each** anchor shore, every
independent subset outside the two rows would have to miss a top.
The same holds after an admissible one-row change as specified in
Pivot §3. Finding just one such transversal is a sufficient route.
Failure to find one does not exclude direct seven-site repairs.

The remaining comparison asks for an unconditional repair or an
actual simultaneous obstruction to all choices of seven sites.
The controls separating the intermediate methods are abstract
where indicated. None disproves the Ramsey-relative comparison.
A one-root repair by itself does not provide a new signing for
the next deletion in a long series. No finite-cap endpoint or
statement about hosts containing a K₄ is changed.

## Reproduction

All controls use Python 3.10+ and the standard library. From the
repository root compare the following with [Checks.txt](Checks.txt).

```sh
for script in pivot seven four core middle centres; do
  python3 -B "RamseyRelative/Private/$script.py" || exit 1
done
```

The [pivot check](pivot.py) takes every labelled triangle-free
exterior on three through five vertices of independence number
$b\ge3$, all ordered anchors, outside transversals, pivot points
and inclusion-minimal supports for their private top families.
It checks 41,470 outputs directly, including 6,964 with a unique
outside row. It verifies the disjoint transversals in the core
and the final independence bound. Supports need not hit unrelated
tops. The other controls and their quantifiers are described in
the corresponding notes.

## Lean scope

[Pivot.lean](Pivot.lean) is an isolated **uncompiled** draft over
the existing predicate interface, with no endpoint imports changed.
Its parameter $b+1$ corresponds to the exterior cap $b$ in the
notes. The theorem `pivot_bound` takes an independent exterior
trace and seven natural occupation indicators subject to the
nine edge inequalities and row avoidance conditions. It derives
the enlarged cap using `first_pair` and `second_pair`.
The draft addresses the independence bound. Graph assembly,
triangle-freeness, the host specialization and the low-degree
classification still need formalisation. No Lean executable was
available for replay.

```sh
(
  set -e
  build=$(mktemp -d)
  (cd RamseyRelative/DegreeThree && lean -o "$build/Candidates.olean" Candidates.lean)
  cd RamseyRelative/Private
  LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}" lean Pivot.lean
)
```
