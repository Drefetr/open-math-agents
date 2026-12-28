# Replacing the alternating root after boundary edits

[Deletion.md](Deletion.md) answers the one-deletion question for
prescribed signs. There is a **42-vertex K₄-free host of safe cap 12**
where **every subset of boundary-edge deletions fails on both signs**.
The entire common exterior stays fixed. The two new vertices can have
arbitrary neighbourhoods and may or may not be joined. One old link
**addition** works on either sign of the same graph.

The main tool is a smaller necessary extension at cap $C-1$. If the
bare neighbour $p$ has $C-1$ neighbours after removing $v$, restrict
to the original labels outside its closed neighbourhood. Either a
new vertex avoiding $p$ or a guard released from $p$ must supply an
independent transversal there. The example rules this out by using
the weakest individually necessary edge constraints together with
the original maximum sets. The final tests have exterior size $C-3$.

* [Deletion §§1–4](Deletion.md) give the exact smaller cost, the product
  lemma, graph tables and finite certificate.
* [One link addition](Deletion.md#5-one-addition-can-do-what-all-deletions-could-not)
  always suffices on a sign where both missing pairs have disjoint
  exterior rows. This covers bare link contacts. There is a further
  sufficient test for an addition accompanied by row trimming.
* [The transfer](Deletion.md#6-what-transfers-to-live-deletion)
  gives high-degree examples and the equivalence for specified
  positive live routes. The 42-vertex host is colourable. A universal
  assertion restricted to positive live debt remains open, as does
  the unrestricted Ramsey-relative comparison.
* [Structure.md](Structure.md) computes the exact cost at $p$ alone
  under the forced-neighbour hypothesis and distinguishes which
  guard substitutions allow a repair.
* [Mixed.md](Mixed.md) proves a one-guard test with a mixed star.
  Its failure requires a contact path, an opposite triangle or a
  two-component exchange. It repairs the previously blocked signs
  of both small mixed examples.
* [Bare.md](Bare.md) separates edits at $p$ from edits at the link.
  At cap eight a repair can require a deletion at $p$ and nonadjacent
  new vertices.

## Checks and formal status

From the repository root with Python 3.10 or later, run

```sh
set -e
for f in resistant bare structure mixed; do
  python3 -B "RamseyRelative/Rewire/$f.py"
done
```

[Checks.txt](Checks.txt) records the output. The main replay
[resistant.py](resistant.py) is self-contained. The other scripts
use earlier research controls. All use the standard library.

[Protected.lean](Protected.lean) is an isolated **uncompiled draft**.
It states and proves the intended generic reductions
`smaller` (from `FitsTwo` to a smaller `Capped` graph and a
`Candidate`) and `no_intermediate` (from relaxed independence
and original hitting tests to exclusion on every intermediate
graph). They use [Two.lean](../Alternating/Two.lean) and
[Candidates.lean](../DegreeThree/Candidates.lean). The Python checks
do not amount to a Lean verification. No verified import was changed.

With Lean available the intended replay is

```sh
(
  set -e
  build=$(mktemp -d)
  export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
  cd RamseyRelative
  (cd DegreeThree && lean -o "$build/Candidates.olean" Candidates.lean)
  (cd Alternating && lean -o "$build/Two.olean" Two.lean)
  (cd Rewire && lean Protected.lean)
)
```

For the finite instantiation, use the count of a predicate on
`Fin 42` and restrict to the labelled sets of §3. Prove
`core_relaxed : ∀ X, Independent relaxed X → ¬ Hits original m 7 core X`
with an explicit core restriction on $X$, using the rejection
recursion of [Obstruction.lean](../Blockage/Obstruction.lean)
with a sentinel outside the core. Check original sevens and the
eight-set witnesses separately. Lift with a disjoint-union lemma
for four edges and use `no_intermediate` and `smaller`. The remaining
host obligations are the marked edge list, the good signing and
the six-row guard calculation of §3.
