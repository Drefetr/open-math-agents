# Two sites at cap C − 3

[Guard §2](../../JointRepair/Guard.md) supplies the application. The importable module is `TwoReturn`, namespace `Erdos151.TwoReturn`. Source branch `research/rr-joint-repair` was refreshed at `6c673c32fa0c636a110600bbd9a2e112e86d5bea`. The assignment starts at that commit.

## Statement and adapter

Use `Return78.Graph`, `SafeIn`, `MarkedIn` and `JointRepair.NoFour`. A graph on a domain means the induced graph on that predicate. Give a duplicate-free list enumerating exactly D and an ambient cap C on every duplicate-free safe list. For the two choices of arm, fill `Roots` in field order with (y,l,v,w,u,y) or (y,l,v,w,x,l). Only the chosen arm occurs. The following are the full graph inputs.

* `Ordinary` requires ambient K₄ exclusion and a distinct safe list y,l,v,w,r outside D. Each of the first four has only ambient-marked spokes into D and makes no triangle with two D vertices. A triangle of two of those four with z in D must involve w and have z in H. A triangle of r and one of the four with z in D requires that other root to be c. Thus the usual restriction to the vw crossing suffices. The base assumptions concern all D edges, including unsupported ones.
* H consists of D tips of vw. `vertex` is D ∩ N(r), L is adjacency with both endpoints there, and M is L with a common neighbour in D. F consists of link vertices that are tips of rc or have a bare r-spoke in the ambient graph. `Row` requires U inside `vertex`, every F point in U with no L-neighbour in U, and an endpoint with that same isolation property on each M-edge not wholly in U. An external interface using different predicates can rewrite by pointwise equivalence (funext and propext). No bipartition, independent U, disjointness from H or closure execution is required.

`two_site_return` enumerates the domain by the old list followed by false and true, proves order |D| + 2 and K₄ exclusion, and gives |s| + 3 ≤ C for **every** duplicate-free list s safe with marks recomputed on that domain. `split` handles any interleaving. The local `Enum` and `Cap` have the same bodies as the corresponding SixCycle predicates. No choice of a maximum is needed.

## Proof in TwoReturn.lean

1. Use `JointRepair.output` with edgeless Bool and rows H, U. Mapping the sites to v, r preserves each edge and hence excludes K₄. H is independent by the ambient four-vertex test on v,w and two tips.
2. A selected old edge has a D witness or both ends in U. The H witness is impossible. In the second case r witnesses the ambient mark, whether or not a D witness survives. Old triangles remain triangles. This proves `ambient`.
3. A selected site excludes each of its isolated contacts since the spoke would be bare. A site witness for that spoke is impossible even on the overlap. Thus false excludes H and true excludes F. With true selected, a selected link edge cannot lie wholly in U by triangle exclusion. Its D witness now follows from step 2. The M test excludes an endpoint. Together with F this proves all three clauses of `single_root` (marked spokes, no one-root triangle, no crossing).
4. `putBack` applies `JointRepair.restore` on the full ambient domain with forbidden predicate outside the selected old set. The ordinary tests and step 3 discharge its obligations. `four_cases` counts the appended sublist using distinctness and externality.

| Sites selected | Returned roots |
| --- | --- |
| neither | y,l,v |
| false | y,l,v,w |
| true | y,l,v,r |
| both | y,l,v,w,r |

`boundary` separately takes only the order comparison for graphs on predicate domains of the output type at cap C − 3. For any supplied Ramsey function ram, |D| ≥ ram(C − 3) − 1 gives a contradiction, in particular at equality. The natural-number proof also covers zero. No mark-minimality or fixed-order computation enters.

## Scope and replay

The first remaining obstruction is obtaining a row on at least one arm. This transfer neither proves the ordinary conditions from the price rows nor constructs U. The closure and alternating paths in Guard are outside the theorem. There are no experimental exclusions or conjectures used here.

Run `bash replay.sh` with Lean 4.33.1 and leanchecker on PATH. An optional argument names a local Return.lean. The script verifies the SHA-256 from JointRepair/replay.sh for commit `c916d9f8913a85ffe64ab36710e451eb3e782f6a`, stages only Return, JointRepair and TwoReturn in a fresh temporary directory, compiles with warnings as errors, prints axiom dependencies and runs `leanchecker -v --fresh TwoReturn`. See [replay.log](replay.log) for the combined transcript.
