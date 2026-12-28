# Lean status of the degree-three candidates

[Candidates.lean](Candidates.lean) is a standalone source draft importing
only `Std`. **It has not been kernel-replayed.** There was no Lean
executable in this workspace. It does not change any verified endpoint.

## Host and trace hypotheses

The namespace is `Erdos151.RamseyRelative.DegreeThree`. Use one ambient
type $V$ with graph $G$, remainder $F$, and side $H$. The relation $H$
is evaluated on $F$. The structure `Side` requires symmetry, containment
in $G$ on $F$, inclusion of every ambient bare edge there, triangle-freeness
there, and an $H$-edge in every host triangle there. The last assumption
follows from a good signing. The structure `Host` requires symmetry and
irreflexivity. No K₄-free assumption is needed for the local statements.

The marking witness in `Marked G` ranges over **all** of $V$.
The predicate `Safe G` forbids host triangles and requires each
host edge of the set to be ambient marked. An explicit upper bound
$b+1$ on safe sets is required. The size function $m$ needs the
fresh-element identity `Counts`, satisfied by finite cardinality.

At root $v$ take $T=F\setminus N_H[v]$. The hitting proofs work for
any subset of this remainder. Degree three is needed for the final
order gain. The proofs use only $\alpha(H[T])\le b$, including the
case where the hitting conditions hold vacuously.

| Declaration | Statement |
| --- | --- |
| `side_safe`, `residual_cap` | Side-independent sets are ambient-safe. Adding $v$ gives the residual cap. |
| `pair_hits` | For two distinct vertices outside $T$ whose mutual edge is absent or marked, their two side neighbourhoods in $T$, together with any common host neighbours in $T$ that complete a triangle, hit every independent $b$-set in $T$. |
| `neighbours_hits` | For distinct $x,y$ adjacent to $v$ in $H$, the union $A_x\cup A_y$ alone hits all these sets. Any host edge $xy$ is marked via $v$. A triangle on $xy$ and a vertex of $T$ must have a side edge to that vertex. |
| `spoke_hits` | For a marked spoke $vw$, $A_w\cup(N_G(v)\cap N_G(w)\cap T)$ hits all these sets. The proof uses the host marking of $vw$ even when the witness is outside $F$. |
| `root_repair` | Any two distinct independent sets of these forms at the same root supply the five new neighbourhoods in `Repair`. |
| `two_completions`, `repair_cap` | The construction works for any two distinct independent transversals on this same remainder. The resulting occupancy inequality bounds independence by $b+1$. |

## Certificate coordinates

For independent transversals $A,B$ take $a\in A\setminus B$, exchanging
their roles if needed. Add five vertices $p,q,r,s,z$ with internal edges
$pr,ps,qr,qs,rz$. In this order their neighbourhoods in $T$ are

$$
 \{a\},\quad N_{H[T]}(a),\quad
 A\setminus(B\cup\{a\}),\quad B\setminus N_{H[T]}(a),\quad B .
$$

The proof supplies independent neighbourhoods, disjointness along the
five new edges, the required three hitting properties, and a two-unit
loss for any old independent set compatible with $p,q,z$. This last
bound follows by adding $a$ while still missing $B$. The five new
edges form a four-cycle with a pendant edge. Thus the incidence checks
exclude mixed triangles, and the internal graph is triangle-free.
The five occupancy variables in `repair_cap` are natural numbers forced
to be zero or one by the edge inequalities. For a degree-three root
the resulting order is $|T|+5=|F|+1$.

The file represents the repair by its neighbourhoods and occupancy
conditions. The remaining integration work is to instantiate $m$,
transfer the original terminal signing into `Side`, and package the
certificate on a disjoint sum of the finite remainder and five vertices.
Run `lean RamseyRelative/DegreeThree/Candidates.lean` in a configured
Lean checkout to check the declarations and six axiom reports.

## A new neighbourhood on one marked spoke

[Star.lean](Star.lean) imports the local module `Candidates`. It is
also an **uncompiled proof draft**. Put $Y=T\cap N_G(w)$ and require
$X\subseteq Y$ for the proposed new neighbourhood. The field
`StarRules.common` requires $Y\cap N_G(v)\subseteq X$, `bare` requires
all ambient bare neighbours of $w$ in $T$, and `cover` requires an
endpoint of every host edge inside $Y$ absent from $H$.

* `star_safe_iff` proves these rules equivalent to safety of
  $S\cup\{v,w\}$ for **every** side-independent $S\subseteq T$
  disjoint from $X$. Necessity uses singletons for the first two
  conditions and two-element independent sets for the last. In the
  forward construction the common-neighbour condition excludes triangles
  containing both inserted vertices. The edge clauses exclude triangles
  containing $w$ and two old vertices.
* `star_hits` applies the host cap to this extension at size $b$.
  Universal safety may be stronger than just hitting the top sets.
  `star_candidate` additionally requires independence of $X$ and
  support in $Y$. The constraints describe a **single** new neighbourhood.
* `original_rules` checks the earlier spoke set against all three
  covering requirements. `star_repair` pairs the resulting independent
  candidate with any distinct candidate on the same remainder.

## Coinciding spoke sets

[Coincide.lean](Coincide.lean) imports `Star` and is an **uncompiled
proof draft**. Take distinct neighbours $w,w'$ of $v$ in $H$ with both
spokes ambient marked and $ww'$ absent in $G$. Let $X$ satisfy both
sets of `StarRules`. The proof uses only $X\subseteq T$ for the
candidate support. There is no condition that $X$ lie in either link.

* `coincide_safe` combines both safe extensions. A triangle using both
  $w,w'$ is impossible because they are nonadjacent in the host.
* `coincide_loss` shows $m(I)+2\le b$ for every independent $I$ inside
  $T$ disjoint from $X$, by counting the three new vertices at
  host cap $b+1$.
* `remove_one_candidate` shows that if $X$ is independent, removing
  any one point preserves the hitting condition. A top set missing
  the reduced candidate would lose at most one point to miss $X$.
* `coincide_repair` uses attainment of $b$ to choose a point of $X$.
  The original and reduced candidates then feed `two_completions`.
  The reduced set need not satisfy the original spoke rules.

## A transversal on the whole side

[Whole.lean](Whole.lean) imports `Candidates`. The uncompiled draft
`whole_candidate` works on all of $F$ at cap $b+1$. If $v$ has no
ambient bare neighbour in $F$ and independent host shores $R,B$
cover its link there, with $B\subseteq F$ and no side edge from $v$
to $B$, then $\{v\}\cup B$ is an independent transversal. Any
avoiding maximum could be extended safely by $v$ since all its host
neighbours of $v$ are in $R$. No degree constraint is used.

## Isolated check

From the repository root in a configured Lean checkout, build the two
local dependencies into a fresh temporary directory.

```bash
(
  set -e
  cd RamseyRelative/DegreeThree
  build=$(mktemp -d)
  lean -o "$build/Candidates.olean" Candidates.lean
  export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
  lean -o "$build/Star.olean" Star.lean
  lean Coincide.lean
  lean Whole.lean
)
```

This checks all four files and prints their axiom reports without
importing any of them into the finite proofs.
