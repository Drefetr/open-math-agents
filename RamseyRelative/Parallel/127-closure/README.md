# 127 · The alternating path criterion for one fixed root

Based on research/rr-joint-repair at 6c673c32fa0c636a110600bbd9a2e112e86d5bea.
The refreshed source and prepublication check both gave that commit.
The proofs use Return from 78 and the JointRepair modules through Twenty.
The mathematical starting points are
[Guard §2](../../JointRepair/Guard.md), [paths.py](../../JointRepair/paths.py)
and [GuardFamily §4](../../JointRepair/GuardFamily.md).

## Five tips force a bare contact on the opposite crossing

The entry point is **Exceptional.dichotomy** in [Exceptional.lean](Exceptional.lean).
It takes only Mixed.Failure and Mixed.Input as defined below. The conclusion
enumerates the common neighbours of the ten-row edge in the original host.
Either there are at most four or there are exactly five with the following
properties, after reflecting the cycle if necessary.

* The row of ux consists exactly of u, x, y, l, the five common neighbours
  and one further point p. The displayed decomposition is duplicate-free.
* The point p is private to the ten. It lies in D, sees u, misses x and
  sees both v and w. The spoke up has no common neighbour anywhere in G.
  **onlyBare** proves that this is the unique bare contact from either
  u or x into D.
* Both arms have the supported simple paths of lengths 3, 5 or 7 with
  their endpoints in the specified geometric classes. The configuration
  retains the same three original minimum rows, allowing the two nines
  to exchange roles under reflection.

**fiveTips** accepts any list of at least five distinct common neighbours.
It proves that the list is complete and has length five. In particular
there cannot be six tips. **allMarked** gives the four-tip upper bound
when both ends have only marked incident edges. The mixed prices do not
supply a five-tip lower bound in these results.

### Counting ambient and exterior tips

Write I for the ten-row deletion, D for the complement of the union of
the two nines, T for the ux tips in D and L for the size of the union of
all three deletions. In the five-tip branch, **countExterior** proves

    I ∩ D = T ∪ {p}       and       L = 15 + 1 + |T|.

The set equality uses Shape.only, the compulsory membership of p and
tipIn. The length equality uses disjoint enumerations in Lean. Thus
the two union sizes in MixedRows give the following conditional counts.

| L | Ambient ux tips | ux tips in D | Order outside the three rows |
|---|---|---|---|
| 19 | 5 | 3 | n−19 |
| 20 | 5 | 4 | n−20 |

[Guard §2](../../JointRepair/Guard.md) uses four exterior tips. **atTwenty**
supplies the original Ambient.Five interface in the second line. This
proof does not assume or assert that the first line is realizable.
It uses Ambient.PathData for the shared argument, since an upper bound
of four suffices. The original Five.cross and Five.locate remain available.

### Proof of the compulsory contact

1. [FiveTips.lean](FiveTips.lean) uses the surviving uy and xl witnesses
   to place y and l in I by reciprocity. Root safety prevents either
   partner from being a ux tip. The four roots and five distinct tips
   therefore occupy nine positions in I. Every remaining point in D ∩ I
   outside T must occupy the last position. This gives **Single**, which
   allows no such point at all. No minimum-cover decomposition is assumed.
2. [BareContact.lean](BareContact.lean) proves **eitherArm** from Single.
   If a private nontip sees x, reflect the cycle and interchange the
   nine-label rows. In the chosen orientation every private nontip misses
   x. Assume there is no private nontip p with up bare and p in H, where
   H is the set of vw tips in D. All spokes to H from u,x are then marked.
   Indeed, a bare contact lies in I by ambient return, and a common tip
   has a witness via the mate. The exclusive side of x outside H is old,
   hence independent.
3. On the exclusive side of u outside H, call a point forced if it sees y
   or has a bare spoke to u. The forced points are independent. An edge
   between two would mark both spokes, making both ends tips of uy and
   creating a four-clique. If a forced point was reopened from I, take
   precisely the forced points as the front class. The back class is
   then old. Otherwise take all old points on that side as the front.
   The back class then has at most one point. In both cases the two
   classes are independently safe to use as site rows, and every back
   point has a marked spoke and misses y.
4. [SplitGuard.lean](SplitGuard.lean) assigns tags 1,2,3,4,5 to the front,
   the x side, H, T outside H, and the back respectively. It proves
   both Covers assignments of [Twenty §§1–3](../../JointRepair/Twenty.md)
   on the same exterior. An unguarded u-contact lies in the back class
   or in H according to the assignment. An unguarded x-contact can
   only be in H in the first assignment. These independent sets rule
   out every one-root triangle, even without testing its support.
   The paid frames and the absence of y,l contacts to H handle the
   other crossings. Shared ux and vw tips receive only tag 3.
5. **impossible** uses [Twenty.lean](../../JointRepair/Twenty.lean)
   directly. Its fifteen sites on D give order n because |D|+15=n.
   Tests.cap bounds arbitrary selections via Mixed.splitList. The legal
   rows exclude four-cliques, and fewer_marks contradicts global minimum
   marks at that order and cap. No assumption about the number of
   reopened points enters this transfer. This forces existence and
   bareness of p, even in the case in which Single initially allowed
   an empty exceptional set. Filling the last position now proves the
   exact row and excludes every further tip.

## Mixed rows from the first-failure hypotheses

Start at **Mixed.reduction** in [MixedRows.lean](MixedRows.lean). It takes
a Failure and an Input and produces a Cycle q and a Result for the same
three deletion lists. The mixed-row reduction is under
Erdos151.Closure127.Mixed. The proof follows
[MixedRows §§1–2](../../JointRepair/MixedRows.md) with a direct argument
for the double-crossing case.

* Input gives three disjoint edges in one hub neighbourhood and any fixed
  minimum ambient rows A,B,C of sizes 10,9,9. The input has no cyclic
  ordering, activity, intersection or union-size hypothesis. Each edge
  may be reversed when forming q. The row lists stay fixed.
* In the output, ux, yv, wl are the original pairs in order A,B,C.
  Each two-row test has exactly one active crossing. The three crossings
  uy, xl, vw have witnesses **outside all three rows**, and together
  form a perfect matching. Witness uniqueness is not claimed.
* The two nines have union exactly 15. The full union has size 19 or 20.
  Result.data plugs directly into Ambient.frames. Result.exterior gives
  an enumeration of the common exterior D of B,C with |D|+15 = n.
* Result.paths proves both located path conclusions given just the
  additional exceptional-case inputs p in D with up bare and four
  distinct ux tips in D, in this orientation. The earlier witnesses,
  enumeration and size inputs are discharged inside the proof.

### What Failure requires

The finite simple graph is enumerated at order n, K₄-free and bounded
by cap C. At caps C−3 and C−4, the allowed orders are at most n−14
and n−19 respectively. **smallerOrders** derives these inequalities
from n = M(C)+1, Δ₃ ≥ 13, Δ₄ ≥ 18 and the two order comparisons. These
are the only smaller-cap assumptions.

At order n and cap at most C the host globally minimizes marked edges.
Failure.minimum fixes a single duplicate-free exact list of the host's
directed marks. Every competing K₄-free induced domain of order n and
cap at most C must exhibit at least that many distinct directed marks
with witnesses in its own domain. Both directions count, so this is
the same comparison as for undirected edges. The competitor need only
exhibit a subset of its marks. **selfMarks** checks the host against
itself using its own list. This condition makes no tie-break assumption.

### Proof and finite certificate

1. [Budget.lean](Budget.lean) proves **price** for the site constructions.
   Cut records clean root contacts on the exterior. For every independent
   site list, Plan supplies a list of roots to forgo. Every mixed triangle
   with two remaining roots meets a selected site row. Filtering out the
   forgone roots and restoring the rest proves the cap bound, including
   for arbitrary lists of old and new vertices. With k sites the lower
   bounds on deletion size are k+14 for a cap drop of three and k+19 for
   a drop of four. At unchanged cap the bound is k+1. Indeed, if the
   output has at least n labels, restrict it to n. All surviving marks
   are old marks because no triangle uses a site. A deleted marked edge
   is lost, contradicting minimum marks. The restriction uses intrinsic
   safety and recomputes marks. **isolated** applies this to any chosen
   list of owners covering the active crossings.
2. [Sites.lean](Sites.lean) encodes the 18-site graph of
   [Surrogates §2](../../JointRepair/Surrogates.md) as full adjacency
   masks, least significant bit first. Vertices 0–5 form the body.
   Vertices 6–9, 10–13 and 14–17 are the three groups. Lean checks
   symmetry, loop exclusion, triangle exclusion and independence within
   each group. The include/exclude recurrence adapted from
   [Fifteen.lean](../../JointRepair/Fifteen.lean) bounds every independent
   list in every restriction to the body plus a subset of groups. For
   zero through three available groups the upper bounds are 3,4,5,6.
   All eight restrictions are proved by kernel reduction. Thus a selection
   can forgo one root per missed group and still restore enough roots.
   **Sites.eighteen** gives a cost of at least 19 for three disjoint
   independent guard classes assigned to roots. No optimality or
   fixed-order host search is used.
3. [Rows.lean](Rows.lean) obtains each pairwise crossing. Without one,
   four roots return without sites, requiring 19 deletions, but the rows
   share the hub and cost at most 18 together. Root triangle freedom
   makes the crossings between two pairs a matching. Assign weight one
   to a unique crossing and two to a double. Each forces reciprocal
   memberships. In each row trim the hub, its own pair and the forced
   labels from the other pairs. The remaining lists plus the seven common
   labels cover the union. Thus for union size L and weight sum w,
   **accounting** gives L + 2w ≤ 26. In particular L ≤ 20, so a two-root
   cover is impossible by two isolated sites at cap C−4.
4. [Crossings.lean](Crossings.lean) excludes any double. Temporarily
   name the pairs (a,b), (c,d), (e,g), with the hub named h. Orient a
   double as ac,bd and choose ae in the other test, exchanging ends as
   needed. The neighbours b,c,e of a are independent in the hub link.
   Thus a,d,g cover all crossings, forcing L ≥ 17 by three isolated
   sites. Accounting now makes both other tests unique. A crossing
   missing a,d must be cg, since ce would form a triangle with a.
   The remaining possible crossings are ac,bd,ae,cg. Assign exterior
   cg tips to c, bd tips to b, and all exterior neighbours of a except
   cg tips to a. No exterior point sees a whole original pair. This
   proves disjointness and ensures ae tips stay assigned to a. An ac
   tip assigned to c is also covered. The 18 sites give L ≥ 19 while
   a double requires L ≤ 18. Permuting the pairs excludes every double.
5. For each of the three unique crossings, choose one endpoint of each
   of the other two. **missTwo** finds an exterior triangle avoiding both
   chosen roots. **simultaneous** uses these triangles to prove survival
   and distinctness of the two crossing ends at every original pair.
   One isolated site now gives a union lower bound of 15 for each pair
   of rows. For the two nines, the hub and two reciprocal hits give
   the matching upper bound. For the full union the three surviving
   tip classes are disjoint, giving 19 by the 18-site theorem. This
   completes the bounds and the orientation in **reduction**.

## Lean theorem and interface

[Closure.lean](Closure.lean) uses namespace Erdos151.Closure127. P is membership
in the link, F is forced membership, and L and M are relations on the original
vertex type. Link requires F ⊆ P, both ends of every L edge in P, symmetry of
both relations and M ⊆ L. Cross L T says that every edge changes shore, so
loops are impossible. Four T supplies a covering list of at most four labels.
Only the tip shore needs a size bound. The results apply in particular to
finite simple links, without an enumeration of the opposite shore.

For independent F, **criterion** proves that a row exists iff there is no
simple F-to-F path of length 3, 5 or 7 with edges 2, 4, 6 (when present)
in M. Number edges from one. All other edges need only lie in L.
Alt L M b true a xs includes both endpoints. It begins in the L phase,
toggles after each step, and can stop only in the M phase. Thus it encodes
exactly odd walks, with edge count xs.length − 1. Short adds Nodup and the
three allowed lengths.

A transfer can use **build** directly. For U = canonical P F L M it returns
Row P F L M U under independence of X. Its fields are pointwise.

* inside gives U x → P x.
* forced gives F x → Iso L U x.
* pair gives M x y → ¬(U x ∧ U y) → Iso L U x ∨ Iso L U y.

Here Iso L U x means U x and ∀ y, U y → ¬L x y. The criterion also gives
an existential row directly from exclusion of Short.

## Proof in the module

1. X is the least predicate generated by F and the rule x ∈ X, L x y,
   M y z imply z ∈ X. Induction on its derivations proves forcedClosure.
   If x is isolated in a valid row then y is outside, so pair forces z
   to be isolated. Hence X is independent. Conversely take U = P ∖ N_L(X).
   Independence puts X in U and the definition isolates it there. An
   omitted endpoint of an M edge has an L neighbour in X, forcing the
   opposite endpoint into X. This proves row_iff.
2. For walk_iff, even prefixes reach X. A final L edge to F contradicts
   independence. In reverse, move an edge inside X back along the first
   derivation, extending the other derivation by reversed steps. At a
   seed, the local finish lemma reads the second derivation backwards
   after the connecting edge. Neither equivalence needs bipartiteness.
3. The phase at any vertex is determined by whether it shares the terminal
   shore. Shorten the tail inductively. If the head occurs in that simple
   tail, take the suffix there, which has the required phase. Otherwise
   prepend the head. The result keeps both endpoints and is a duplicate-free
   sublist. In lengths, filtering to T counts exactly half the vertices.
   The filtered list has no repetitions and is covered by four labels.
   Thus at most eight vertices occur. F independence excludes one edge.

Examples.positive and Examples.obstructed use 0–1–2–3 with both ends forced.
With M empty the endpoints alone form a row. With just 1–2 supported, the
displayed chain is a blocking walk. These are proofs. No computational
exclusion or tested conjecture is used.

## Real link

The compiled adapter uses Return78.Graph. Fix (r,c) = (u,y) or (x,l).
Use contact = D ∩ N(r), edge = induced adjacency there, and supported =
edge together with MarkedIn G D. The forced contacts see c or have a bare
spoke to r in the ambient G. All predicates refer to one graph. The lemma
incidentPartner shows that any incident forced point sees c, since a link
neighbour already witnesses the root spoke.

The generic endpoints lemma allows either orientation. Reading an odd
path backwards preserves the parity of its edge numbers. The geometric
classification for both arms is proved below in Ambient.Five.locate.

## Compiled two-site transfer

[Transfer.lean](Transfer.lean) is in Erdos151.Closure127.Two. It imports
Closure and [JointRepair](../../JointRepair/JointRepair.lean). The sites
are the two Booleans, with no edge between them. The false site sees
H = D ∩ N(v) ∩ N(w), the true site sees U. The rows may overlap. The
graph is JointRepair.output on the induced domain D plus the two sites.
Fits is an abbreviation for the existing Row on the real link.

**transfer** takes Frame, Fits, an ambient cap C and a duplicate-free
enumeration of D. It gives an enumeration of the output of length |D| + 2,
NoFour on that domain and cap C−3 for every duplicate-free list safe in
the edited domain. Cap here counts arbitrary lists of the sum type, so
no hypothesis about splitting a selection is required.

### Hypotheses for one fixed arm

Use Arm with the five returned vertices y,l,v,w,r and partner c.
The first four are called paid. Frame requires all of the following.

* The ambient graph is K₄-free, vw is an edge, and the five vertices
  are distinct, outside D and together ambient-safe.
* For each paid vertex every spoke into D is ambient-marked and its
  neighbours in D are independent. In particular the latter test includes
  edges which have no witness in D.
* A triangle on two paid vertices and x in D involves w and has x in H.
  A triangle on r, a paid vertex and x in D implies that x sees c.

These are local graph tests. Ambient.frames proves them simultaneously
with (r,c) = (u,y) and (x,l) from the paid rows and mixed-cycle data.
Neither bipartiteness nor a four-tip bound is required for transfer.

### Why adjacent contacts work

1. The map back fixes old vertices and sends the sites to w,r respectively.
   Every edited edge maps to an ambient edge. Thus a four-clique would
   give an ambient four-clique. For a selected old pair its edited witness
   maps to an ambient witness, even when the witness is a new site.
   The old selection is ambient-safe (project). Its safety intrinsic to D
   is never assumed.
2. The vw edge and clique exclusion make H independent. A selected false
   site excludes H. A selected true site excludes every L-isolated point
   of U. In each case any witness for the spoke would have to be an old
   neighbour in the same row, impossible by independence or isolation.
3. For a selected true site, noLink rules out a selected edge between
   contacts of r. Two copied ends form a selected triangle. Otherwise
   their edited witness cannot be the true site, and cannot be the false
   site by independence of H. The remaining witness is inside D, hence
   Row.pair gives an isolated selected endpoint, contradicting step 2.
4. Restore y,l,v always and w,r exactly when their respective sites occur.
   Forced isolation excludes bare spokes to r and its crossing tips.
   The paid tests and exclusion of H handle the other mixed triangles.
   Safety of the roots handles the all-root case. This proves restore.
   For a selected list a, liftSelection proves that [y,l,v] followed by
   a.map back is duplicate-free and ambient-safe. Its length is |a|+3.

The compiled adjacentExample checks the case of no forced contacts.
The full contact set satisfies Row and any link edge there makes an
actual triangle with the true site. This explains why the older
JointRepair.Legal.row interface cannot replace Fits in general.

### Smaller-cap consequence

**obstruction** uses the proven criterion and transfer. Given Cross, Four
and independent F, a bound m on the order of any enumerated K₄-free
induced domain at cap C−3 forces Short whenever m < |D|+2.
**gap13** takes an arbitrary order function M, comparison at C−3 only,
|D|+15 = M(C)+1 and Δ₃ ≥ 13. It derives the strict inequality and
uses the edge rc to discharge independence via forcedIndependent.
Indeed two adjacent forced points both see c by incidentPartner,
giving a four-clique with r,c. The conclusion is the simple supported
path of length 3, 5 or 7 for the chosen arm.

## Compiled derivation from ambient rows

[Ambient.lean](Ambient.lean) imports Transfer. Its namespace is
Erdos151.Closure127.Ambient. **frames** gives the conjunction of the two
Frame propositions on exactly the same D. **bothPaths** composes them
with the ten-label row, transfer and closure to give two Located paths.

### Inputs to frames

The lists I,J,K in this module denote Xᵢ,Xⱼ,Xₖ. In particular the list J
is the yv deletion, distinct from the geometric shared-tip set in Guard.
Valid requires both endpoints in the deletion and simultaneous return
of the pair to every disjoint ambient-safe selection. Minimum adds a
duplicate-free enumeration of the specified size and a lower bound on
the length of every duplicate-free valid competitor. These definitions
use Safe in G throughout, as in [Surrogates §1](../../JointRepair/Surrogates.md).

Data takes the following inputs from the oriented mixed case of
[MixedRows §§1–2](../../JointRepair/MixedRows.md).

* The host is K₄-free. The six distinct roots x,u,y,v,w,l see a common
  hub a. The edges yv and wl are present.
* J and K are minimum ambient rows of size nine for yv and wl.
  Their union has a duplicate-free enumeration of length at least 15.
  D is defined as the complement of this union.
* Each of uy, xl and vw has a triangle witness in D. They need not be
  specified in advance, and the proof assumes no exclusion of other
  active crossings.

The row arguments use validity and the sizes. Consequently the proof
works independently of how ties for the minimum were resolved. The
ten-label row and its exceptional bare contact are unnecessary for frames.

### Derivation of all fields

1. Hub adjacency marks every root edge. Any root triangle together with
   the hub would be a K₄. This proves hubSafe and gives safety of each
   five-root subset.
2. The ambient singleton test forces every pair tip into its row and
   marks all exterior spokes. For a triangle t,b,z with t a row endpoint
   and z outside, b must be in that row. Otherwise the ambient-safe pair
   b,z, marked via t, blocks return. This is Valid.reciprocal. In
   particular two exterior neighbours of one endpoint cannot be adjacent.
3. The three witnessed crossings give u,w in J and x,v in K. Thus all
   six roots are outside D. The two rows share a,v,w. For any list B
   of distinct shared labels, let L enumerate the union minus K. The
   union is covered by L ++ K, so |L| ≥ 6. Also L ++ B has no repeats
   and lies in J, so |B| ≤ 3. Applying this count with any additional
   shared root proves Data.intersection.
4. Two ends of the same paid pair cannot have a surviving tip. For a
   triangle across the paid pairs, reciprocity puts both ends in the
   intersection, leaving only vw. At u, a triangle with w or l and a
   point of D would put u in K as well as J. The edge uv would form a
   root triangle with y. This leaves only y. At x, exclusion from J
   rules out a surviving tip with y or v, and the root triangle with l
   excludes xw. This leaves only l. Data.assemble supplies the fields
   of the two existing Frame structures without assuming either one.

### The exceptional ten and both endpoints

Five adds the ux edge and its minimum size-ten row I, witnesses for uy
and xl outside I, a point p in D with up bare, and four distinct members
of T = D ∩ Tᵤₓ. The witnesses outside I may differ from those in Data.
A common witness for each crossing off all three rows suffices for both
requirements. The application allows p itself to witness vw.

Five.saturate puts a,u,x,y,l in I by the pair deletion, tip and
reciprocal tests. Bareness puts p in I and excludes xp. The four tips
in D are in I and distinct from p. The ten positions are now occupied.
Thus D ∩ I = T ∪ {p}, and the same four labels cover T on both arms.
An edge of either link cannot meet p. Its ends cannot both be tips by
K₄ exclusion, or both lie outside I by ambient return of ux. This proves
Five.cross for both arms.

For an incident forced point the crossing partner is adjacent. On the
tip shore, a point also seeing v,w would have been deleted by J or K.
Off that shore the point is outside I. Five.locate therefore gives one
end in Q ∩ N(c) and the other in R ∩ T_rc, where R = D ∖ I. Located
retains the simple walk, its length and its support requirements in D.

**bothPaths** takes Five, the ambient cap, an enumeration of D with
|D|+15 = M(C)+1, the order comparison at C−3 and Δ₃ ≥ 13. It returns
the two paths simultaneously for (u,y) and (x,l). No mark decrease or
additional induction hypothesis enters this deduction.

### First remaining obstruction

The next structural obstruction is simultaneous paths, illustrated by
a₁,q₀,sᵤ,q₁ and b₁,q₀,sₓ,q₁ in GuardFamily §4. Excluding such paths at
a least failure or changing the return rule remains open here. The
branch with at most four ambient tips is also unresolved.

## Replay

With Python 3, Git and Lean 4.33.1 (including leanchecker) on PATH, run
`python replay.py` from this directory. An optional argument supplies a local
copy of Return.lean. Otherwise the script tries Git then GitHub at
c916d9f8913a85ffe64ab36710e451eb3e782f6a and checks the SHA-256 from
[JointRepair/replay.sh](../../JointRepair/replay.sh) in all cases.
The fresh build stages Return.lean and the dependency chain JointRepair,
Fifteen, SixRoots, Cycle, SplitSites and Twenty from the pinned source.
The local modules in dependency order are Closure, Transfer, Ambient,
Budget, Sites, Rows, Crossings, MixedRows, SplitGuard, BareContact,
FiveTips and Exceptional. The script compiles all 19 modules with warnings
as errors, then runs leanchecker -v --fresh on each of the 12 local
modules with at most four checks at once. [Replay.txt](Replay.txt)
records the compiler output, principal axiom reports and kernel checks.
