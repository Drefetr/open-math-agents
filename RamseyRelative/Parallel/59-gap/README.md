# Strengthened deletion budgets for triangle-free orders

**Lean proves both strengthened budgets.** For every natural $C$,

$$
\begin{aligned}
 C\ge8  &\implies M(C)\ge M(C-4)+18,\\
 C\ge16 &\implies M(C)\ge M(C-8)+44 .
\end{aligned}
$$

In [Strengthened.lean](Strengthened.lean) use `gap_four` and `gap_eight` in `Erdos151.RamseyRelative.Gap`. The inequalities allow arbitrary relabelling and rewiring. They require no signing, minimality or small Ramsey values.

For natural $C,j$ with $j+3\le C$, put $m=\min(j,C-j)$. The checked `strong_gap` gives $M(C)\ge M(C-j)+g_C(j)$ with the following choice of `strongBudget`, applying the substitution rule in [Bridge §1](../48-synthesis/Bridge.md).

| Range | $g_C(j)$ |
|---|---|
| $0\le j\le3$ | $4j$ |
| $4\le j\le7$ | $4j+m-2$ |
| $8\le j$ | $4j+m+4$ |

[Circulants.lean](Circulants.lean) proves that the graphs on 13 and 35 vertices have independence exactly four and eight respectively. Each is triangle-free by the sum condition on the allowed differences. Translation reduces the cap proof to sets containing zero. An exhaustive include-or-skip recursion bounds those sets, and the neighbours of zero attain the bound. Iterate the four-point theorem on either graph to get order $13+4(j-4)$ or $35+4(j-8)$ at cap $j$. Now merge with the block at cap $C-j$ and use the extra $m+1$ vertices. This gives the last two rows. For $j\le3$ the original iteration suffices.

**Handoff.** Apply `strong_repair` to a realized order $r$ at cap $C-j$ for any desired order up to $r+g_C(j)$ at cap $C$. For a deficit of exactly one at target $M(C)+1$, `one_short` forces an extremal remainder and a missed maximum for every independent row. On an extremal triangle-free graph, `strong_closed` gives $|N[I]|\ge g_C(j)$ for independent $j$-sets. [FourDegrees.lean](FourDegrees.lean) gives degree sums at least 14 for four independent vertices at $C\ge8$ and 36 for eight independent vertices at $C\ge16$, with disjoint closed neighbourhoods at equality.

See [Credit.md](Credit.md) for the proof, scope and [replay instructions](Credit.md#reproduction). [CreditReplay.txt](CreditReplay.txt) contains the exact signatures, dependencies and kernel transcript.

## Two-block Ramsey comparison and four-point iteration

**The stronger merge is now proved in Lean.** For all natural $1\le p\le q$, $q\ge3$ and $j\ge0$, [Balanced.lean](Balanced.lean) proves

$$
M(p+q+j)\ge M(p)+M(q)+p+1+4j.
$$

Use `Erdos151.RamseyRelative.Gap.two_block_iterated` for the inequality and `two_block_witness` for a triangle-free graph of the exact lower order with a four-cycle. The proof uses the checked iteration below. [Merge.md](Merge.md) gives the argument, signatures, commands and synthesis handoff. [MergeReplay.txt](MergeReplay.txt) records the combined audit and kernel replay.

[Budget.lean](Budget.lean) now proves the general deletion budget from [Bridge §1](../48-synthesis/Bridge.md). [DegreeBound.lean](DegreeBound.lean) deduces that an extremal triangle-free graph at cap at least eight has at most six degree-three vertices.

## Four more vertices at one unit of independence

**Lean proves the unconditional comparison.** For every natural $q\ge3$ and every finite simple triangle-free graph $Q$ of order $n$ and independence at most $q$, there exists a finite simple triangle-free graph of **exactly** $n+4$ vertices, with independence at most $q+1$ and a four-cycle. The output may change every label and edge. This includes the empty input. The cycle is available for another step.

For the actual maximum triangle-free order $M(q)$ under this cap, the checked consequences include

$$
 M(q+1)\ge M(q)+4,\qquad M(q+j)\ge M(q)+4j\quad(j\ge0),
 \qquad R(3,q+2)\ge R(3,q+1)+4 .
$$

Existence of the maxima and the threshold characterization are proved internally. No Ramsey value, edge criticality, signing or smaller-cap bridge is needed.

## Interface for synthesis

Use `Erdos151.RamseyRelative.Gap` with [Gap.lean](Gap.lean) for the construction and maxima, [Threshold.lean](Threshold.lean) for Ramsey thresholds. [Replay.txt](Replay.txt) prints the key definitions, all 55 original public theorem signatures and their individual `#print axioms` results. In the following signatures open `Direct` and `Triple` from `Erdos151.RamseyRelative`.

```lean
four_point {α : Type} {d : Enumeration α} {Q : α → α → Prop} {q : Nat}
    (h : Good d q Q) (hq : 3 ≤ q) :
    WithSquare (q+1) (d.card allV + 4)

realized_step {q n : Nat} (h : Realized q n) (hq : 3 ≤ q) :
    Realized (q+1) (n+4)

maximum_exists (q : Nat) : ∃ n, Maximum q n
maximum (q : Nat) : Maximum q (M q)
ramsey_gap {q : Nat} (hq : 3 ≤ q) : M q + 4 ≤ M (q+1)
iterated_gap {q : Nat} (hq : 3 ≤ q) (j : Nat) : M q + 4*j ≤ M (q+j)
threshold_iff (k n : Nat) : Forces k n ↔ R3 k ≤ n
threshold_gap {q : Nat} (hq : 3 ≤ q) : R3 (q+1) + 4 ≤ R3 (q+2)
```

An `Enumeration` is a complete list without duplicates. Predicates encode subsets, with cardinality counted on that list. `Good d q Q` requires symmetry, irreflexivity, triangle freedom and the bound $q$ on every independent set. `Realized q n` quantifies over the label type, enumeration and relation with these properties and order $n$. `WithSquare` asks for a four-cycle on the same output. `Maximum q n` requires realization and an upper bound for every realized order. `Forces k n` quantifies over every simple triangle-free graph of order $n$ and asks for an independent set of size exactly $k$.

**Handoff.** Use `realized_iterate` to gain $4j$ on a graph at residual cap at least three and `trim` for a smaller target order. Use `independent_repair` to do both after removing a union of closed neighbourhoods. Use `closed_tight` and `tight_missed_top` on an extremizer when the cost is tight. For an actual marked edge on one side use `side_extreme` followed by `signed_pair`. Only [Signed.lean](Signed.lean) needs ambient safety and the side axioms.

## Proof of the construction

1. **Expose an edge.** [Transport](Transport.lean) maps any predicate through an injection. The filtered lists on its two sides agree up to permutation, so the counts agree. Adjacency transport gives independence in both directions. To restrict to a region, filter the original list and attach the membership proofs, including for the empty region. [Expose](Expose.lean) uses $Q-\{a,b\}$ as a subtype and adds a Boolean summand for an edge $ab$. The label map sends the two Booleans to $a,b$ and fixes the exterior. It is bijective, and the graph with these two rows has exactly the original adjacency, order and cap.
2. **Supply the witnesses.** On a cycle $a,b,w,z,a$, take $z,w$. Their adjacency excludes a common neighbour. Otherwise, given three distinct neighbours $b,z,w$ of $a$, a common exterior neighbour $x$ of $z,w$ would give the cycle $a,z,x,w,a$. The three labels are extracted from the enumeration by ruling out coverage by zero, one or two labels. The two witnesses thus satisfy the disjointness required by [Four.four_more](../48-synthesis/Four.lean). These two cases themselves require no lower bound on $q$.
3. **Apply the local replacement.** In the notation of [Gap](../48-synthesis/Gap.md), the six rows are $R,S,C,D,C,D$ on the exterior. The pinned theorem uses independent rows, disjointness across site edges, and the independent-set refills at missed rows. It bounds the new cap by $q+1$. The pinned order identity adds four. The new sites $0,1,3,2$ in that order form a cycle independently of the rows. This is `output_square`.
4. **Bound the low-degree case.** [Low](Low.lean) proves $2n\le5q$ at every natural cap for maximum degree at most two. Use strong induction on the cap on induced subsets of the original type. If a vertex has two remaining neighbours, take those neighbours. They are independent and their closed neighbourhoods cost at most five together since both contain the centre. Otherwise take one remaining vertex at cost at most two in the subset. Every independent set in the remainder gains the chosen $k=2$ or $1$ vertices. Applying that fact to the empty set gives $k\le q$ before subtraction. This excludes a nonempty branch at cap zero and the pair branch at cap one. The empty subset has count zero. In both recursive branches twice the cost is at most $5k$.
5. **Replace the low-degree input.** [Seed](Seed.lean) verifies the eight-cycle with antipodal edges at cap three, with cycle $0,1,5,4,0$. Four choices on the eight-cycle would alternate, and chords $04,15$ forbid both alternations. The proof uses the eight edge inequalities and these two chord inequalities. Iterating the square step gives order $4r-4$ at every cap $r\ge3$. At $r=q+1$ this is $4q\ge n+4$ since $2n\le5q$ and $q\ge3$. [Counting](Counting.lean) fills out the four distinguished vertices from their complement to exactly $n+4$ labels. Restriction preserves all four edges and the cap.
6. **Take a maximum.** [Maximum](Maximum.lean) starts with order zero at every cap. On a nonempty induced region a chosen vertex has at most $q$ neighbours there because they are independent. Removing its closed neighbourhood costs at most $q+1$ and drops the cap by one. A singleton rules out any vertex at cap zero. Induction gives $2n\le q(q+3)$. Bounded induction now finds a largest realized order, defining $M$ by choice. Apply the construction to such a graph. Restriction realizes every smaller order. The first order forcing an independent $(q+1)$-set in triangle-free graphs is therefore $M(q)+1$. The separate zero target has threshold zero.

## Further checked consequences

[Bridge](Bridge.lean) and [Extremal](Extremal.lean) work on arbitrary triangle-free graphs. Let $I$ be an independent set of size $j$ and let $r$ be the number of vertices outside its closed neighbourhood. Every independent set on these $r$ vertices can be extended by all of $I$, so the remainder has cap at most $q-j$. Thus for $j+3\le q$ any order up to $r+4j$ can be realized at cap $q$. In particular **one vertex of degree at most two** allows order $n+1$ at the original cap whenever $q\ge4$.

At order $M(q)$ the following bounds hold for every independent $I$.

$$
 |N[I]|\ge M(q)-M(q-j), \qquad
 |N[I]|\ge4j\quad\text{if } j+3\le q .
$$

Equality in the second bound forces equality in the Ramsey difference and makes the actual outside region extremal at cap $q-j$. Each row independent on that region misses some independent $(q-j)$-set there. Otherwise attaching one vertex with that row preserves triangle freedom and the cap, contradicting maximality. The empty row in particular gives attainment of the cap. The same argument works for any extremal induced region, including cap zero.

Consequently at $q\ge4$ every degree is at least three. A vertex of degree three forces a four-point gap and an extremal closed-neighbourhood complement. At $q\ge5$ any two distinct vertices with a common neighbour have degree sum at least seven. They are independent, and the shared neighbour saves at least one from the sum of the two closed-neighbourhood sizes.

### Where host structure enters

Let $G$ be a finite simple host in which every ambient safe set has size at most $q$. Assume `DegreeThree.Side G H F` on a region $F$. The theorem uses symmetry of $H$, inclusion in $G$ on $F$, retention of ambient bare edges, triangle freedom on $F$ and a retained edge of every triangle on $F$. These are supplied by either side of a good signing with the original marking frozen. No optimal signing, minimal host or separate $K_4$ hypothesis is needed for this implication. Failure to realize order $|F|+1$ at cap $q$ forces $|F|=M(q)$, since the side on $F$ realizes $|F|$.

For $q\ge5$ and $|F|=M(q)$ take a retained edge $xy$ marked in $G$. Let $Z_{xy}$ be the vertices in $F$ adjacent to both endpoints in $G$ and to neither in $H$. Then `signed_pair` proves

$$
 d_{H[F]}(x)+d_{H[F]}(y)+|Z_{xy}|\ge8.
$$

The two open neighbourhoods in $F$ are disjoint and contain both endpoints between them. They miss $Z_{xy}$. An independent set outside all three regions can append either endpoint independently in the side. It can take both safely in $G$ because the pair is marked and a triangle through both would require an excluded centre. The remainder therefore has cap $q-2$. Equality forces its order to be $M(q-2)$ and $M(q)=M(q-2)+8$. The mark witness itself may be outside $F$.

## Boundary of the result

At $C\ge8$ and $j=4$, iteration supplies 16, the basic two-block budget supplies 17 and the verified 13-vertex graph gives 18. At $C\ge16$ and $j=8$, the corresponding bounds are 32, 37 and 44. These are lower bounds on the actual order differences. The exact independence numbers of the two graphs do not establish exact values of $M(4)$ or $M(8)$.

**First open bridge implication.** Suppose a side after one deletion has order $M(q)$ with $q\ge4$. If removing four further labels from this side gives cap $q-1$, the inequalities here allow the remainder to be extremal. Applying the four-point theorem there returns exactly $M(q)$ vertices. To reach $M(q)+1$ one must obtain another vertex or rule out the tight configuration using further host information. The unrestricted $K_4$-free safe-set comparison remains open.

## Reproduction and provenance

For the complete build see [the budget replay](Credit.md#reproduction). The earlier [merge replay](Merge.md#reproduction) stops at the two-block extension. The following commands reproduce the original four-point proof.

The refreshed `research/rr-48-synthesis` head at start was `ef91ca1297a9101534ebece183f110f9645d2282`, identical to the reference. The target `research/rr-59-gap` was absent. After an initial Git TLS failure, the GitHub connector verified the head. Git with the environment CA bundle independently confirmed both refs. Work used an isolated sparse checkout backed by cached Git objects. A Git push dry run lacked credentials, so publication uses the GitHub connector. Only `RamseyRelative/Parallel/59-gap/` is added.

| Input | Pin | Files used by the build |
|---|---|---|
| Base | `ef91ca1297a9101534ebece183f110f9645d2282` | Candidates, Capacity, Four, four.sh, Four.txt |
| 11 | `ec9b64e9a31d416ab6b52807d5f125047a6f5e44` | Capacity.patch, FiniteCount, SevenSites, Obstruction |
| 23 | `d088ac2f4782c3dd9467429fe48c237daf92fa74` | Rank |
| 47 | `60548606f9a36fb06b48ee57ce06d75a68ba2df0` | Assembly, Inputs.sha256 |

The initial complete overlay from [stage.py](../48-synthesis/stage.py) matched [Stage.txt](../48-synthesis/Stage.txt). Running the original [four.sh](../48-synthesis/four.sh) on it matched [Four.txt](../48-synthesis/Four.txt) byte for byte before the extension. The replay below needs only the four build pins. It extracts them with `git show`, repeats the original replay and comparison, then rebuilds in a separate temporary directory. Only the temporary Capacity copy receives 11's patch removing the two redundant induction binders. All staged Lean files are hashed. All original imports, certificates and numerical endpoints remain unchanged.

Use Linux x86-64, Git, Bash, GNU coreutils and patch, Python 3 and native Lean 4.33.1 (release commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) with its bundled `leanchecker`. Run from this branch at the repository root. The fetch is only needed for missing objects.

```bash
set -euo pipefail
git fetch --no-tags origin ec9b64e9a31d416ab6b52807d5f125047a6f5e44 \
  d088ac2f4782c3dd9467429fe48c237daf92fa74 60548606f9a36fb06b48ee57ce06d75a68ba2df0
d=RamseyRelative/Parallel/59-gap
out=$(mktemp -d)
timeout 1200s bash "$d/replay.sh" > "$out/replay"
diff -u "$d/Replay.txt" "$out/replay"
```

[replay.sh](replay.sh) pins the version, uses `lean -j2 -o MODULE.olean MODULE.lean`, checks the complete public theorem list against [Audit59](Audit59.lean), and runs `leanchecker -v MODULE` serially followed by `leanchecker -v --fresh Audit59`. The original replay has a 400-second outer limit. Each compilation and individual module replay in the new build has 90 seconds, and the fresh replay has 600 seconds. No extra memory limit was imposed by the script. A timeout or a missing report fails verification.

**Checked four-point run.** Native Lean 4.33.1 compiled all 20 modules without warnings. All 55 signature and axiom reports passed. Three use no axioms, one uses only `propext`, and 51 use `propext`, `Classical.choice` and `Quot.sound`. Individual replay of every module and fresh replay of the full import closure succeeded. Both checks use Lean's kernel. The full command took 199.74 seconds with maximum child RSS 969,540 KiB as reported by Python 3.12.16 on this run. The finite octagon checks are proof terms checked by the kernel. There is no separate search verdict, negative computation or external solver assumption.
