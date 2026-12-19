# Verified terminal partition for order 67

Import `order67_lean.partition.Partition` and open `Erdos151.Order67.Partition`.
Only Lean's `Init` and this directory are needed for the proofs.
[Consumer.lean](Consumer.lean) checks the public signatures in a separate module.

**Result.** `Round17.enumerates` proves that the exact input expansion is
duplicate-free and has 89,777 pairs. `Round17.once` counts exactly one removal
occurrence for every such pair. `Round17.verified` also proves 9,792 unique
input keys and an empty final residual. This supplies the finite accounting
part of the manuscript's [partition dependency](../../order67_unified_interval/manuscript/Dependencies.tsv).
All six slices have checked Lean data.

| Reduced h | Keys | Input bits checked in Lean | Independently checked in Python | Final bits |
|---:|---:|---:|---:|---:|
| 35 | 579 | 3,140 | 3,140 | 0 |
| 36 | 1,687 | 9,422 | 9,422 | 0 |
| 37 | 2,768 | 20,804 | 20,804 | 0 |
| 38 | 2,993 | 31,072 | 31,072 | 0 |
| 39 | 1,707 | 24,439 | 24,439 | 0 |
| 40 | 58 | 900 | 900 | 0 |
| Total | 9,792 | 89,777 | 89,777 | 0 |

There are 12,116 removal rows. The separately checked 162 H37 pilot bits
are included in the total. No terminal bits remain checked only in Python.

## The next proof

Use `Transfer.exclude` to try the 23-key case first. For a graph type `G`,
choose an eligibility predicate `P` and a relation `R : G → Key → Nat → Prop`
encoding the actual common refinement. Include all needed host assumptions
in `R`. The caller supplies the following proofs.

* `Bridge Transfer.table P R` locates an eligible graph at an incoming key
  and set bit with that same realization. Here eligibility must cover the
  hypotheses of the Transfer checkpoint.
* Prove `Obligation Transfer.table R l` separately for `Transfer.floor132`,
  `Transfer.mixed`, `Transfer.pureCase` and `Transfer.saturated`. An obligation
  rules out every realization of every bit spent by a removal with label
  `l`. The name of a numerical certificate has no logical force.

For full H37 use `H37.sound_of_transfer` with those four proofs and
`Sound (firstPhase H37.table) R` for all earlier removals. In general
`Sound.of_phases` combines proofs for `firstPhase t` and `advance t`.
`Block.advanceBlock` certifies the surviving suffix. The last H38 and H39
tables have public proofs `H38.spanning_closed`, `H39.through125_closed`
and `H39.through126_closed`.

Finally `Round17.exclude` takes a `Bridge Round17.table P R` and six
`Sound H35.table R` through `Sound H40.table R` premises, returning
`∀ g, ¬ P g`. A graph proof must preserve the same witnesses, history and
placement through the earlier projection. The key uses reduced h, never
original h₀. No graph coverage, soundness of the earlier projection
filters, numerical elimination or Ramsey threshold is assumed by
`Round17.once`. These graph and arithmetic tasks still remain for the
conditional exclusion. This package uses no shortcut from the route audit.

## What the kernel checks

* [Mask.lean](Mask.lean) defines the natural coordinates `Key.mk h a E D e j`.
  `live m x` means `m.testBit x = true` for arbitrary natural x. Theorems
  `subset_iff`, `disjoint_iff`, `live_union`, `live_inter` and `live_minus`
  give pointwise semantics. Subtraction uses XOR with the intersection,
  valid even without containment. `positions_exact` needs a proved size
  bound. The 128-bit reporting width is checked for **each** incoming mask
  in `scan`. `Block.removal_exact` transfers it to cuts. Whole-mask replay
  has no width cutoff.
* [Chain.lean](Chain.lean) checks all six coordinates of each `Removal`,
  a positive submask of the current remainder and the exact new remainder.
  A `Phase` carries the saved mask after its cuts. `replay_split` certifies
  every prefix. `chain_balance` gives a per-bit conservation law for every
  query key, and `chain_once` specializes it to a zero remainder. Repeated
  labels are allowed. Repeated bits are rejected.
* [Table.lean](Table.lean) exposes `Valid`, `Closed` and `Joined`. The last
  relates separately presented inputs, cuts and residuals to a checked
  grouped table by three list permutations. `Joined.permute` allows each
  list to be reordered independently with multiplicity preserved.
  `Joined.unique`, `Joined.noOrphan`, `Joined.remaining`, `Joined.balance`
  and `Joined.leftover` give unique input keys, containment, exact nonzero
  outputs and pointwise equality. `Joined.once` handles terminal joins.
* [Block.lean](Block.lean) checks consecutive chunks of at most 96 keys by
  kernel reduction. Strictly increasing integer ranks suffice for uniqueness.
  Equal keys necessarily have equal ranks. No injectivity premise on the
  base-256 formula is needed. `Block.append` proves separation across
  adjacent half-open rank intervals and adds exact lengths and weights.
  A balanced tree joins the chunks and the slices without scanning the
  whole ledger for every input. [Accounting.lean](Accounting.lean) proves
  that the weight equals the length of the duplicate-free point expansion.
* [Negative.lean](Negative.lean) checks duplicate bits, empty removals, a
  changed j, a missing case, an inserted hole, false final and intermediate
  residuals, duplicate inputs and a wrong row count. The mask containing
  only 80 and 82 rejects 81. Bit 350 passes unbounded replay and fails
  the 128-bit reporting guard. A changed label can leave the accounting
  valid even when an explicit realization refutes its `Obligation`.

## Extraction and checkpoints

The comparison revision is `e7c4798da4f158a6c5b6b55aa72b9a7f86573c89`.
The initial fetch was `eedfba756acb5a3a456ab20371acb92c81184b0b`.
The focused check used `1a1e02ef544f9eab4dfa55040f38fc74616ca258` plus this
directory. The intervening changes add the route audit, witness and H38 host packages.
The live, repaired ledgers under [by_high](../../order67_unified_interval/by_high/)
are the inputs. No history reconstruction or reversion is involved.

[Extract.py](Extract.py) verifies the compressed H39/Round17.csv.gz SHA-256
`306697cf17ff448cacfc17aded7ed00839643169dd35890c640f5e6d0bcdb0d6`
before decoding. It validates metadata, groups cuts by the full tuple,
replays against every saved residual, sorts keys and emits the exact
`Transfer.lean` and `H35.lean` through `H40.lean` literals. Each cut has its
own copy of the input coordinates from the removal ledger. It reproduces
the manuscript's canonical sorted decision digest
`25c8e6c853c6bfe69f4b88f0e6b5480a79026978ecfc9ba989f9ab7afe6ba44a`.

* H37 uses only Floor132, Mixed, Pure and Saturated from Removals.csv for
  the pilot. Its 23 keys have 537 bits at entry, of which 375 are removed
  earlier. `H37.transfer_eq` proves that the remaining rows, masks and
  labelled cuts are definitionally equal to the independently encoded
  pilot. `Transfer.totals` proves the four charges 112, 2, 37 and 11.
  The first key has 91 and 93 but lacks 92.
* H38 consumes the root, active28, overlap and spanning files in that order.
  `H38.stages` gives the three intermediate key/pair totals 714/6100,
  574/5319 and 55/619. `H38.charges` checks LINK128, LINK129, HOST28
  and HOST30 at 359, 177, 47 and 36.
* H39 splits at Through125 and Through126. `H39.last` checks 142/1394
  then 78/702. `H39.charges` gives 692 M126 and 202, 272, 228 Y127–Y129.
  The independent set audit checks that 414 of the 1,116 host-bound pairs
  already occur in the 692, leaving only 702 for that argument.

[Audit.py](Audit.py) reads the committed Lean row literals back as tuples,
independently parses CSV columns by header, expands binary strings to
sets, and compares every key, bit, stage, label and residual. For the
pilot it selects by membership in Transfer.csv, independently of the
extractor's label filter. The CSV parsing, hashes and the correspondence
of the literals to external files are outside Lean. Lean checks the actual
literals and all joins, with no generated proof assumption or external
decision procedure.

## Focused reproduction

From the repository root with LF sources, Python 3.11+ and Lean 4.33.1
on PATH, run

```bash
python3 -B order67_lean/partition/Verify.py
```

Set `LEAN` or use `--lean` to select a binary. The driver compiles
one slice at a time to limit peak memory. The driver checks the toolchain commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and the recorded Formal
Conjectures `9097e2f90e66` and Mathlib `0df444a360ea` pins against the
build manifest. Neither library is imported or required. The driver
regenerates into a temporary directory, requires byte equality, runs the
independent audit and builds only this package with a private LEAN_PATH.
[Diagnostics.lean](Diagnostics.lean) is a separate transitive axiom
consumer. The allowed set is `propext`, `Classical.choice`, `Quot.sound`.

The initial Linux benchmarks took 0.74 s for the 23-key data, 2.87 s for
a 96-key sample and 70.80 s for the complete H37 module with one compiler.

After a memory-related interruption during development the saved version
uses `noncomputable def` for large literal tables to avoid generating
executable code for the data. The constants unfold in the kernel.
The final serial check took 275.329 s, including the independent audit,
all 105 Round 17 chunks, the pilot, negative tests, consumer and 65
transitive axiom reports. All passed with the allowed set. Private objects
totalled 9,783,872 bytes. H37 took 59.807 s and H38 took 76.384 s.
The concurrent H34 prices commit `017b53b752c34917715621adb54ea3b174c80ce6`
left all checked files and inputs unchanged.
