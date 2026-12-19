# Exact reduced masks for active orders 26–33

The [round-four table](../round4/Reduced.csv.gz) stores extrema and the near mask only. Treating the interval between those extrema as a full mask would insert **1,705 unsupported record/X pairs**. [Wide.py](Wide.py) recovers each bit by a fixed-X search in the earlier joint integer relaxation. Under the imported hypotheses every graph supplies such an assignment. A satisfying assignment need not be a graph.

| Active order | Records | Allowed record/X pairs | Masks with gaps | Missing interior integers | Minimum X | Records admitting 77 |
|---:|---:|---:|---:|---:|---:|---:|
| 26 | 6,480 | 112,106 | 245 | 254 | 79 | 0 |
| 27 | 7,717 | 108,570 | 290 | 312 | 79 | 0 |
| 28 | 7,379 | 84,813 | 376 | 381 | 79 | 0 |
| 29 | 5,691 | 55,817 | 339 | 339 | 77 | 22 |
| 30 | 3,776 | 31,624 | 214 | 214 | 77 | 11 |
| 31 | 1,879 | 12,331 | 114 | 114 | 77 | 21 |
| 32 | 891 | 5,017 | 69 | 69 | 77 | 21 |
| 33 | 278 | 1,497 | 22 | 22 | 77 | 17 |
| All | 34,091 | 411,775 | 1,669 | 1,705 | 77 | 92 |

For example, the key (H,a,E,D,e,j) = (34,32,18,34,28,1) admits precisely X = 87 and 89. Its near mask is zero. X = 88 is impossible even though it is strictly between the two reported endpoints. In the 92 records admitting X = 77, H+a = 67 throughout.

## Why the fixed-X test applies

Work in the historical completed reduced noncolourable branch at revision `96ac27ea986b23e75eeb0a1afb66978af37bc26c`. On these active orders the [v2 join](../round3/v2/Refresh.py) carries all 34,457 [v1 rows](../round3/v1/Joint.csv.gz) unchanged. The [v3 join](../round3/v3/Transfer.py) applies its detailed contact tests only at order 25. For larger supports it removes exactly the 366 records at (a,E) = (31,16) by the [Stars implication](../round3/v3/README.md). [Round four](../round4/Join.py) preserves every other larger-support record. The verifier checks equality of complete v1, v2 and retained v3 rows, then matches each v3 key, minimum, maximum and near mask against round four. Its input contains no H = 42 record.

We use the [joint incidence search](../JointProof.md), [terminal partner prices](../Terminal.py) and [round-three Hall and crossing tests](../round3/README.md) as imported computer-assisted inputs. Keep the full six-key record. For each X from 77 through the original input ceiling, call the historical search with lower and upper targets both X. One assignment must satisfy the mixed, inactive and pure degree tests, the internal bare count, the rich incidence interval, the family box, the Hall and crossing inequalities and the applicable partner inequalities together. Passing two tests at different choices of a shared variable is insufficient.

The same-m comparisons apply here because the Hall and crossing restrictions depend only on (a,e,aa,u,c). The mixed-variable dominance and first defect of each parity are justified in [JointProof](../JointProof.md). At fixed X the slack parity is fixed. Terminal partner and final extra price costs are nondecreasing in rich incidences. The search may take their smallest feasible value at that assignment after checking every allowed internal bare count. None of this justifies reusing a minimizer as the entire support, or filtering the projected masks by an untested condition on a latent variable. Any finer specialist join must preserve those variables or weaken to a necessary condition at the shared key. Signed queries in particular have additional fixed assignments.

## Replay and cache check

From `integration/round5` choose a scratch output directory outside the checkout.

```sh
out=$(mktemp -d)
python3 -B Wide.py "$out"
```

The file `$out/Wide.csv.gz` has the six integer keys followed by Xmask. Decimal integer bit X represents allowance of X. Every row is nonempty. Its lowest and highest bits reproduce the two reported extrema. Bits 67–80 shifted down by 67 reproduce the old near field. SHA-256 of the uncompressed CSV is `7d28189e1e0c5929abf72f7e0926dae95052695ac77667ddd71d737311612932`.

The [packed data](Wide.dat.gz) contain seven NUL-separated ASCII sections. The newrules input uses donor, coverage and cap rules. Rules exclusive to H = 33 or 42 are irrelevant here. The prices, trueE and partner.lines sections keep the rows indexed by the surviving (a,E) combinations, rates uses (a,E,D), and next retains each selected record and its full family box with consecutive box indices. The final section contains the v1 joint Hall prices. The historical query and predecessor input files are empty for this reduced projection. All data are read as integers. The generated C++ prefix through the full search and configuration reads is checked byte for byte against the historical generated prefix by SHA-256. The record loop calls the original target search individually for every X, retaining even isolated successful bits.

For a check of the packed data against an existing historical layer directory, append `--layers /absolute/path/to/layers` to the command. To regenerate those layers, run the [round-three full driver](../round3/Replay.sh) on a fresh directory with all historical dependencies available. For example, from the same working directory run

```sh
layers=$(mktemp -d)
bash ../round3/Replay.sh --full "$layers"
python3 -B Wide.py "$out" --layers "$layers"
```

This verifies the required [layer digests](../Layer.sha256), generated source, partner and Hall prices, repacks the data and checks identity before computing the masks. A separate run with all price and rule rows left in place also reproduced the exact uncompressed CSV. No new Lean coverage is claimed.
