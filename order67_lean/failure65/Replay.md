# Replaying the eleven-position computation

The Lean chain reads no output from this replay. The exception list in `Codes.lean` comes from the same archived data. The calculation tests the historical numerical argument and identifies the graph coverage that a full Lean proof must supply.

## Commands from the repository root

Use Git with both base commits named in the manuscript, Python 3.11 or newer with assertions enabled, and g++ with C++17 and unsigned 128-bit arithmetic. The first command reads the archived list of exceptions. The second regenerates that list, then performs the same seed and mask checks. The third also checks a relaxation of the preliminary screens.

```bash
python3 -B order67_lean/failure65/replay.py
python3 -B order67_lean/failure65/replay.py --geng /absolute/path/to/geng --jobs 3
python3 -B order67_lean/failure65/replay.py --relaxed
```

For the full run I built [nauty 2.8.9](https://pallini.di.uniroma1.it/nauty2_8_9.tar.gz) outside the checkout with `./configure && make geng`. The distribution SHA-256 was `c97ab42bf48796a86a598bce3e9269047ca2b32c14fc23e07208a244fe52c4ee`. The driver streams 16 nonoverlapping shards of `geng -q -k 11` through the historical `order67_exchange45/exchange.cpp` in census mode. Only the optional census runs multiple shards concurrently. The default is serial.

The driver verifies the manuscript bundle, fetches it into a private temporary Git repository with read-only access to the current object store, checks the Round 17 commit `1a9cb153674c52b2dcffd1f548fa3be8e15a7915` and extracts only nine files. The `FILES` dictionary pins SHA-256 for every source and input, including transitive imports. All paths in the discussion below refer to that commit. Write `C` for `order67_unified_interval/critical_transfer`. The link and price sources are under `order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30`.

## Results

With Python 3.12.16 and g++ 14.2.0, the archived-list run took 37.37 s. The full three-worker run, including seed regeneration, took 213.09 s. Both timings were measured on a shared host.

The fresh enumeration visited 138,892,304 graphs. Its 1,001 remaining codes agreed as a multiset with `order67_exclude45/residual11_exc.txt`. The file digest was `79a3940a54df6b9b96455d74e075d03688181db685a2401d76761e2e09d8ef6e`. The external C++ checker discards a graph only after checking a successful choice of heads. The search limits may keep graphs admitting a choice.

A one-bit mutation of the first code from 16885148359826432 to 16885148359826433 in a temporary copy triggered the digest assertion in `Eleven.py` before scoring.

The unmodified `C/round3/Seeds.py` emitted 393 eight-link and 6,198 nine-link rows, with combined SHA-256 `8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a`. The unmodified `C/round11/Eleven.py` counted 386 and 2,637 projected signatures, respectively. At most five positions in an eight-signature were light. Exactly two graph and light-mask pairs remained at cost at most 64.

| W code | Light mask | Edges of W | Minimum contacts | Minimum edges of X | Cost |
| --- | --- | --- | --- | --- | --- |
| 14618999051441344 | 254 | 33 | 27 | 4 | 64 |
| 8910291703110856 | 694 | 33 | 27 | 4 | 64 |

An edge with endpoints `i < j` is bit `j*(j-1)/2+i` in the code. Light positions are set bits of the mask. Each actual graph at this budget must attain all three minima simultaneously.

## What must be connected to a graph

1. **Head coverage.** Given any K₄-free induced W of size eleven, find a choice satisfying `HeadChoice` or a bijection to a listed code. The census relies on the completeness of nauty's isomorphism generation and on the C++ checks of successful choices. The transfer from heads to a prescribed colouring is in `Head.lean`. For W of size at most ten the separate sources are `order67_exclude46/Order67Exclude46.md` §3 and `C/round3/Local.md`. In Lean, padding by isolates lets us reuse the same eleven-position census. Both dense exceptions are then handled in the 64-edge range by `ten_extension`.
2. **Root coverage.** Take an actual outside root of degree eight or nine in the minimal failing subgraph. Its link is triangle-free, has minimum degree two and admits no split leaving at most one uncut edge. The historical `MaxLink.cpp` and `TenLinks.cpp` generate maximal triangle-free parents and delete edges, stopping on a failed cut or minimum-degree test. This gives 7 and 61 unmarked links. One must also prove that marking only outside degree-eight neighbours as light gives a surviving seed, up to relabelling.
3. **Local tests.** In `C/round3/Path19.md`, the two-star argument uses `Pair4Cert.ambient_pair4` from `Order67Generalisation14DegreeEightProof.lean`. Its local function `d` agrees with the original colouring away from the two centres. The four-star argument uses `Order67G11CoreDiamond.lean` and `Diamond.assemble` in `Order67G11CoreDiamondColour.lean`. Each application of `add` leaves pairs outside the new star fixed. Those public critical-core statements assume an unrestricted obstruction. All restored centres must belong to W. The new `patch` and `Critical.obstruct` show exactly how to reuse a construction retaining the outside equality. The reduced screen experiment below avoids a separate diamond test.
4. **Further pruning.** The triangle, pair and endpoint tests in `TenPrice.md` are used as in `C/round4/Path20.md`, `C/round5/Path26.md` and `simultaneous_selection/transition/No13.md` under `order67_unified_interval`. In the triangle test delete the light-light edge and vary the three outside stars. For a pair, delete the outside root and vary two light stars while keeping the old pattern among the options. For the endpoint test vary only the outside root and its light neighbour. The minimal failure provides the initial prescribed colourings. No operation may change an edge with both endpoints in X. The seed generator uses the local price and forbidden-label screens, but the eleven-position replay reads only adjacency and the heavy mask. It uses no later path, order or exterior restrictions.
5. **Signatures and costs.** Inside a root link the X positions are heavy and contain an edge after the enlargement step. Removing them leaves a multiset of triples giving light status, internal degree and light-neighbour count. In W these last two numbers at position j of root i are the common-W and common-light counts of ij. The fourth coordinate used in matching counts common X neighbours and agrees across ij. Thus a genuine row survives every iteration of the two-end support test. If a nonlight vertex has W-degree at most seven and no nine-signature, it needs at least one more contact than the degree-nine bound. If all could have degree nine but joint matching fails, some degree must increase. The two extra charges are applied in disjoint cases. The Lean proof now checks the projected table consequences, the crossing charges and all listed codes under `StarCoverage`. It applies the four-edge bound first, so only a single mask needs common-X matching. See [README.md](README.md).

## Reducing the local coverage work

The `--relaxed` run first regenerates the unmodified source data. It then creates a second temporary script from the hash-checked `Seeds.py`. It drops the score cutoff, the nine-root forbidden-label cutoff, the preliminary light-light and diamond conditions at an eight-root, and `P.impossible` on triangles. It keeps the degree-at-most-four limit on light positions, the blocked-colouring and pair sieve, and the four-common-neighbour endpoint test. All 6,591 output lines, including the extra fields ignored by the Lean projection, agree byte for byte.

Thus a future proof can focus on the relaxed generator. In `TenPrice.options` the loop still only tries one or two common neighbours besides the root. The lower and upper bounds now follow from `Critical.two` and `Critical.light_codegree`. The semantic pair and endpoint tests are proved in `Pair.lean` and `Endpoint.lean`. The transfer to the finite routines and exhaustive link coverage are open. A direct proof that the actual projected rows are covered would also suffice. The numerical comparison by itself establishes none of these graph statements.
