# Eight-vertex triangle-free atlas certificate

## Reproduce the emitted data

The [numeric source](Order67TriangleFreeAtlasEightCertificate.json) contains nine levels (sizes 0 through 8) and the insertion witnesses for sizes 0 through 7. Use Python 3 to regenerate the 17 Lean data modules in a temporary directory.

```powershell
$regenerated = Join-Path ([System.IO.Path]::GetTempPath()) 'atlas-eight-regenerated'
python -B Order67TriangleFreeAtlasEight.py `
  --certificate Order67TriangleFreeAtlasEightCertificate.json `
  --output-dir $regenerated
```

The emitter writes `Order67TriangleFreeAtlasEightLevel0.lean` through `...Level8.lean` and `Order67TriangleFreeAtlasEightInsert0.lean` through `...Insert7.lean`. The level tables contain respectively `1, 1, 2, 3, 7, 14, 38, 107, 410` representatives. The insertion tables contain `1, 2, 7, 19, 71, 235, 984, 4283` witness rows, 5,602 total. Each row stores the neighbor mask, child index, forward permutation, and inverse permutation.

The certificate contains only numeric data. The emitter takes both paths as command-line arguments. The following SHA-256 values identify the inputs.

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `Order67TriangleFreeAtlasEightCertificate.json` | 174,208 | `34af8f1489e88c26150dfe9b5522899722be075e136aaaf44cd0dcbe198104c3` |
| `Order67TriangleFreeAtlasEight.py` | 3,760 | `81a19a58051ad2dc8a1d91947e39ec7767815f7a882e6d1853722906aa37147b` |

The regenerated data files were compared byte-for-byte with the proof inputs; all 17 matched.

## Lean proof entry points

The proof was checked with Lean `4.33.1`, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Build the data modules before their importing check modules.

- `Order67TriangleFreeAtlasEight.lean` and `Order67TriangleFreeAtlasEightStep1.lean` establish the initial covers through size 2.
- `Order67TriangleFreeAtlasFiniteCheck.lean` defines the packed graph, row-isomorphism, and parent mask-coverage checkers.
- `AtlasRawStep*.lean` contains 47 kernel-checked raw witness checks; `AtlasCoverageStep*.lean` contains 32 kernel-checked mask-coverage checks.
- `Order67TriangleFreeAtlasEightComplete.lean` composes these facts and the generic induction in `Order67TriangleFreeAtlasCoverage.lean`.

With the repository's Lean toolchain, the Mathlib libraries, and the built dependencies on `LEAN_PATH`, run the top-level check.

```powershell
lean -j1 Order67TriangleFreeAtlasEightComplete.lean
```

The complete module is 49,492 bytes with SHA-256 `5d9ff58e83ff822c43e8b8727ed63ddd49af9206bdc08c7c9a45a087812d5021`. The proof uses 79 raw and coverage check modules together with the atlas and its foundations.

## Checked claim

`Erdos151.Order67.every_triangle_free_fin8_is_atlas_representative` states that every simple triangle-free graph on `Fin 8` is isomorphic to `atlasGraphAt i` for some `i : Fin 410`. For each representative at size `n`, the mask checker proves that every independent neighbor mask of a new vertex appears in the insertion table. The raw checker proves each listed row's decoded child and permutation give the required insertion isomorphism. The generic deletion/insertion induction then establishes coverage at each size through 8.

The final theorem's `#print axioms` output is `[propext, Classical.choice, Quot.sound]`.
