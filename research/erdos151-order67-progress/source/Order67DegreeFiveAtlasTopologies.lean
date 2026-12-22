import Order67DegreeFiveAtlasOutsideHighDegree
import Order67RootCoverageGroup106Closed
import Order67RootCoverageGroup249
import Order67RootCoverageGroup250
import Order67RootCoverageGroup251
import Order67RootCoverageGroup306
import Order67RootCoverageGroup398Closed
import Order67RootCoverageGroup408
import Order67RootCoverageGroup409

/-! Identify the excluded rooted outside topologies in the shared atlas. -/
namespace Erdos151.Order67

open Finset SimpleGraph

private theorem degreeFiveAtlasOutside_eq {k : Fin 410} {rows : Array Nat} {B : SimpleGraph (Fin 8)}
    (hRows : (atlasLevel8Rows[k.val]?.getD #[]) = rows)
    (hAdj : ∀ i j, (atlasGraphOfRows (n := 8) rows).Adj i j ↔ B.Adj i j) :
    degreeFiveAtlasOutside k = B := by
  ext i j
  change (atlasGraphOfRows (n := 8) (atlasLevel8Rows[k.val]?.getD #[])).Adj i j ↔ B.Adj i j
  rw [hRows]
  exact hAdj i j

theorem degreeFiveAtlasOutside_106 : degreeFiveAtlasOutside 106 = RootCoverageGroup106.outside :=
  degreeFiveAtlasOutside_eq (rows := #[0, 224, 224, 224, 224, 30, 30, 30])
    (by decide +kernel) (by decide +kernel)

theorem degreeFiveAtlasOutside_249 : degreeFiveAtlasOutside 249 = RootCoverageGroup249.outside :=
  degreeFiveAtlasOutside_eq (rows := #[24, 224, 224, 225, 225, 30, 30, 30])
    (by decide +kernel) (by decide +kernel)

theorem degreeFiveAtlasOutside_250 : degreeFiveAtlasOutside 250 = RootCoverageGroup250.outside :=
  degreeFiveAtlasOutside_eq (rows := #[28, 224, 225, 225, 225, 30, 30, 30])
    (by decide +kernel) (by decide +kernel)

theorem degreeFiveAtlasOutside_251 : degreeFiveAtlasOutside 251 = RootCoverageGroup251.outside :=
  degreeFiveAtlasOutside_eq (rows := #[30, 225, 225, 225, 225, 30, 30, 30])
    (by decide +kernel) (by decide +kernel)

theorem degreeFiveAtlasOutside_306 : degreeFiveAtlasOutside 306 = RootCoverageGroup306.outside :=
  degreeFiveAtlasOutside_eq (rows := #[50, 193, 56, 196, 197, 197, 58, 58])
    (by decide +kernel) (by decide +kernel)

theorem degreeFiveAtlasOutside_398 : degreeFiveAtlasOutside 398 = RootCoverageGroup398.outside :=
  degreeFiveAtlasOutside_eq (rows := #[128, 224, 224, 224, 224, 30, 30, 31])
    (by decide +kernel) (by decide +kernel)

theorem degreeFiveAtlasOutside_408 : degreeFiveAtlasOutside 408 = RootCoverageGroup408.outside :=
  degreeFiveAtlasOutside_eq (rows := #[192, 224, 224, 224, 224, 30, 31, 31])
    (by decide +kernel) (by decide +kernel)

theorem degreeFiveAtlasOutside_409 : degreeFiveAtlasOutside 409 = RootCoverageGroup409.outside :=
  degreeFiveAtlasOutside_eq (rows := #[224, 224, 224, 224, 224, 31, 31, 31])
    (by decide +kernel) (by decide +kernel)

/-- The indices excluded by the outside degree bound or a closed topology argument. -/
def degreeFiveFirstExcludedAtlasIndices : Finset (Fin 410) :=
  degreeFiveHighDegreeAtlasIndices ∪ {106, 250, 251, 398, 408, 409}

theorem degreeFiveFirstExcludedAtlasIndices_card :
    degreeFiveFirstExcludedAtlasIndices.card = 14 := by decide +kernel

theorem degreeFiveInitialAtlasCandidates_card :
    (univ \ degreeFiveFirstExcludedAtlasIndices).card = 396 := by
  simp [card_sdiff, degreeFiveFirstExcludedAtlasIndices_card]

theorem degree_five_initial_atlas_candidate
    {B : SimpleGraph (Fin 8)} [DecidableRel B.Adj]
    (hBound : ∀ i, (univ.filter (B.Adj i)).card ≤ 5)
    (h106 : ¬ Nonempty (B ≃g RootCoverageGroup106.outside))
    (h250 : ¬ Nonempty (B ≃g RootCoverageGroup250.outside))
    (h251 : ¬ Nonempty (B ≃g RootCoverageGroup251.outside))
    (h398 : ¬ Nonempty (B ≃g RootCoverageGroup398.outside))
    (h408 : ¬ Nonempty (B ≃g RootCoverageGroup408.outside))
    (h409 : ¬ Nonempty (B ≃g RootCoverageGroup409.outside))
    {i : Fin 410} (hIso : Nonempty (B ≃g degreeFiveAtlasOutside i)) :
    i ∈ univ \ degreeFiveFirstExcludedAtlasIndices := by
  refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
  intro hExcluded
  rcases mem_union.mp hExcluded with hHigh | hSmall
  · exact degree_five_atlas_high_degree_not_iso B hBound hHigh hIso
  · simp only [mem_insert, mem_singleton] at hSmall
    rcases hSmall with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h106 (degreeFiveAtlasOutside_106 ▸ hIso)
    · exact h250 (degreeFiveAtlasOutside_250 ▸ hIso)
    · exact h251 (degreeFiveAtlasOutside_251 ▸ hIso)
    · exact h398 (degreeFiveAtlasOutside_398 ▸ hIso)
    · exact h408 (degreeFiveAtlasOutside_408 ▸ hIso)
    · exact h409 (degreeFiveAtlasOutside_409 ▸ hIso)

end Erdos151.Order67
