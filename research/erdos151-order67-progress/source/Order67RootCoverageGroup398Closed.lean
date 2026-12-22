import Order67RootCoverageGroup398AllOld
import Order67RootCoverageGroup398HotLayouts

/-! Ambient exclusion of topology 398 in the zero-mark degree-five branch. -/
namespace Erdos151.Order67.RootCoverageGroup398

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows Witnesses graph neighbors spokeDeficit)
open RootCoverageAmbient (Bounds degreeSixLabel)

theorem sorted_ambient_impossible {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}
    (h : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hSorted : Monotone (rootMaskCode ∘ rows)) (hRoot : (degreeSixLabel outside rows spokes).grade 13 = 10)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) : False := by
  obtain ⟨T, rank, hn⟩ := RootCoverageAmbient.ambient_witnesses outside h bounds hSorted hRoot hInd hLocal hSize
  let selected := fun side : Bool => highLabels emb (if side then T else K)
  change Witnesses outside rows selected rank at hn
  obtain ⟨hOmit, hB, hTwo, hAll⟩ := actual_global_all_old h bounds hn rfl hInd hLocal hSize
  let d := fun v => 7 - spokes v
  have hBudget : globalPrice rows (selected false) d ≤ 4 := actual_global_price h bounds hInd hLocal hSize
  have hD (i : Vertex) : spokeDeficit (neighbors outside rows i).card ≤ d i :=
    Nat.sub_le_sub_left (bounds.spokes_le_cap outside i) _
  by_cases hCold : ∀ i : Old, (rows i).card = 1 → 1 ≤ d (oldVertex i)
  · exact all_old_rows_cold_impossible hn d hOmit hB hTwo hAll hBudget hD hCold
  · push_neg at hCold
    obtain ⟨i, hi, hSmall⟩ := hCold
    have hSpokes : spokes (oldVertex i) = 7 := by
      have hUpper := bounds.zeroMark (oldVertex i)
      change 7 - spokes (oldVertex i) < 1 at hSmall
      omega
    have hTriple := singleton_hot_triple h bounds (optimistic_geometry hn) hi hSpokes
    exact all_old_hot_layout_impossible h bounds hn hRoot hOmit hB hAll hTwo hBudget hTriple

theorem no_ambient_of_outside_iso {C : SimpleGraph Outside} [DecidableRel C.Adj]
    (iso : C ≃g outside) {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}
    (h : DegreeSixAmbient G emb (degreeSixLabel C rows spokes)) (bounds : Bounds C rows spokes)
    (hRoot : (degreeSixLabel C rows spokes).grade 13 = 10)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) : False := by
  obtain ⟨_, _, _, hSorted, hAmbient, hBounds, _, hRoot'⟩ :=
    RootCoverageAmbient.ambient_to_sorted outside iso h bounds hRoot
  exact sorted_ambient_impossible hAmbient hBounds hSorted hRoot' hInd hLocal hSize

theorem no_ambient {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}
    (h : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hRoot : (degreeSixLabel outside rows spokes).grade 13 = 10)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) : False :=
  no_ambient_of_outside_iso SimpleGraph.Iso.refl h bounds hRoot hInd hLocal hSize

end Erdos151.Order67.RootCoverageGroup398
