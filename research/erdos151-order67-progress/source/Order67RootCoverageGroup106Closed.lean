import Order67RootCoverageGroup106FourOld
import Order67RootCoverageGroup106FirstProfile
import Order67RootCoverageGroup106ThreeThree

/-! Ambient exclusion of topology 106 in the zero-mark degree-five branch. -/
namespace Erdos151.Order67.RootCoverageGroup106

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows Witnesses)
open RootCoverageAmbient (Bounds degreeSixLabel)
open RootCoverageGroup398 (oldSelected outsideSelected regular)

theorem sorted_ambient_impossible {n : Nat} {G : SimpleGraph (Fin n)} {emb : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}
    (h : DegreeSixAmbient G emb (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hSorted : Monotone (rootMaskCode ∘ rows)) (hRoot : (degreeSixLabel outside rows spokes).grade 13 = 10)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) : False := by
  obtain ⟨T, rank, hW⟩ := RootCoverageAmbient.ambient_witnesses outside h bounds hSorted hRoot hInd hLocal hSize
  let selected := fun side : Bool => highLabels emb (if side then T else K)
  let S := selected false
  let O := oldSelected S
  let q := (chosenRegular S).card
  let d := fun v => 7 - spokes v
  change Witnesses outside rows selected rank at hW
  have hCfg : GlobalSupport rows S d := actual_global_support h bounds hInd hLocal hSize
  by_cases hAll : O = univ
  · by_cases h0 : (0 : Outside) ∈ outsideSelected S
    · exact no_all_old_zero_chosen h bounds hCfg hW hAll h0
    · exact no_all_old_zero_omitted h bounds hCfg hW hAll h0
  · have hO5 : O.card ≤ 5 := by simpa using card_le_univ O
    have hN : O.card ≠ 5 := fun he => hAll (O.eq_univ_of_card (by simpa using he))
    have hSmall : O.card < 5 := by omega
    obtain ⟨h0, hI3, hQmax⟩ := small_old_profile hCfg hSmall
    change 3 ≤ O.card at hI3
    change q ≤ 3 at hQmax
    by_cases hO4 : O.card = 4
    · exact no_four_old h bounds hCfg hO4
    · have hO3 : O.card = 3 := by omega
      by_cases hQ3 : q = 3
      · exact no_three_old_three_regular h bounds hCfg hO3 hQ3
      · have hQmin : 2 ≤ q := hCfg.twoRegular
        have hQ2 : q = 2 := by omega
        obtain ⟨R, hi, hq, he⟩ := reindex_ambient_exact h bounds hRoot hInd hLocal hSize
        change R.i = O.card at hi
        change R.q = q at hq
        change R.e = decide ((0 : Outside) ∈ outsideSelected S) at he
        exact no_first_profile R (hi.trans hO3) (hq.trans hQ2) (he.trans (decide_eq_true h0))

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

end Erdos151.Order67.RootCoverageGroup106
