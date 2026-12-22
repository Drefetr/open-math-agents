import Order67ThirteenHighElevenUniqueSmallHubTenTwoExteriorC2
import Order67ThirteenHighElevenUniqueSmallHubTenFullExterior
/-! No narrow marked ten exists at a unique small hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open Classical in
theorem rank_eleven_unique_small_hub_no_leaf_ten
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p ≤ 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvH : v ∈ H) (hv7 : spokes G H v = 7) (hvp : Bare G p v)
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10) (hWidth : (J ∩ H).card ≤ 4)
    (hLow : 5 ≤ bareContacts G (J \ H) v) : False := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  have hS : S.card + spokes G H p = 11 := by
    obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
    rw [hr] at h
    change S.card + spokes G H p = bareDegree G p at h
    omega
  have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
  have hPart : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
  have hWCard : W.card + S.card + 1 = 13 := by
    dsimp [W]
    rw [card_sdiff_of_subset hPart,card_insert_of_notMem hpS]
    omega
  have hWle : W.card ≤ 3 := by omega
  have hJInter : (J ∩ W).card ≤ 3 := (card_le_card inter_subset_right).trans hWle
  by_cases hpJ : p ∈ J
  · exact rank_eleven_unique_small_hub_no_leaf_ten_p_selected
      c hH hAlpha hpH hp11 hp2 hUnique hvH hv7 hvp hJ hJ10 hWidth hLow hpJ
  · have hCases : (J ∩ W).card = 0 ∨ (J ∩ W).card = 1 ∨
        (J ∩ W).card = 2 ∨ (J ∩ W).card = 3 := by omega
    rcases hCases with h0 | h1 | h2 | h3
    · have hDis : Disjoint J W := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)
      exact rank_eleven_unique_small_hub_no_leaf_ten_no_exterior
        c hH hAlpha hpH hp11 hp2 hUnique hvH hvp hJ hJ10 hWidth hLow hpJ hDis
    · by_cases hpEq : spokes G H p = 2
      · exact rank_eleven_unique_small_hub_no_leaf_ten_one_exterior_c2
          c hH hAlpha hpH hp11 hpEq hUnique hvH hvp hJ hJ10 hWidth hLow hpJ h1
      · have hWLost : (W \ J).card ≤ 1 := by
          have hh := card_sdiff_add_card_inter W J
          have heq : (W ∩ J).card = 1 := by simpa [inter_comm] using h1
          omega
        have hSelected : (J ∩ W).card ≤ 1 := by omega
        exact rank_eleven_unique_small_hub_no_leaf_ten_at_most_one_exterior
          c hH hAlpha hpH hp11 hp2 hUnique hvH hvp hJ hJ10 hWidth hLow hpJ hWLost hSelected
    · by_cases hpEq : spokes G H p = 2
      · exact rank_eleven_unique_small_hub_no_leaf_ten_two_exterior_c2
          c hH hAlpha hpH hp11 hpEq hUnique hvH hvp hJ hJ10 hWidth hLow hpJ h2
      · exact rank_eleven_unique_small_hub_no_leaf_ten_two_exterior_c1
          c hH hAlpha hpH hp11 (by omega) hUnique hvH hvp hJ hJ10 hWidth hLow hpJ h2
    · have hW3 : W.card = 3 := by
        have hh := card_le_card (inter_subset_right : J ∩ W ⊆ W)
        omega
      have hpEq : spokes G H p = 2 := by omega
      have hWJ : W ⊆ J := by
        have heq : J ∩ W = W := eq_of_subset_of_card_le inter_subset_right (by omega)
        intro x hx
        exact (mem_inter.mp (heq.symm ▸ hx)).1
      exact rank_eleven_unique_small_hub_no_leaf_ten_full_exterior
        c hH hAlpha hpH hp11 hpEq hUnique hvH hvp hJ hJ10 hWidth hLow hpJ hWJ
#print axioms rank_eleven_unique_small_hub_no_leaf_ten
end Erdos151.Order67
