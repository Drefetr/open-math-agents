import Order67PEmptyEightBareSinglesGrades
import Order67PEmptyEightMixedPurity

/-! All highs have pure ordinary rows, and double centres have only their two leaves among highs. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_bare_singles_purity
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    (∀ u ∈ U, bareContacts G H u = 1) →
    (∀ u ∈ U, ∀ v ∈ U, ¬Bare G u v) →
    a ∈ X → b ∈ X → Bare G a b → bareContacts G U a = 1 → bareContacts G U b = 1 →
    (∀ p ∈ X, p ≠ a → p ≠ b → bareContacts G U p = 2) →
    (∀ y ∈ H, ∀ z, G.Adj y z → Bare G y z) ∧
      (∀ p ∈ X, (H.filter (Bare G p)).card = 2) ∧
      (∀ p ∈ X, p ≠ a → p ≠ b → H.filter (Bare G p) = U.filter (Bare G p)) := by
  intro U X hOne hNo ha hb hab ha1 hb1 hD
  have hUH : U ⊆ H := filter_subset _ _
  have hType := noP_eight_bare_singles_centre_grades hG hNo14 hH hLow hSpokes hAlpha hP hCount
    hOne hNo ha hb hab ha1 hb1 hD
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (U.filter (Bare G a)).card from by
    change 0 < bareContacts G U a
    omega)
  obtain ⟨hdU,had⟩ := mem_filter.mp hd
  obtain ⟨hdH,hd8⟩ := mem_filter.mp hdU
  have haH := (mem_sdiff.mp ha).1
  have ha8 : spokes G H a ≠ 8 := fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨haH,h⟩)
  have hTriple := noP_eight_mixed_edge_forces_low_triple hG hNo14 hH hLow hSpokes hAlpha hP hCount
    hdH hd8 haH ha8 had.1.symm
  have hGrades (y : Fin 67) (hy : y ∈ H) : bareDegree G y ≤ 9 := by
    by_cases hyU : y ∈ U
    · exact noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hy (mem_filter.mp hyU).2
    · exact (hType y (mem_sdiff.mpr ⟨hy,hyU⟩)).1.le
  have hCountH (p : Fin 67) (hp : p ∈ X) : (H.filter (Bare G p)).card = 2 := by
    have hh := bareContacts_partition (G := G) (I := univ) (H := H) p
    rw [univ_inter] at hh
    change spokes G H p + bareContacts G H p = bareDegree G p at hh
    obtain ⟨h9,h7⟩ := hType p hp
    change bareContacts G H p = 2
    omega
  refine ⟨?_,hCountH,?_⟩
  · intro y hy z hyz
    by_cases hyU : y ∈ U
    · have hy8 := (mem_filter.mp hyU).2
      by_cases hzH : z ∈ H
      · obtain ⟨p,hp,_,hyp⟩ := noP_eight_zero_pair_leaf_row hUH hOne hNo hyU
        have he := noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
          hy hy8 (mem_sdiff.mp hp).1 hyp z hzH hyz
        exact he.symm ▸ hyp
      · exact noP_eight_spoke_low_purity hG hNo14 hH hLow hSpokes hAlpha hP y hy hy8 z hzH hyz
    · obtain ⟨h9,h7⟩ := hType y (mem_sdiff.mpr ⟨hy,hyU⟩)
      exact noP_eight_mixed_nine_seven_pure_of_low_triple hG hNo14 hH hLow hSpokes hAlpha hP hCount
        hGrades hTriple hy h9 h7 z hyz
  · intro p hp hpa hpb
    symm
    exact eq_of_subset_of_card_le (filter_subset_filter _ hUH) (by
      rw [hCountH p hp]
      exact (hD p hp hpa hpb).ge)

#print axioms noP_eight_bare_singles_purity
end Erdos151.Order67.ThirteenHighThirteen
