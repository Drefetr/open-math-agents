import Order67PEmptySixMixedBare
import Order67PEmptySevenMixedPair

/-! The unique omitted hub in a five-hub bare mixed terminal. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_bare_mixed_five_geometry
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hJ : G.IsIndepSet J) (huJ : u ∉ J) (hv : v ∈ J ∩ H) (hv8 : spokes G H v ≠ 8)
    (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    (J ∩ U).card = 5 →
    U \ J = {u} ∧ G.IsIndepSet U ∧
      (U.filter (Bare G v)) = {u} ∧
      (∀ x ∈ J ∩ H, x ≠ v → bareContacts G U x = 0) := by
  intro U hk
  have hU6 : U.card = 6 := hCount
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hvH := (mem_inter.mp hv).2
  have hUV := noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes
    hAlpha hP hu hu8 hvH huv
  have hO : U \ J = {u} := by
    have hPart := card_sdiff_add_card_inter U J
    rw [inter_comm U J,hk,hU6] at hPart
    have hh : ({u} : Finset (Fin 67)) ⊆ U \ J := singleton_subset_iff.mpr (mem_sdiff.mpr ⟨huU,huJ⟩)
    exact (eq_of_subset_of_card_le hh (by rw [card_singleton]; omega)).symm
  have hNoU (x : Fin 67) (hx : x ∈ J) (y : Fin 67) (hyU : y ∈ U) (hxy : G.Adj x y) :
      y = u := by
    have hy : y ∈ U \ J := mem_sdiff.mpr ⟨hyU,fun hy => hJ hx hy hxy.ne hxy⟩
    rw [hO] at hy
    exact mem_singleton.mp hy
  refine ⟨hO,?_,?_,?_⟩
  · intro x hx y hy hne hxy
    have hxJ : x ∈ J := by
      by_contra hxJ
      have hu : x ∈ U \ J := mem_sdiff.mpr ⟨hx,hxJ⟩
      rw [hO] at hu
      have hxu := mem_singleton.mp hu
      have hyv := hUV y (mem_filter.mp hy).1 (hxu ▸ hxy)
      exact hv8 (hyv ▸ (mem_filter.mp hy).2)
    have hyu := hNoU x hxJ y hy hxy
    have hxv := hUV x (mem_filter.mp hx).1 (hyu ▸ hxy.symm)
    exact hv8 (hxv ▸ (mem_filter.mp hx).2)
  · ext y
    simp only [mem_filter,mem_singleton]
    refine ⟨fun h => hNoU v (mem_inter.mp hv).1 y h.1 h.2.1,?_⟩
    rintro rfl
    exact ⟨huU,⟨huv.1.symm,fun ⟨z,hvz,huz⟩ => huv.2 ⟨z,huz,hvz⟩⟩⟩
  · intro x hx hxv
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyU,hxy⟩ := mem_filter.mp hy
    have hyu := hNoU x (mem_inter.mp hx).1 y hyU hxy.1
    exact hxv (hUV x (mem_inter.mp hx).2 (hyu ▸ hxy.1.symm))

#print axioms noP_six_bare_mixed_five_geometry
end Erdos151.Order67.ThirteenHighThirteen