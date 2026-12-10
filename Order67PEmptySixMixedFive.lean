import Order67PEmptySixMixedFour

/-! Five-hub bare mixed terminals admit at most two grade-eight hubs. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_bare_mixed_five_exception_bound
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (huJ : u ∉ J) (hv : v ∈ J ∩ H)
    (huv : Bare G u v) (hn : J.card = 12) (ht : (J ∩ H).card = 7)
    (hr : bareContacts G (J \ H) u = 5) :
    let U := H.filter fun y => spokes G H y = 8
    (J ∩ U).card = 5 →
    (U.filter (fun y => bareDegree G y = 8)).card ≤ 2 := by
  intro U hk
  let E := U.filter fun y => bareDegree G y = 8
  let S := J ∩ H
  let B := ∑ x ∈ J, bareDegree G x
  have hU6 : U.card = 6 := hCount
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hO : U \ J = {u} := by
    have hPart := card_sdiff_add_card_inter U J
    rw [inter_comm U J,hk,hU6] at hPart
    have hEq : ({u} : Finset (Fin 67)) ⊆ U \ J := singleton_subset_iff.mpr (mem_sdiff.mpr ⟨huU,huJ⟩)
    exact (eq_of_subset_of_card_le hEq (by rw [card_singleton]; omega)).symm
  have hRoot : bareDegree G u ≠ 8 := by
    have hh : 0 < bareContacts G H u := card_pos.mpr ⟨v,mem_filter.mpr ⟨(mem_inter.mp hv).2,huv⟩⟩
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) u
    omega
  have hES : E ⊆ S := by
    intro x hx
    obtain ⟨hxU,hx8⟩ := mem_filter.mp hx
    refine mem_inter.mpr ⟨?_,(mem_filter.mp hxU).1⟩
    by_contra h
    have huE : x ∈ U \ J := mem_sdiff.mpr ⟨hxU,h⟩
    rw [hO] at huE
    exact hRoot (mem_singleton.mp huE ▸ hx8)
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ E then 1 else 0) + (if x ∈ U then 1 else 0) ≤ 10 := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxU : x ∈ U
    · have h9 := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP
        hxH (mem_filter.mp hxU).2
      by_cases hxE : x ∈ E
      · have h8 := (mem_filter.mp hxE).2
        simp [hxU,hxE,h8]
      · simp [hxU,hxE]
        omega
    · have hxE : x ∉ E := fun h => hxU (mem_filter.mp h).1
      simpa [hxU,hxE] using noP_six_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
  have hSF : S.filter (fun x => x ∈ E) = E := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hES h,h⟩⟩
  have hSU : S.filter (fun x => x ∈ U) = J ∩ U := by
    ext x
    simp only [S,mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,hSF,hSU,
    sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,mul_one,hk] at hSum
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hL := sum_le_sum (s := J \ H) fun x hx => hLow x (mem_sdiff.mp hx).2
  rw [sum_const,smul_eq_mul] at hL
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  change S.card = 7 at ht
  have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hn
  have hDown := cone_terminal_raw_ge_floor_add_retained hJ huJ hv huv hf
  change 84 + (bareContacts G (J \ H) u - 1) ≤ B at hDown
  change E.card ≤ 2
  omega

#print axioms noP_six_bare_mixed_five_exception_bound
end Erdos151.Order67.ThirteenHighThirteen
