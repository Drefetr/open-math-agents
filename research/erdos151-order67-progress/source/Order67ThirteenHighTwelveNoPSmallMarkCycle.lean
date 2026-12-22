import Order67ThirteenHighTwelveNoPSmallMarkTerminalBudget
import Order67ThirteenHighTwelveNoPMutualProbes

/-! Mutual selection of marked roots forces contradictory increases in the spoke deficit. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_small_mark_mutual_deficit
    {G : SimpleGraph (Fin 67)} {H J K : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hJ : G.IsIndepSet J) (hJLocal : OrdinaryLocal G J) (hJ12 : J.card = 12)
    (hJ7 : (J ∩ H).card = 7) (hJret : bareContacts G (J \ H) u = 5)
    (hK : G.IsIndepSet K) (huK : u ∈ K) (hK7 : (K ∩ H).card = 7)
    (hKGd : ∀ x ∈ K ∩ H, bareDegree G x = 9)
    (hCap : ∀ l ∉ K, l ∉ H → bareContacts G K l ≤ 2) :
    5 + (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤
      (J ∩ H.filter (fun x => spokes G H x = 8)).card + ∑ x ∈ K ∩ H, (7 - spokes G H x) := by
  let C := (lows H).filter (Bare G u)
  let R := J \ H
  let D := C \ R
  obtain ⟨hR,hR5,_,_,hBudget⟩ := rank_twelve_no_p_small_mark_terminal_incidence
    ctx hH hAlpha hP hu hu8 hJ hJLocal hJ12 hJ7 hJret
  have hPure := rank_twelve_no_p_grade_nine_terminal_purity_budget ctx hH hAlpha hP hGrade hK7 hKGd
  have hMut := DiscardedSpokes.mutual_capacity ctx hH hAlpha hP hu hu8 hR hK huK
  change ((K ∩ H).filter (PureAt G)).card ≤
    2 + D.card + (∑ l ∈ R, (bareContacts G H l - 1)) + (∑ l ∈ D, (bareContacts G K l - 2)) at hMut
  have hC8 : C.card = 8 := hu8
  have hD3 : D.card = 3 := by
    change (C \ R).card = 3
    rw [card_sdiff_of_subset (show R ⊆ C from hR),hC8,hR5]
  have hEx (l : Fin 67) (hl : l ∈ D) : bareContacts G K l - 2 = 0 := by
    have hlC : l ∈ C := (mem_sdiff.mp hl).1
    have hlBare := (mem_filter.mp hlC).2
    have hlK : l ∉ K := fun h => hK huK h hlBare.1.ne hlBare.1
    exact Nat.sub_eq_zero_of_le (hCap l hlK (mem_sdiff.mp (mem_filter.mp hlC).1).2)
  rw [hD3,sum_eq_zero hEx] at hMut
  change 3 + (∑ x ∈ J ∩ H, (7 - spokes G H x)) + (∑ l ∈ R, (bareContacts G H l - 1)) ≤ _ at hBudget
  omega

open Classical in
theorem rank_twelve_no_p_small_marks_no_bare_high_neighbour_of_grade_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hCount : (H.filter (fun x => spokes G H x = 8)).card ≤ 5) :
    ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ Bare G u v := by
  intro u hu hu8 v hv huv
  let U := H.filter (fun x => spokes G H x = 8)
  change U.card ≤ 5 at hCount
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hAllExcept (I : Finset (Fin 67)) (x : Fin 67) (hxU : x ∈ U) (hxI : x ∉ I)
      (hSize : (I ∩ U).card + 1 = U.card) : U \ I = {x} := by
    have hSub : ({x} : Finset (Fin 67)) ⊆ U \ I := singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hxU,hxI⟩)
    have hPart := card_sdiff_add_card_inter U I
    rw [inter_comm U I] at hPart
    exact (eq_of_subset_of_card_le hSub (by rw [card_singleton]; omega)).symm
  obtain ⟨J,hJ,hJLocal,hJ12,hJ7,huJ,_,hJret,hJGd,hJCap⟩ :=
    rank_twelve_no_p_grade_nine_marked_edge_terminal ctx hAlpha hGrade hu8 hv huv
  obtain ⟨_,_,hJk,hJBudget,_⟩ := rank_twelve_no_p_small_mark_terminal_incidence ctx hH hAlpha hP
    hu hu8 hJ hJLocal hJ12 hJ7 hJret
  change (J ∩ U).card + 1 ≤ U.card at hJk
  change U.card + 2 + _ ≤ 2 * (J ∩ U).card at hJBudget
  have hJSize : (J ∩ U).card + 1 = U.card := by omega
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (J ∩ U).card by omega)
  obtain ⟨hwJ,hwU⟩ := mem_inter.mp hw
  obtain ⟨hwH,hw8⟩ := mem_filter.mp hwU
  have hw9 := hJGd w (mem_inter.mpr ⟨hwJ,hwH⟩)
  have hwHigh : 0 < bareContacts G H w := by
    obtain ⟨hCut,hEq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) w
    rw [hEq] at hCut
    omega
  obtain ⟨t,ht⟩ := card_pos.mp hwHigh
  obtain ⟨htH,hwt⟩ := mem_filter.mp ht
  obtain ⟨K,hK,hKLocal,hK12,hK7,hwK,_,hKret,hKGd,hKCap⟩ :=
    rank_twelve_no_p_grade_nine_marked_edge_terminal ctx hAlpha hGrade hw8 htH hwt
  obtain ⟨_,_,hKk,hKBudget,_⟩ := rank_twelve_no_p_small_mark_terminal_incidence ctx hH hAlpha hP
    hwH hw8 hK hKLocal hK12 hK7 hKret
  change (K ∩ U).card + 1 ≤ U.card at hKk
  change U.card + 2 + _ ≤ 2 * (K ∩ U).card at hKBudget
  have hKSize : (K ∩ U).card + 1 = U.card := by omega
  have huK : u ∈ K := by
    by_contra h
    have hDiff : u ∈ U \ K := mem_sdiff.mpr ⟨huU,h⟩
    rw [hAllExcept K w hwU hwK hKSize] at hDiff
    exact huJ ((mem_singleton.mp hDiff).symm ▸ hwJ)
  have hForward := rank_twelve_no_p_small_mark_mutual_deficit ctx hH hAlpha hP hGrade hu hu8
    hJ hJLocal hJ12 hJ7 hJret hK huK hK7 hKGd
      (fun l hl hlH => hKCap l hl (fun h => hlH (h.symm ▸ hwH)))
  have hBackward := rank_twelve_no_p_small_mark_mutual_deficit ctx hH hAlpha hP hGrade hwH hw8
    hK hKLocal hK12 hK7 hKret hJ hwJ hJ7 hJGd
      (fun l hl hlH => hJCap l hl (fun h => hlH (h.symm ▸ hu)))
  change 5 + (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤ (J ∩ U).card + _ at hForward
  change 5 + (∑ x ∈ K ∩ H, (7 - spokes G H x)) ≤ (K ∩ U).card + _ at hBackward
  omega

#print axioms rank_twelve_no_p_small_mark_mutual_deficit
#print axioms rank_twelve_no_p_small_marks_no_bare_high_neighbour_of_grade_nine
end Erdos151.Order67
