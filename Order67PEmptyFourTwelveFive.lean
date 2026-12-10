import Order67PEmptyFewHubsMaximum
import Order67PEmptySixInitial

/-! Four eight-spoke highs exclude five low spokes at grade twelve. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_four_grade_twelve_spokes_le_four
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {v : Fin 67} (hv : v ∈ H) (hv12 : bareDegree G v = 12) : spokes G H v ≤ 4 := by
  let U := H.filter fun y => spokes G H y = 8
  let A := ManyHigh.bareRow G v
  let c := spokes G H v
  let k0 := (A ∩ U).card
  have hA12 : A.card = 12 := (TwelveHighUpper.bare_row_card v).trans hv12
  have hAI : G.IsIndepSet A := TwelveHighUpper.bare_row_independent v
  have hvA : v ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hc5 : c ≤ 5 := by
    have hh := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hv
    change bareDegree G v + c ≤ 17 at hh
    omega
  have hv8 : spokes G H v ≠ 8 := by change c ≠ 8; omega
  have hU4 : U.card = 4 := hCount
  have hRowC : bareContacts G (A \ H) v = c := by
    have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) v).1
    change (A ∩ H).card + c = bareDegree G v at hCut
    have hp := card_sdiff_add_card_inter A H
    have hEq : (A \ H).filter (Bare G v) = A \ H := by
      apply filter_eq_self.mpr
      intro x hx
      exact (mem_filter.mp (mem_sdiff.mp hx).1).2
    change ((A \ H).filter (Bare G v)).card = c
    rw [hEq]
    omega
  have hLocal (hc3 : 3 ≤ c) : OrdinaryLocal G A := by
    by_contra h
    obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hAI h
    have hJ13 : J.card = 13 := by rw [hStep.size,hA12]
    have hRet : c ≤ bareContacts G (J \ H) v + 1 := by
      let C := A \ H
      have hC : C.card = c := by
        have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) v).1
        change (A ∩ H).card + c = bareDegree G v at hCut
        have hh := card_sdiff_add_card_inter A H
        change (A \ H).card = c
        omega
      have hLose := (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : C ⊆ A))).trans hStep.lost
      change (C \ J).card ≤ 1 at hLose
      have hPart := card_sdiff_add_card_inter C J
      have hSub : C ∩ J ⊆ (J \ H).filter (Bare G v) := by
        intro x hx
        obtain ⟨⟨hxA,hxH⟩,hxJ⟩ := (mem_inter.mp hx).imp_left mem_sdiff.mp
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
      have hLe := card_le_card hSub
      change (C ∩ J).card ≤ bareContacts G (J \ H) v at hLe
      omega
    have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ
      (show 0 < bareContacts G (J \ H) v by omega)
    have hMax := noP_few_hubs_maximum_retains_at_most_one hG hNo14 hH hLow hSpokes hAlpha hP
      (by omega : U.card ≤ 5) hJ hJ13 hv hvJ
    omega
  change c ≤ 4
  by_contra! hc
  have hf : 84 ≤ effective G A := effective_floor_at_local_twelve hG hNo14 hAI (hLocal (by omega)) hA12
  let d := ∑ x ∈ A ∩ H, (7 - spokes G H x)
  have hm := noP_marked_non_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP
    hAI hv hv8 hvA hf
  change 84 + U.card + bareContacts G (A \ H) v + d + _ ≤ 5 * A.card + 26 + 2 * k0 at hm
  rw [hU4,hRowC,hA12] at hm
  have hk : k0 ≤ 4 := (card_le_card inter_subset_right).trans hU4.le
  obtain ⟨hSoft,_⟩ := noP_raw_upper_from_grade_bounds (J := A) hG hNo14 hH hLow hSpokes hAlpha hP
  change (∑ x ∈ A, bareDegree G x) + k0 ≤ 5 * A.card + 5 * (A ∩ H).card + d at hSoft
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) v).1
  change (A ∩ H).card + c = bareDegree G v at hCut
  have hCenter := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hAI hvA
  simp only [sdiff_empty] at hCenter
  change effective G A + (bareContacts G A v - 2) ≤ ∑ x ∈ A, bareDegree G x at hCenter
  have hRec : bareContacts G A v = 12 := by
    change (A.filter (Bare G v)).card = 12
    have he : A.filter (Bare G v) = A := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he,hA12]
  omega

#print axioms noP_four_grade_twelve_spokes_le_four
end Erdos151.Order67.ThirteenHighThirteen