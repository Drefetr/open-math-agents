import Order67PEmptyFourMissedTerminal
import Order67PEmptyFourTwelveFive

/-! Four eight-spoke highs exclude bare grade twelve. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_four_bare_grade_ne_twelve
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {v : Fin 67} (hv : v ∈ H) : bareDegree G v ≠ 12 := by
  intro hv12
  let U := H.filter fun y => spokes G H y = 8
  let A := ManyHigh.bareRow G v
  let c := spokes G H v
  let k0 := (A ∩ U).card
  have hA12 : A.card = 12 := (TwelveHighUpper.bare_row_card v).trans hv12
  have hAI : G.IsIndepSet A := TwelveHighUpper.bare_row_independent v
  have hvA : v ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hc4 : c ≤ 4 := noP_four_grade_twelve_spokes_le_four hG hNo14 hH hLow hSpokes hAlpha hP hCount hv hv12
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
  have hvX : v ∈ H \ U := mem_sdiff.mpr ⟨hv,fun h => hv8 (mem_filter.mp h).2⟩
  have hWidth : 4 ≤ c + k0 := by
    have hSub : (A ∩ H) \ U ⊆ (H \ U).erase v := by
      intro x hx
      obtain ⟨⟨hxA,hxH⟩,hxU⟩ := (mem_sdiff.mp hx).imp_left mem_inter.mp
      exact mem_erase.mpr ⟨fun h => hvA (h ▸ hxA),mem_sdiff.mpr ⟨hxH,hxU⟩⟩
    have hCap := card_le_card hSub
    rw [card_erase_of_mem hvX,card_sdiff_of_subset (filter_subset _ _),hH,hU4] at hCap
    have hPart := card_sdiff_add_card_inter (A ∩ H) U
    have he : (A ∩ H) ∩ U = A ∩ U := by ext x; simp only [U,mem_inter,mem_filter]; tauto
    rw [he] at hPart
    change _ + k0 = _ at hPart
    have hc := (ManyHigh.bare_row_cut (G := G) (H := H) v).1
    change (A ∩ H).card + c = bareDegree G v at hc
    omega
  have hRowFalse (h3 : 3 ≤ c) (h1 : k0 ≤ 1) : False := by
    have hf : 84 ≤ effective G A := effective_floor_at_local_twelve hG hNo14 hAI (hLocal h3) hA12
    have hm := noP_marked_non_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP
      hAI hv hv8 hvA hf
    change 84 + U.card + bareContacts G (A \ H) v + _ + _ ≤ 5 * A.card + 26 + 2 * k0 at hm
    rw [hU4,hRowC,hA12] at hm
    omega
  by_cases h0 : k0 = 0
  · exact hRowFalse (by omega) (by omega)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (A ∩ U).card by change 0 < k0; omega)
  obtain ⟨huA,huU⟩ := mem_inter.mp hu
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  have hvu := (mem_filter.mp huA).2
  have huv : Bare G u v := ⟨hvu.1.symm,fun ⟨x,hux,hvx⟩ => hvu.2 ⟨x,hvx,hux⟩⟩
  have hMiss (x : Fin 67) (hx : x ∈ (lows H).filter (Bare G u)) : ¬ G.Adj v x :=
    fun h => huv.2 ⟨x,(mem_filter.mp hx).2.1.symm,h.symm⟩
  obtain ⟨J,hJ,_,hvJ,huJ,h⟩ :=
    noP_four_missed_high_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount huH hu8 hv hMiss
  let d := ∑ x ∈ J ∩ H, (7 - spokes G H x)
  have hDef : 7 - c ≤ d := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hvJ,hv⟩)
  rcases h with h | h
  · obtain ⟨_,_,_,_,hD⟩ := h
    let k := (J ∩ U).card
    change d + 2 ≤ 2 * k at hD
    have hDis : Disjoint (J ∩ U) (A ∩ U) := disjoint_left.mpr fun x hx hy => by
      have hvx := (mem_filter.mp (mem_inter.mp hy).1).2.1
      exact hJ hvJ (mem_inter.mp hx).1 hvx.ne hvx
    have hh := card_le_card (union_subset inter_subset_right inter_subset_right :
      (J ∩ U) ∪ (A ∩ U) ⊆ U)
    rw [card_union_of_disjoint hDis,hU4] at hh
    change k + k0 ≤ 4 at hh
    exact hRowFalse (by omega) (by omega)
  · obtain ⟨_,_,_,_,_,hD⟩ := h
    change d + _ + _ = 0 at hD
    omega

#print axioms noP_four_bare_grade_ne_twelve
end Erdos151.Order67.ThirteenHighThirteen