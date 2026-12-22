import Order67PEmptyFewHubsMaximum
import Order67PEmptySixInitial

/-! Five eight-spoke highs exclude bare degree twelve. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_five_bare_grade_ne_twelve
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    {v : Fin 67} (hv : v ∈ H) : bareDegree G v ≠ 12 := by
  intro hv12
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
  have hU5 : U.card = 5 := hCount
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
      hCount.le hJ hJ13 hv hvJ
    omega
  have hRowMark (hc3 : 3 ≤ c) : 84 + 5 + c ≤ 86 + 2 * k0 := by
    have hf : 84 ≤ effective G A := effective_floor_at_local_twelve hG hNo14 hAI (hLocal hc3) hA12
    have hb := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP hAI hv hvA hf
    change 84 + U.card + bareContacts G (A \ H) v + _ + _ + _ ≤
      5 * A.card + 26 + (if spokes G H v = 8 then 1 else 0) + 2 * k0 at hb
    rw [hU5,hRowC,hA12,if_neg hv8] at hb
    omega
  have hKpos : 0 < k0 := by
    by_contra hn
    have hEmpty : A ∩ U = ∅ := card_eq_zero.mp (by change ¬ 0 < (A ∩ U).card at hn; omega)
    have hvX : v ∈ H \ U := mem_sdiff.mpr ⟨hv,fun h => hv8 (mem_filter.mp h).2⟩
    have hSub : A ∩ H ⊆ (H \ U).erase v := by
      intro x hx
      obtain ⟨hxA,hxH⟩ := mem_inter.mp hx
      have hxU : x ∉ U := by
        intro h
        have hh : x ∈ A ∩ U := mem_inter.mpr ⟨hxA,h⟩
        rw [hEmpty] at hh
        exact notMem_empty _ hh
      exact mem_erase.mpr ⟨fun h => hvA (h ▸ hxA),mem_sdiff.mpr ⟨hxH,hxU⟩⟩
    have hCap := card_le_card hSub
    rw [card_erase_of_mem hvX,card_sdiff_of_subset (filter_subset _ _),hH,hU5] at hCap
    have hc := (ManyHigh.bare_row_cut (G := G) (H := H) v).1
    change (A ∩ H).card + c = bareDegree G v at hc
    have hMark := hRowMark (by omega)
    omega
  obtain ⟨u,hu⟩ := card_pos.mp hKpos
  obtain ⟨huA,huU⟩ := mem_inter.mp hu
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  have hvu := (mem_filter.mp huA).2
  have huv : Bare G u v := ⟨hvu.1.symm,fun ⟨x,hux,hvx⟩ => hvu.2 ⟨x,hvx,hux⟩⟩
  obtain ⟨J,hJ,hJL,hvJ,huJ,hn10,hn13,ht,hr⟩ :=
    noP_eight_spoke_cone_terminal_keeps_high hG hNo14 hH hLow hSpokes hAlpha hP huH hu8 hv huv.1
  let S := J ∩ H
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let B := ∑ x ∈ J, bareDegree G x
  have hSwidth : S.card ≤ c + 1 := by
    have hSub : S ⊆ H \ A := by
      intro x hx
      obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨hxH,fun h => by
        have hvx := (mem_filter.mp h).2.1
        exact hJ hvJ hxJ hvx.ne hvx⟩
    have hWidth := card_le_card hSub
    have hPart := card_sdiff_add_card_inter H A
    rw [inter_comm H A,hH] at hPart
    have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) v).1
    change (A ∩ H).card + c = bareDegree G v at hCut
    omega
  have hKwidth : k + k0 ≤ 5 := by
    have hDis : Disjoint (J ∩ U) (A ∩ U) := Finset.disjoint_left.mpr fun x hx hy => by
      have hvx := (mem_filter.mp (mem_inter.mp hy).1).2.1
      exact hJ hvJ (mem_inter.mp hx).1 hvx.ne hvx
    have hSub : (J ∩ U) ∪ (A ∩ U) ⊆ U := union_subset inter_subset_right inter_subset_right
    have hh := card_le_card hSub
    rw [card_union_of_disjoint hDis,hU5] at hh
    exact hh
  have hK_S : k + 1 ≤ S.card := by
    have hvU : v ∉ U := fun h => hv8 (mem_filter.mp h).2
    have hSub : insert v (J ∩ U) ⊆ S := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_inter.mpr ⟨hvJ,hv⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩
    have hh := card_le_card hSub
    rw [card_insert_of_notMem (fun h => hvU (mem_inter.mp h).2)] at hh
    exact hh
  have hMark (f : ℕ) (hf : f ≤ effective G J) : f + 5 + r + δ ≤ 5 * J.card + 27 + 2 * k := by
    have hb := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP hJ huH huJ hf
    change f + U.card + r + δ + _ + _ ≤ 5 * J.card + 26 +
      (if spokes G H u = 8 then 1 else 0) + 2 * k at hb
    rw [hU5,if_pos hu8] at hb
    omega
  obtain ⟨hSoft,hHard⟩ := noP_raw_upper_from_grade_bounds (J := J)
    hG hNo14 hH hLow hSpokes hAlpha hP
  change B + k ≤ 5 * J.card + 5 * S.card + δ at hSoft
  change B + 3 * k ≤ 5 * J.card + 7 * S.card at hHard
  have hvS : v ∈ J ∩ H := mem_inter.mpr ⟨hvJ,hv⟩
  have hRaw (f : ℕ) (hf : f ≤ effective G J) : f + (r - 1) ≤ B :=
    cone_terminal_raw_ge_floor_add_retained hJ huJ hvS huv hf
  change S.card + 17 ≤ 2 * J.card at ht
  change 17 ≤ J.card + r at hr
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hJL h
    have hb := hMark 63 hf
    have hd := hRaw 63 hf
    by_cases he : k = 0 <;> omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hJL h
    have hb := hMark 74 hf
    have hd := hRaw 74 hf
    by_cases he : c ≤ 3
    · omega
    · have hk0 := hRowMark (by omega)
      omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hJL h
    have hb := hMark 84 hf
    by_cases he : c ≤ 3
    · omega
    · have hk0 := hRowMark (by omega)
      omega
  · have hRet := noP_few_hubs_maximum_retains_at_most_one hG hNo14 hH hLow hSpokes hAlpha hP
      hCount.le hJ h huH huJ
    change r ≤ 1 at hRet
    omega

#print axioms noP_five_bare_grade_ne_twelve
end Erdos151.Order67.ThirteenHighThirteen
