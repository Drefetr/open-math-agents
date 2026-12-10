import Order67PEmptySixMixedLowTriple


/-! The bare high spokes of an inactive grade-ten six-spoke center. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_six_mixed_inactive_ten_six_high_spokes
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {v w : Fin 67} (hv : v ∈ H) (hv8 : spokes G H v = 8)
    (hw : w ∈ H) (hw8 : spokes G H w ≠ 8) (hvw : G.Adj v w)
    {u : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6)
    (hb : bareDegree G u = 10)
    (hInactive : bareContacts G (H.filter (fun y => spokes G H y = 8)) u = 0) :
    ∀ x ∈ bareRow G u ∩ H, spokes G H x = 7 := by
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G u
  have hA10 : A.card = 10 := (bare_row_card u).trans hb
  have hAI : G.IsIndepSet A := bare_row_independent u
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hAI
  change EnlargementChain A J m at hChain
  obtain ⟨hSize,hLost,hGain⟩ := enlargement_chain_bounds hChain
  let S := J ∩ H
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  let B := ∑ x ∈ J, bareDegree G x
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hSL : S.card ≤ 4 + 2 * m := by
    change S.card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * m at hWidth
    omega
  have hR : 6 ≤ r + m := by
    let C := A \ H
    have hPart := card_sdiff_add_card_inter A H
    have hC6 : C.card = 6 := by change (A \ H).card = 6; omega
    have hLoss : (C \ J).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : C ⊆ A))).trans hLost
    have hPartC := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hxC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have hLe : (C ∩ J).card ≤ r := card_le_card hSub
    omega
  have hAllR : 10 ≤ bareContacts G J u + m := by
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := by
      intro x hx
      obtain ⟨hxA,hxJ⟩ := mem_inter.mp hx
      exact mem_filter.mpr ⟨hxJ,(mem_filter.mp hxA).2⟩
    have hLe : (A ∩ J).card ≤ bareContacts G J u := card_le_card hSub
    omega
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < r)
  have hCenter := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hCenter
  change effective G J + (bareContacts G J u - 2) ≤ B at hCenter
  have hU6 : U.card = 6 := hCount
  have hMark (f : ℕ) (hf : f ≤ effective G J) :
      f + 6 + r + δ ≤ 5 * J.card + 26 + 2 * k := by
    have hm := noP_marked_non_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP
      hJ hu (by omega : spokes G H u ≠ 8) huJ hf
    change f + U.card + r + δ + _ ≤ 5 * J.card + 26 + 2 * k at hm
    omega
  have hA0 : A ∩ U = ∅ := by
    apply card_eq_zero.mp
    change ((univ.filter (Bare G u)) ∩ U).card = 0
    have he : (univ.filter (Bare G u)) ∩ U = U.filter (Bare G u) := by ext x; simp [and_comm]
    rw [he]
    exact hInactive
  have hK : k ≤ 2 * m := by
    have hSub : J ∩ U ⊆ J \ A := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      refine mem_sdiff.mpr ⟨hxJ,fun hxA => ?_⟩
      have hh : x ∈ A ∩ U := mem_inter.mpr ⟨hxA,hxU⟩
      rw [hA0] at hh
      exact notMem_empty x hh
    exact (card_le_card hSub).trans hGain
  have hHigh (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x ≤ 9 + (7 - spokes G H x) := by
    have hxH := (mem_inter.mp hx).2
    have h10 := noP_six_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
    have hs := hSpokes x hxH
    by_cases h7 : spokes G H x = 7
    · have hn10 : bareDegree G x ≠ 10 := noP_six_no_ten_seven hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH h7
      omega
    by_cases h8 : spokes G H x = 8
    · have h9 := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hxH h8
      omega
    omega
  have hHighSum := sum_le_sum hHigh
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hHighSum
  have hLowSum := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLowSum
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    have hm := hMark 63 hf
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have hm := hMark 74 hf
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have hm := hMark 84 hf
    have hk4 : k = 4 := by omega
    have hr4 : r = 4 := by omega
    have hDef : δ = 0 := by omega
    have hNewSub : J ∩ U ⊆ J \ A := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      refine mem_sdiff.mpr ⟨hxJ,fun hxA => ?_⟩
      have hh : x ∈ A ∩ U := mem_inter.mpr ⟨hxA,hxU⟩
      simp [hA0] at hh
    have hNew : J \ A = J ∩ U := (eq_of_subset_of_card_le hNewSub (by change _ ≤ k; omega)).symm
    have hEq : J \ H = (J \ H).filter (Bare G u) := by
      apply Subset.antisymm _ (filter_subset _ _)
      intro x hx
      obtain ⟨hxJ,hxH⟩ := mem_sdiff.mp hx
      have hxA : x ∈ A := by
        by_contra hn
        have hxNew : x ∈ J \ A := mem_sdiff.mpr ⟨hxJ,hn⟩
        rw [hNew] at hxNew
        exact hxH (mem_filter.mp (mem_inter.mp hxNew).2).1
      exact mem_filter.mpr ⟨hx,(mem_filter.mp hxA).2⟩
    have hLowWidth : (J \ H).card = 4 := by rw [hEq]; exact hr4
    intro x hx
    have hxJ : x ∈ J := by
      by_contra hh
      have hp : 0 < ((A ∩ H) \ J).card := card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,hh⟩⟩
      change S.card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * m at hWidth
      omega
    have hxH := (mem_inter.mp hx).2
    have hxU : x ∉ U := fun hh => by
      have hxEmpty : x ∈ A ∩ U := mem_inter.mpr ⟨(mem_inter.mp hx).1,hh⟩
      simp [hA0] at hxEmpty
    have hD := single_le_sum (s := S) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hxJ,hxH⟩)
    have hx8 : spokes G H x ≠ 8 := fun hh => hxU (mem_filter.mpr ⟨hxH,hh⟩)
    have hs := hSpokes x hxH
    change 7 - spokes G H x ≤ δ at hD
    omega
  · have hCap := noP_six_mixed_maximum_retains_at_most_one hG hNo14 hH hLow
      hSpokes hAlpha hP hCount hv hv8 hw hw8 hvw hJ h hu huJ
    change r ≤ 1 at hCap
    omega

#print axioms noP_six_mixed_inactive_ten_six_high_spokes
end Erdos151.Order67.ThirteenHighThirteen