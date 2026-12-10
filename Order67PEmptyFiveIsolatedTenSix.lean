import Order67PEmptyFiveNoMixedIsolation
import Order67PEmptyEightIsolatedBudget

/-! Five ordinary-isolated hubs exclude grade-ten six-spoke centers. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_five_isolated_no_ten_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    {u : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6) (hb : bareDegree G u = 10) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G u
  have hA10 : A.card = 10 := (bare_row_card u).trans hb
  have hAI : G.IsIndepSet A := bare_row_independent u
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hAI
  obtain ⟨hSize,hLost,hGain⟩ := enlargement_chain_bounds hChain
  let S := J ∩ H
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  let B := ∑ x ∈ J, bareDegree G x
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change S.card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * m at hWidth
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
  have hU5 : U.card = 5 := hCount
  have hNoMixed (v : Fin 67) (hv : v ∈ H) (hv8 : spokes G H v = 8)
      (w : Fin 67) (hw : w ∈ H) (_hw8 : spokes G H w ≠ 8) : ¬ Bare G v w :=
    fun h => hIso v hv hv8 w hw h.1
  have hK : k ≤ 2 * m := by
    have hSub : J ∩ U ⊆ J \ A := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
      exact mem_sdiff.mpr ⟨hxJ,fun hxA => hIso x hxH hx8 u hu (mem_filter.mp hxA).2.1.symm⟩
    exact (card_le_card hSub).trans hGain
  have hMark (f : ℕ) (hf : f ≤ effective G J) : f + r + δ ≤ 5 * J.card + 16 + 3 * k := by
    have hh := noP_isolated_marked_budget_by_count hG hNo14 hH hLow hSpokes hAlpha hP hIso hJ hu huJ
    change effective G J + r + δ ≤ 5 * J.card + 2 * (13 - U.card) + 3 * k +
      (if spokes G H u = 8 then 2 else 0) at hh
    rw [hU5,if_neg (by omega : spokes G H u ≠ 8)] at hh
    omega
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
    have hDef : δ = 0 := by omega
    have hEach (x : Fin 67) (hx : x ∈ S) :
        bareDegree G x + (if x ∈ U then 1 else 0) ≤ 9 := by
      have hxH := (mem_inter.mp hx).2
      by_cases hxU : x ∈ U
      · have hx8 := (mem_filter.mp hxU).2
        have hX : bareContacts G H x = 0 := by
          apply card_eq_zero.mpr
          apply eq_empty_iff_forall_notMem.mpr
          intro y hy
          exact hIso x hxH hx8 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1
        obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) x
        simp [hxU]
        omega
      · have hxCap := hSpokes x hxH
        have hxNe : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
        have hh := single_le_sum (s := S) (f := fun y => 7 - spokes G H y)
          (fun _ _ => Nat.zero_le _) hx
        change 7 - spokes G H x ≤ δ at hh
        have hx7 : spokes G H x = 7 := by omega
        have h10 := noP_five_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
        have hn10 : bareDegree G x ≠ 10 := fun he =>
          noP_five_no_mixed_no_ten_seven hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed hxH hx7 he
        simp [hxU]
        omega
    have hSum := sum_le_sum hEach
    have hSel : S.filter (fun x => x ∈ U) = J ∩ U := by
      ext x
      simp only [S,U,mem_filter,mem_inter]
      tauto
    rw [sum_add_distrib,← sum_filter,hSel,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hSum
    change (∑ x ∈ S, bareDegree G x) + k ≤ S.card * 9 at hSum
    have hL := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul] at hL
    have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSplit
    rw [sdiff_inter_self_left] at hSplit
    have hPart := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hPart
    omega
  · have hMax := noP_few_hubs_maximum_retains_at_most_one hG hNo14 hH hLow hSpokes hAlpha hP
      hCount.le hJ h hu huJ
    change r ≤ 1 at hMax
    omega

#print axioms noP_five_isolated_no_ten_six
end Erdos151.Order67.ThirteenHighThirteen
