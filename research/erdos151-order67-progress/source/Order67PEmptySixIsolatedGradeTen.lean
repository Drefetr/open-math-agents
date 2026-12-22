import Order67PEmptySixNoMixedFive
import Order67PEmptyEightIsolatedBudget

/-! Enlargement alternatives for a degree-ten high with six isolated hubs. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_six_isolated_grade_ten_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y)
    {v : Fin 67} (hv : v ∈ H) (hv10 : bareDegree G v = 10) :
    let U := H.filter fun y => spokes G H y = 8
    let A := bareRow G v
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ v ∉ J ∧
      J \ A = J ∩ U ∧
      ((J.card = 12 ∧ spokes G H v = 4 ∧ (J ∩ U).card = 4 ∧
        bareContacts G (J \ H) v = 2 ∧ (∑ x ∈ J ∩ H, (7 - spokes G H x)) = 0 ∧
        ∀ x ∈ (H \ U).erase v, Bare G v x ∧ spokes G H x = 7 ∧ bareDegree G x = 8) ∨
       (J.card = 13 ∧ spokes G H v ≤ 5 ∧ (J ∩ U).card = 6 ∧
        bareContacts G (J \ H) v + (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤ 2)) := by
  intro U A
  let X := H \ U
  have hU6 : U.card = 6 := hCount
  have hUH : U ⊆ H := filter_subset _ _
  have hX7 : X.card = 7 := by
    change (H \ U).card = 7
    rw [card_sdiff_of_subset hUH,hH,hU6]
  have hv8 : spokes G H v ≠ 8 := fun he => by
    have h9 := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hv he
    omega
  have hvX : v ∈ X := mem_sdiff.mpr ⟨hv,fun he => hv8 (mem_filter.mp he).2⟩
  have hHighSub : A ∩ H ⊆ X.erase v := by
    intro y hy
    obtain ⟨hyA,hyH⟩ := mem_inter.mp hy
    have hvy := (mem_filter.mp hyA).2
    refine mem_erase.mpr ⟨hvy.1.ne.symm,mem_sdiff.mpr ⟨hyH,?_⟩⟩
    intro hyU
    exact hIso y hyH (mem_filter.mp hyU).2 v hv hvy.1.symm
  have hH6 := card_le_card hHighSub
  rw [card_erase_of_mem hvX,hX7] at hH6
  have hCut := (bare_row_cut (G := G) (H := H) v).1
  change (A ∩ H).card + spokes G H v = bareDegree G v at hCut
  have hv4 : 4 ≤ spokes G H v := by omega
  have hSizeA : A.card = 10 := (bare_row_card v).trans hv10
  obtain ⟨J,m,hJ,hLocal,hChain⟩ :=
    exists_ordinary_local_after_enlargements (bare_row_independent (G := G) v)
  change EnlargementChain A J m at hChain
  obtain ⟨hSize,hLost,hGain⟩ := enlargement_chain_bounds hChain
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  let r := bareContacts G (J \ H) v
  let k := (J ∩ U).card
  let δ := ∑ x ∈ J ∩ H, (7 - spokes G H x)
  have hR : spokes G H v ≤ r + m := by
    let C := A \ H
    have hPart := card_sdiff_add_card_inter A H
    have hC : C.card = spokes G H v := by change (A \ H).card = _; omega
    have hLoss : (C \ J).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : C ⊆ A))).trans hLost
    have hPartC := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G v) := by
      intro x hx
      obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hxC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have hLe : (C ∩ J).card ≤ r := card_le_card hSub
    omega
  have hvJ := omitted_of_positive_low_contacts hJ (show 0 < r by omega)
  have hSub : J ∩ U ⊆ J \ A := by
    intro x hx
    obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨hxJ,fun hxA =>
      hIso x (hUH hxU) (mem_filter.mp hxU).2 v hv (mem_filter.mp hxA).2.1.symm⟩
  have hk : k ≤ (J \ A).card := card_le_card hSub
  have hk6 : k ≤ 6 := (card_le_card inter_subset_right).trans_eq hU6
  have hMark (f : ℕ) (hf : f ≤ effective G J) :
      f + r + δ ≤ 5 * J.card + 14 + 3 * k := by
    have h := noP_isolated_marked_budget_by_count hG hNo14 hH hLow hSpokes hAlpha hP hIso hJ hv hvJ
    change effective G J + r + δ ≤ 5 * J.card + 2 * (13 - U.card) + 3 * k + _ at h
    rw [hU6,if_neg hv8] at h
    omega
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h
  · have hh := hMark 63 (effective_floor_at_local_ten hG hNo14 hJ hLocal h)
    omega
  · have hh := hMark 74 (effective_floor_at_local_eleven hG hNo14 hJ hLocal h)
    omega
  · have hh := hMark 84 (effective_floor_at_local_twelve hG hNo14 hJ hLocal h)
    have hk4 : k = 4 := by omega
    have hr2 : r = 2 := by omega
    have hc4 : spokes G H v = 4 := by omega
    have hd0 : δ = 0 := by omega
    have hNew : J \ A = J ∩ U := (eq_of_subset_of_card_le hSub (by omega)).symm
    have hOld := card_sdiff_add_card_inter J A
    rw [hNew,show (J ∩ U).card = 4 from hk4,h] at hOld
    have hLows : (J ∩ A) \ H = (J \ H).filter (Bare G v) := by
      ext x
      simp only [A,bareRow,mem_sdiff,mem_inter,mem_filter,mem_univ,true_and]
      tauto
    have hStay := card_sdiff_add_card_inter (J ∩ A) H
    rw [hLows] at hStay
    change r + ((J ∩ A) ∩ H).card = (J ∩ A).card at hStay
    have hRetain : (J ∩ A) ∩ H = A ∩ H := by
      apply eq_of_subset_of_card_le
      · exact fun x hx =>
          mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).2,(mem_inter.mp hx).2⟩
      · omega
    have hStar : A ∩ H = X.erase v := by
      apply eq_of_subset_of_card_le hHighSub
      rw [card_erase_of_mem hvX,hX7]
      omega
    refine ⟨J,hJ,hLocal,hvJ,hNew,Or.inl ⟨h,hc4,hk4,hr2,hd0,?_⟩⟩
    intro x hx
    have hxAH : x ∈ A ∩ H := hStar.symm ▸ hx
    obtain ⟨hxA,hxH⟩ := mem_inter.mp hxAH
    have hvx := (mem_filter.mp hxA).2
    have hxJA : x ∈ (J ∩ A) ∩ H := hRetain.symm ▸ hxAH
    have hxJ := (mem_inter.mp (mem_inter.mp hxJA).1).1
    have hδ := single_le_sum (s := J ∩ H) (f := fun y => 7 - spokes G H y)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hxJ,hxH⟩)
    change 7 - spokes G H x ≤ δ at hδ
    have hx8 : spokes G H x ≠ 8 :=
      fun he => (mem_sdiff.mp (mem_erase.mp hx).2).2 (mem_filter.mpr ⟨hxH,he⟩)
    have hx7 : spokes G H x = 7 := by have := hSpokes x hxH; omega
    have hRow : H.filter (Bare G x) = {v} := by
      apply Subset.antisymm
      · intro y hy
        obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
        by_cases hyv : y = v
        · exact mem_singleton.mpr hyv
        have hyX : y ∈ X := mem_sdiff.mpr ⟨hyH,fun hyU =>
          hIso y hyH (mem_filter.mp hyU).2 x hxH hxy.1.symm⟩
        have hyAH : y ∈ A ∩ H := hStar.symm ▸ mem_erase.mpr ⟨hyv,hyX⟩
        exact False.elim ((bare_row_independent (G := G) v) hxA
          (mem_inter.mp hyAH).1 hxy.1.ne hxy.1)
      · apply singleton_subset_iff.mpr
        exact mem_filter.mpr ⟨hv,⟨hvx.1.symm,fun ⟨y,hyx,hyv⟩ => hvx.2 ⟨y,hyv,hyx⟩⟩⟩
    have hOne : bareContacts G H x = 1 := by
      change (H.filter (Bare G x)).card = 1
      rw [hRow,card_singleton]
    obtain ⟨hcx,hex⟩ := bare_row_cut (G := G) (H := H) x
    exact ⟨hvx,hx7,by omega⟩
  · have hh := hMark 95 (effective_floor_at_independent_thirteen hNo14 hJ h)
    have hkExact : k = 6 := by omega
    exact ⟨J,hJ,hLocal,hvJ,(eq_of_subset_of_card_le hSub (by omega)).symm,
      Or.inr ⟨h,by omega,hkExact,by omega⟩⟩

#print axioms noP_six_isolated_grade_ten_terminal
end Erdos151.Order67.ThirteenHighThirteen
