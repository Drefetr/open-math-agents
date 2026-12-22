import Order67ThirteenHighTenSelectedMateFiveSpokeGivenSuccessorRound4
/-! A low-grade four-high row of a (9,5) vertex already dominates ordinarily. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_nine_five_low_high_sum_row_dominates_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    {y : Fin 67} (hy9 : bareDegree G y = 9) (hy5 : spokes G H y = 5)
    (hHighSum : (∑ x ∈ bareRow G y ∩ H, bareDegree G x) ≤ 35) :
    ∀ x ∉ bareRow G y, ∃ a ∈ bareRow G y, G.Adj x a := by
  let A := bareRow G y
  have hA9 : A.card = 9 := (bare_row_card y).trans hy9
  have hAind : G.IsIndepSet A := bare_row_independent y
  have hyA : y ∉ A := by intro h; exact (mem_filter.mp h).2.1.ne rfl
  have hCut := (Erdos151.Order67.ManyHigh.bare_row_cut (G := G) (H := H) y).1
  change (A ∩ H).card + spokes G H y = bareDegree G y at hCut
  have hAHigh : (A ∩ H).card = 4 := by omega
  have hALow : (A \ H).card = 5 := by
    have hh := card_sdiff_add_card_inter A H
    omega
  have hLowSum : (∑ a ∈ A \ H, bareDegree G a) ≤ 25 := by
    have hh := sum_le_sum (s := A \ H) (fun a ha => hLow a (mem_sdiff.mp ha).2)
    simpa [hALow,Nat.mul_comm] using hh
  have hSumSplit := sum_sdiff (f := bareDegree G) (show A ∩ H ⊆ A from inter_subset_left)
  rw [sdiff_inter_self_left] at hSumSplit
  have hARaw : (∑ a ∈ A, bareDegree G a) ≤ 60 := by
    change (∑ a ∈ A ∩ H, bareDegree G a) ≤ 35 at hHighSum
    omega
  intro x hxA
  by_contra hNo
  have hMiss : ∀ a ∈ A, ¬ G.Adj x a := by
    intro a ha hxa
    exact hNo ⟨a,ha,hxa⟩
  have hxy : x ≠ y := by
    intro he; subst x
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < A.card)
    exact hMiss a ha (mem_filter.mp ha).2.1
  let I := insert x A
  have hIind : G.IsIndepSet I := indep_insert_of_misses hAind hMiss
  have hI10 : I.card = 10 := by
    change (insert x A).card = 10
    rw [card_insert_of_notMem hxA,hA9]
  have hyI : y ∉ I := by simp [I,hyA,hxy.symm]
  have hYcontacts : 9 ≤ bareContacts G I y := by
    have hSub : A ⊆ I.filter (Bare G y) := by
      intro a ha
      exact mem_filter.mpr ⟨mem_insert_of_mem ha,(mem_filter.mp ha).2⟩
    have hh := card_le_card hSub
    change A.card ≤ bareContacts G I y at hh
    omega
  have hxGrade : bareDegree G x ≤ 9 := by
    by_cases hxH : x ∈ H
    · exact hGrade x hxH
    · have hh := hLow x hxH; omega
  change (∑ a ∈ bareRow G y, bareDegree G a) ≤ 60 at hARaw
  have hIraw : (∑ a ∈ I, bareDegree G a) ≤ 69 := by
    change (∑ a ∈ insert x A, bareDegree G a) ≤ 69
    rw [sum_insert hxA]
    omega
  have hLocal := ordinary_local_of_maximum_independent hIind (hI10.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_ten hG hNo14 hIind hLocal hI10
  have hRaw := bareDegree_sum_eq_effective_add_excess hIind
  have hOne := single_le_sum (s := univ \ I)
    (f := fun z => bareContacts G I z - 2) (fun _ _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨mem_univ y,hyI⟩)
  change 63 ≤ ∑ z ∈ univ \ I, min (bareContacts G I z) 2 at hFloor
  omega

open Classical in
theorem thirteen_ten_nine_five_low_high_sum_nonlocal_private_swap_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    {y : Fin 67} (hy9 : bareDegree G y = 9) (hy5 : spokes G H y = 5)
    (hHighSum : (∑ x ∈ bareRow G y ∩ H, bareDegree G x) ≤ 35)
    (hNonlocal : ¬ OrdinaryLocal G (bareRow G y)) :
    ∃ a ∈ bareRow G y, ∃ x z,
      OrdinaryPrivateAt G (bareRow G y) a x ∧
      OrdinaryPrivateAt G (bareRow G y) a z ∧ x ≠ z ∧ ¬ G.Adj x z := by
  have hDom := thirteen_ten_nine_five_low_high_sum_row_dominates_round4
    hG hNo14 hAlpha hLow hGrade hy9 hy5 hHighSum
  have hPairNot : ¬ (∀ a ∈ bareRow G y, ∀ x z,
      OrdinaryPrivateAt G (bareRow G y) a x → OrdinaryPrivateAt G (bareRow G y) a z →
        x ≠ z → G.Adj x z) := by
    intro hPair
    exact hNonlocal ⟨hDom,hPair⟩
  push_neg at hPairNot
  exact hPairNot

#print axioms thirteen_ten_nine_five_low_high_sum_row_dominates_round4
#print axioms thirteen_ten_nine_five_low_high_sum_nonlocal_private_swap_round4
end
end Erdos151.Order67.ElevenHighThirteen
