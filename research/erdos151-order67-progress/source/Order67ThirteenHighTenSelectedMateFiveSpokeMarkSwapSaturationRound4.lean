import Order67ThirteenHighTenSelectedMateDeltaFiveSuccessorMustInsertMarkRound4
import Order67ThirteenHighTenSelectedMateSuccessorRawSixtyNineRound4
/-! A grade-eight replacement saturates the entire low-drop successor budget. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
open Erdos151.Order67.TwelveHighUpper (bare_row_card)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_nine_five_mark_swap_grade_saturation_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    {y a x q : Fin 67} (hy9 : bareDegree G y = 9) (hy5 : spokes G H y = 5)
    (hHighSum : (∑ r ∈ bareRow G y ∩ H, bareDegree G r) ≤ 32)
    (ha : a ∈ bareRow G y \ H) (hxA : x ∉ bareRow G y) (hqA : q ∉ bareRow G y)
    (hxq : x ≠ q) (hx8 : 8 ≤ bareDegree G x) (hq8 : 8 ≤ bareDegree G q)
    (hOne8 : bareDegree G x = 8 ∨ bareDegree G q = 8)
    (hJind : G.IsIndepSet (insert x (insert q ((bareRow G y).erase a)) : Finset (Fin 67)))
    (hyJ : y ∉ insert x (insert q ((bareRow G y).erase a))) :
    let J := insert x (insert q ((bareRow G y).erase a))
    J.card = 10 ∧ (∑ r ∈ J, bareDegree G r) = 69 ∧ effective G J = 63 ∧
      (∑ r ∈ bareRow G y ∩ H, bareDegree G r) = 32 ∧
      (∀ r ∈ ((bareRow G y).erase a) \ H, bareDegree G r = 5) ∧
      ((bareDegree G x = 8 ∧ bareDegree G q = 9) ∨
       (bareDegree G x = 9 ∧ bareDegree G q = 8)) ∧
      (∀ p, p ∉ J → p ≠ y → bareContacts G J p ≤ 2) := by
  let A := bareRow G y
  let J := insert x (insert q (A.erase a))
  have hA9 : A.card = 9 := (bare_row_card y).trans hy9
  have haA : a ∈ A := (mem_sdiff.mp ha).1
  have haLow : a ∉ H := (mem_sdiff.mp ha).2
  have hRet : A.erase a ⊆ J := by
    intro r hr
    exact mem_insert_of_mem (mem_insert_of_mem hr)
  have hRet8 : (A.erase a).card = 8 := by rw [card_erase_of_mem haA,hA9]
  have hxNot : x ∉ insert q (A.erase a) := by
    intro h
    rcases mem_insert.mp h with he | he
    · exact hxq he
    · exact hxA (mem_of_mem_erase he)
  have hqNot : q ∉ A.erase a := fun h => hqA (mem_of_mem_erase h)
  have hJ10 : J.card = 10 := by
    change (insert x (insert q (A.erase a))).card = 10
    rw [card_insert_of_notMem hxNot,card_insert_of_notMem hqNot,hRet8]
  have hyKeep : 8 ≤ bareContacts G J y := by
    have hSub : A.erase a ⊆ J.filter (Bare G y) := by
      intro r hr
      exact mem_filter.mpr ⟨hRet hr,(mem_filter.mp (mem_of_mem_erase hr)).2⟩
    have hh := card_le_card hSub
    change (A.erase a).card ≤ bareContacts G J y at hh
    omega
  have hLocal := ordinary_local_of_maximum_independent hJind (hJ10.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_ten hG hNo14 hJind hLocal hJ10
  have hRawEq := bareDegree_sum_eq_effective_add_excess hJind
  change (∑ r ∈ J, bareDegree G r) = effective G J +
    ∑ p ∈ univ \ J, (bareContacts G J p - 2) at hRawEq
  change 63 ≤ effective G J at hFloor
  have hOne := single_le_sum (s := univ \ J)
    (f := fun p => bareContacts G J p - 2) (fun _ _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨mem_univ y,hyJ⟩)
  have hRawLower : 69 ≤ ∑ r ∈ J, bareDegree G r := by omega
  have hCut := (Erdos151.Order67.ManyHigh.bare_row_cut (G := G) (H := H) y).1
  change (A ∩ H).card + spokes G H y = bareDegree G y at hCut
  have hALow : (A \ H).card = 5 := by
    have hh := card_sdiff_add_card_inter A H
    omega
  have hRetHigh : (A.erase a) ∩ H = A ∩ H := by
    ext r
    simp only [mem_inter,mem_erase]
    constructor
    · rintro ⟨⟨_,hrA⟩,hrH⟩; exact ⟨hrA,hrH⟩
    · rintro ⟨hrA,hrH⟩
      have hne : r ≠ a := by intro he; subst r; exact haLow hrH
      exact ⟨⟨hne,hrA⟩,hrH⟩
  have hRetLow : (A.erase a) \ H = (A \ H).erase a := by
    ext r; simp [and_left_comm,and_comm]
  have hRetLowCard : ((A.erase a) \ H).card = 4 := by
    rw [hRetLow,card_erase_of_mem ha,hALow]
  have hLowSum : (∑ r ∈ (A.erase a) \ H, bareDegree G r) ≤ 20 := by
    have hh := sum_le_sum (s := (A.erase a) \ H) (fun r hr => hLow r (mem_sdiff.mp hr).2)
    simpa [hRetLowCard,Nat.mul_comm] using hh
  have hRetSplit := sum_sdiff (f := bareDegree G)
    (show (A.erase a) ∩ H ⊆ A.erase a from inter_subset_left)
  rw [sdiff_inter_self_left,hRetHigh] at hRetSplit
  change (∑ r ∈ A ∩ H, bareDegree G r) ≤ 32 at hHighSum
  have hRetRaw : (∑ r ∈ A.erase a, bareDegree G r) ≤ 52 := by omega
  have hIRel : (∑ r ∈ J, bareDegree G r) =
      bareDegree G x + bareDegree G q + ∑ r ∈ A.erase a, bareDegree G r := by
    change (∑ r ∈ insert x (insert q (A.erase a)), bareDegree G r) = _
    rw [sum_insert hxNot,sum_insert hqNot]
    omega
  have hCap (p : Fin 67) : bareDegree G p ≤ 9 := by
    by_cases hpH : p ∈ H
    · exact hGrade p hpH
    · have hh := hLow p hpH; omega
  have hx9 := hCap x
  have hq9 := hCap q
  have hAdd17 : bareDegree G x + bareDegree G q ≤ 17 := by rcases hOne8 with hh | hh <;> omega
  have hRaw69 : (∑ r ∈ J, bareDegree G r) = 69 := by omega
  have hHigh32 : (∑ r ∈ A ∩ H, bareDegree G r) = 32 := by omega
  have hLow20 : (∑ r ∈ (A.erase a) \ H, bareDegree G r) = 20 := by omega
  have hLows5 : ∀ r ∈ (A.erase a) \ H, bareDegree G r = 5 := by
    have hEach : ∀ r ∈ (A.erase a) \ H, bareDegree G r ≤ 5 :=
      fun r hr => hLow r (mem_sdiff.mp hr).2
    have hEq : (∑ r ∈ (A.erase a) \ H, bareDegree G r) = ∑ _r ∈ (A.erase a) \ H, (5 : ℕ) := by
      simp [hLow20,hRetLowCard]
    exact (sum_eq_sum_iff_of_le hEach).mp hEq
  have hPair : (bareDegree G x = 8 ∧ bareDegree G q = 9) ∨
      (bareDegree G x = 9 ∧ bareDegree G q = 8) := by omega
  have hEff63 : effective G J = 63 := by omega
  have hOther := thirteen_ten_raw_sixty_nine_zero_other_excess_round4
    hG hNo14 hAlpha (J := J) hJind hJ10 hyJ hyKeep (le_of_eq hRaw69)
  change J.card = 10 ∧ (∑ r ∈ J, bareDegree G r) = 69 ∧ effective G J = 63 ∧
      (∑ r ∈ A ∩ H, bareDegree G r) = 32 ∧
      (∀ r ∈ (A.erase a) \ H, bareDegree G r = 5) ∧
      ((bareDegree G x = 8 ∧ bareDegree G q = 9) ∨
       (bareDegree G x = 9 ∧ bareDegree G q = 8)) ∧
      (∀ p, p ∉ J → p ≠ y → bareContacts G J p ≤ 2)
  exact ⟨hJ10,hRaw69,hEff63,hHigh32,hLows5,hPair,hOther⟩

#print axioms thirteen_ten_nine_five_mark_swap_grade_saturation_round4
end
end Erdos151.Order67.ElevenHighThirteen
