import Order67ThirteenHighElevenFiveNoTerminalFourSpokes

/-! Isolate-count profile of maximum eleven-set terminals in the five-hub branch. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
/-- A maximum eleven-set omitting a non-eight-spoke center and retaining at
least five of its low spokes must select at least three of the five isolates. -/
theorem rank_eleven_five_eights_terminal_selects_three
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hpU : p ∉ H.filter fun y => spokes G H y = 8)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (hpI : p ∉ I)
    (hRet : 5 ≤ bareContacts G (I \ H) p) :
    8 ≤ 3 * (I ∩ H.filter fun y => spokes G H y = 8).card := by
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let Y := (H \ I).erase p
  let O := U \ I
  have hLocal := ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hU5 : U.card = 5 := hMany
  have hOcard : O.card + (I ∩ U).card = U.card := by
    have h := card_sdiff_add_card_inter U I
    rw [inter_comm U I] at h
    exact h
  have hOsubset : O ⊆ Y := by
    intro q hq
    have hqU := (mem_sdiff.mp hq).1
    have hqI := (mem_sdiff.mp hq).2
    have hqH := (mem_filter.mp hqU).1
    have hqNe : q ≠ p := by
      intro hEq
      subst q
      exact hpU hqU
    exact mem_erase.mpr ⟨hqNe, mem_sdiff.mpr ⟨hqH, hqI⟩⟩
  have hContactZero (q : Fin 67) (hq : q ∈ O) : bareContacts G S q = 0 := by
    change (S.filter (Bare G q)).card = 0
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hqU := (mem_sdiff.mp hq).1
    have hqH := (mem_filter.mp hqU).1
    have hq8 := (mem_filter.mp hqU).2
    have hxH := (mem_inter.mp (mem_filter.mp hx).1).2
    exact (rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
      hqH hq8 hxH (mem_filter.mp hx).2.1).elim
  have hShort : O.card ≤ (∑ y ∈ Y,
      (2 - bareContacts G S y - (if y ∈ U then 1 else 0))) := by
    have hOterm (q : Fin 67) (hq : q ∈ O) :
        2 - bareContacts G S q - (if q ∈ U then 1 else 0) = 1 := by
      have hqU := (mem_sdiff.mp hq).1
      rw [hContactZero q hq]
      simp [hqU]
    have hSumO : (∑ q ∈ O, (2 - bareContacts G S q - (if q ∈ U then 1 else 0))) = O.card := by
      calc
        _ = ∑ q ∈ O, (1 : Nat) := by
          apply sum_congr rfl
          intro q hq
          exact hOterm q hq
        _ = O.card := by simp
    have hSum := sum_le_sum_of_subset_of_nonneg hOsubset
      (f := fun y => 2 - bareContacts G S y - (if y ∈ U then 1 else 0))
      (fun _ _ _ => Nat.zero_le _)
    rw [hSumO] at hSum
    exact hSum
  have hBudget := rank_eleven_marked_budget_with_shortages c hH hAlpha hI hpH hpI hFloor
  have hBudget' : 74 + U.card + bareContacts G (I \ H) p +
      (∑ x ∈ I ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H I p +
      (∑ y ∈ Y, (2 - bareContacts G (I ∩ H) y - (if y ∈ U then 1 else 0))) ≤
      5 * I.card + 26 + (if spokes G H p = 8 then 1 else 0) + 2 * (I ∩ U).card := by
    simpa [U, Y] using hBudget
  have hp8 : spokes G H p ≠ 8 := by
    intro hp8
    exact hpU (mem_filter.mpr ⟨hpH, hp8⟩)
  have hResult : 8 ≤ 3 * (I ∩ U).card := by
    rw [hU5] at hBudget'
    simp only [if_neg hp8] at hBudget'
    have hShort' : (5 - (I ∩ U).card) ≤
        (∑ y ∈ Y, (2 - bareContacts G (I ∩ H) y - (if y ∈ U then 1 else 0))) := by
      have hOlower : 5 - (I ∩ U).card ≤ O.card := by
        rw [hU5] at hOcard
        change O.card + (I ∩ U).card = 5 at hOcard
        omega
      exact hOlower.trans hShort
    have hRem : 0 ≤ bareRemainingExcess G H I p := Nat.zero_le _
    have hDelta : 0 ≤ ∑ x ∈ I ∩ H, (7 - spokes G H x) := by positivity
    omega
  simpa [U] using hResult

#print axioms rank_eleven_five_eights_terminal_selects_three

open Classical in
/-- Exact shortage profile for a maximum eleven-set about an omitted
non-eight-spoke center: low contacts plus three are paid by three per selected
eight-spoke isolate. -/
theorem rank_eleven_five_eights_terminal_contact_profile
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hpU : p ∉ H.filter fun y => spokes G H y = 8)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (hpI : p ∉ I) :
    bareContacts G (I \ H) p + 3 ≤
      3 * (I ∩ H.filter fun y => spokes G H y = 8).card := by
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let Y := (H \ I).erase p
  let O := U \ I
  have hLocal := ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hU5 : U.card = 5 := hMany
  have hOcard : O.card + (I ∩ U).card = U.card := by
    have h := card_sdiff_add_card_inter U I
    rw [inter_comm U I] at h
    exact h
  have hOsubset : O ⊆ Y := by
    intro q hq
    have hqU := (mem_sdiff.mp hq).1
    have hqI := (mem_sdiff.mp hq).2
    have hqH := (mem_filter.mp hqU).1
    have hqNe : q ≠ p := by
      intro hEq
      subst q
      exact hpU hqU
    exact mem_erase.mpr ⟨hqNe, mem_sdiff.mpr ⟨hqH, hqI⟩⟩
  have hContactZero (q : Fin 67) (hq : q ∈ O) : bareContacts G S q = 0 := by
    change (S.filter (Bare G q)).card = 0
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hqU := (mem_sdiff.mp hq).1
    have hqH := (mem_filter.mp hqU).1
    have hq8 := (mem_filter.mp hqU).2
    have hxH := (mem_inter.mp (mem_filter.mp hx).1).2
    exact (rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
      hqH hq8 hxH (mem_filter.mp hx).2.1).elim
  have hShort : O.card ≤ (∑ y ∈ Y,
      (2 - bareContacts G S y - (if y ∈ U then 1 else 0))) := by
    have hOterm (q : Fin 67) (hq : q ∈ O) :
        2 - bareContacts G S q - (if q ∈ U then 1 else 0) = 1 := by
      have hqU := (mem_sdiff.mp hq).1
      rw [hContactZero q hq]
      simp [hqU]
    have hSumO : (∑ q ∈ O, (2 - bareContacts G S q - (if q ∈ U then 1 else 0))) = O.card := by
      calc
        _ = ∑ q ∈ O, (1 : Nat) := by
          apply sum_congr rfl
          intro q hq
          exact hOterm q hq
        _ = O.card := by simp
    have hSum := sum_le_sum_of_subset_of_nonneg hOsubset
      (f := fun y => 2 - bareContacts G S y - (if y ∈ U then 1 else 0))
      (fun _ _ _ => Nat.zero_le _)
    rw [hSumO] at hSum
    exact hSum
  have hOlower : 5 - (I ∩ U).card ≤ O.card := by
    have hOeq : O.card + (I ∩ U).card = 5 := by simpa [O, hU5] using hOcard
    omega
  have hShort' : 5 - (I ∩ U).card ≤ (∑ y ∈ Y,
      (2 - bareContacts G (I ∩ H) y - (if y ∈ U then 1 else 0))) :=
    hOlower.trans (by simpa [S] using hShort)
  have hBudget := rank_eleven_marked_budget_with_shortages c hH hAlpha hI hpH hpI hFloor
  have hBudget' : 74 + U.card + bareContacts G (I \ H) p +
      (∑ x ∈ I ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H I p +
      (∑ y ∈ Y, (2 - bareContacts G (I ∩ H) y - (if y ∈ U then 1 else 0))) ≤
      5 * I.card + 26 + (if spokes G H p = 8 then 1 else 0) + 2 * (I ∩ U).card := by
    simpa [U, Y] using hBudget
  have hp8 : spokes G H p ≠ 8 := by
    intro hp8
    exact hpU (mem_filter.mpr ⟨hpH, hp8⟩)
  have hResult : bareContacts G (I \ H) p + 3 ≤ 3 * (I ∩ U).card := by
    rw [hU5] at hBudget'
    simp only [if_neg hp8] at hBudget'
    have hRem : 0 ≤ bareRemainingExcess G H I p := Nat.zero_le _
    have hDelta : 0 ≤ ∑ x ∈ I ∩ H, (7 - spokes G H x) := by positivity
    omega
  simpa [U] using hResult

#print axioms rank_eleven_five_eights_terminal_contact_profile

end Erdos151.Order67
