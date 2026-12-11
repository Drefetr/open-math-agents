import Order67ThirteenHighTenSelectedMateFiveSpokeRowDominationRound4
/-! A low-grade (9,5) row can only enlarge by an expensive private swap. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_nine_five_row_32_private_swap_budget_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    {y : Fin 67} (hy9 : bareDegree G y = 9) (hy5 : spokes G H y = 5)
    (hHighSum : (∑ x ∈ bareRow G y ∩ H, bareDegree G x) ≤ 32) :
    ∃ a ∈ bareRow G y, ∃ x z,
      OrdinaryPrivateAt G (bareRow G y) a x ∧
      OrdinaryPrivateAt G (bareRow G y) a z ∧ x ≠ z ∧ ¬ G.Adj x z ∧
      G.IsIndepSet (insert x (insert z ((bareRow G y).erase a)) : Finset (Fin 67)) ∧
      (insert x (insert z ((bareRow G y).erase a))).card = 10 ∧
      bareDegree G a + 12 ≤ bareDegree G x + bareDegree G z ∧
      bareDegree G a ≤ 6 ∧
      (bareDegree G a = 5 → x ∈ H ∧ z ∈ H ∧ 8 ≤ bareDegree G x ∧ 8 ≤ bareDegree G z) := by
  let A := bareRow G y
  have hA9 : A.card = 9 := (bare_row_card y).trans hy9
  have hAind : G.IsIndepSet A := bare_row_independent y
  have hCut := (Erdos151.Order67.ManyHigh.bare_row_cut (G := G) (H := H) y).1
  change (A ∩ H).card + spokes G H y = bareDegree G y at hCut
  have hALow : (A \ H).card = 5 := by
    have hh := card_sdiff_add_card_inter A H
    omega
  have hLowSum : (∑ p ∈ A \ H, bareDegree G p) ≤ 25 := by
    have hh := sum_le_sum (s := A \ H) (fun p hp => hLow p (mem_sdiff.mp hp).2)
    simpa [hALow,Nat.mul_comm] using hh
  have hSplit := sum_sdiff (f := bareDegree G) (show A ∩ H ⊆ A from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hARaw : (∑ p ∈ A, bareDegree G p) ≤ 57 := by
    change (∑ p ∈ A ∩ H, bareDegree G p) ≤ 32 at hHighSum
    omega
  have hNonlocal : ¬ OrdinaryLocal G (bareRow G y) := by
    intro hLocal
    have hLower := (thirteen_ten_local_y_actual_high_row_sum_ge_34_round4
      hG hNo14 hLow hy9 hy5 hLocal).2
    omega
  obtain ⟨a,ha,x,z,hx,hz,hxz,hMiss⟩ :=
    thirteen_ten_nine_five_low_high_sum_nonlocal_private_swap_round4
      hG hNo14 hAlpha hLow hGrade hy9 hy5 (by omega) hNonlocal
  have haA : a ∈ A := ha
  have hxA : x ∉ A := hx.1
  have hzA : z ∉ A := hz.1
  let I := insert x (insert z (A.erase a))
  obtain ⟨hIind,hIcard⟩ := Erdos151.Order67.AtMostFiveHigh.swap_two hAind haA hx hz hxz hMiss
  have hI10 : I.card = 10 := by change I.card = A.card + 1 at hIcard; omega
  have hKeep : A.erase a ⊆ I := by
    intro p hp
    exact mem_insert_of_mem (mem_insert_of_mem hp)
  have hKeep8 : 8 ≤ (A.erase a).card := by rw [card_erase_of_mem haA,hA9]
  have hyI : y ∉ I := by
    intro hy
    obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < (A.erase a).card)
    have hpI := hKeep hp
    have hyp := (mem_filter.mp (mem_of_mem_erase hp)).2
    exact hIind hy hpI hyp.1.ne hyp.1
  have hYcontacts : 8 ≤ bareContacts G I y := by
    have hSub : A.erase a ⊆ I.filter (Bare G y) := by
      intro p hp
      exact mem_filter.mpr ⟨hKeep hp,(mem_filter.mp (mem_of_mem_erase hp)).2⟩
    have hh := card_le_card hSub
    change (A.erase a).card ≤ bareContacts G I y at hh
    omega
  have hLocal := ordinary_local_of_maximum_independent hIind (hI10.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_ten hG hNo14 hIind hLocal hI10
  have hRaw := bareDegree_sum_eq_effective_add_excess hIind
  change (∑ p ∈ I, bareDegree G p) =
    (∑ p ∈ univ \ I, min (bareContacts G I p) 2) +
      (∑ p ∈ univ \ I, (bareContacts G I p - 2)) at hRaw
  have hOne := single_le_sum (s := univ \ I)
    (f := fun p => bareContacts G I p - 2) (fun _ _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨mem_univ y,hyI⟩)
  change 63 ≤ ∑ p ∈ univ \ I, min (bareContacts G I p) 2 at hFloor
  have hIRaw : 69 ≤ ∑ p ∈ I, bareDegree G p := by omega
  have hxNot : x ∉ insert z (A.erase a) := by simp [hxz,hxA]
  have hzNot : z ∉ A.erase a := fun h => hzA (mem_of_mem_erase h)
  have hErase := sum_erase_add (s := A) (f := bareDegree G) haA
  have hRawRelation : (∑ p ∈ I, bareDegree G p) + bareDegree G a =
      (∑ p ∈ A, bareDegree G p) + bareDegree G x + bareDegree G z := by
    change (∑ p ∈ insert x (insert z (A.erase a)), bareDegree G p) + bareDegree G a = _
    rw [sum_insert hxNot,sum_insert hzNot]
    omega
  have hBudget : bareDegree G a + 12 ≤ bareDegree G x + bareDegree G z := by omega
  have hCap (p : Fin 67) : bareDegree G p ≤ 9 := by
    by_cases hpH : p ∈ H
    · exact hGrade p hpH
    · have hh := hLow p hpH; omega
  have ha6 : bareDegree G a ≤ 6 := by have hx9 := hCap x; have hz9 := hCap z; omega
  have hIf5 (ha5 : bareDegree G a = 5) : x ∈ H ∧ z ∈ H ∧
      8 ≤ bareDegree G x ∧ 8 ≤ bareDegree G z := by
    have hx9 := hCap x
    have hz9 := hCap z
    have hx8 : 8 ≤ bareDegree G x := by omega
    have hz8 : 8 ≤ bareDegree G z := by omega
    have hxH : x ∈ H := by by_contra hn; have hh := hLow x hn; omega
    have hzH : z ∈ H := by by_contra hn; have hh := hLow z hn; omega
    exact ⟨hxH,hzH,hx8,hz8⟩
  exact ⟨a,ha,x,z,hx,hz,hxz,hMiss,hIind,hI10,hBudget,ha6,hIf5⟩

#print axioms thirteen_ten_nine_five_row_32_private_swap_budget_round4
end
end Erdos151.Order67.ElevenHighThirteen
