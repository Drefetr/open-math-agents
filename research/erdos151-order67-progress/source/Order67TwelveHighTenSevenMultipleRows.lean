import Order67TwelveHighTenSevenMultipleRotation

/-! Retained maximum tens near a seven-spoke high when at least two such highs exist. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open TwelveHighUpper (omitted_of_positive_low_contacts)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem ten_multiple_seven_spoke_width_four_profile
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hMany : 2 ≤ (H.filter (fun v => spokes G H v = 7)).card)
    {I : Finset (Fin 67)} {v : Fin 67} (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hv : v ∈ H) (hv7 : spokes G H v = 7) (hWidth : (I ∩ H).card ≤ 4)
    (hLow : 4 ≤ bareContacts G (I \ H) v) :
    (I ∩ H).card = 4 ∧ bareContacts G (I \ H) v = 4 ∧
      (H.filter (fun z => spokes G H z = 7)).card = 2 ∧
      (∀ z ∈ I ∩ H, ¬ (∀ x, G.Adj z x → Bare G z x) →
        bareDegree G z = 9 ∧ spokes G H z = 4) ∧
      ∀ x ∈ I ∩ H, ∀ y ∈ I ∩ H, x ≠ y →
        (∀ z, G.Adj x z → Bare G x z) ∨ (∀ z, G.Adj y z → Bare G y z) := by
  let S := I ∩ H
  let M := H.filter (fun z => spokes G H z = 7)
  let Y := (H \ I).erase v
  let D := fun z => 9 - bareDegree G z
  let E := fun z => 7 - spokes G H z
  let Q := fun z => 2 - bareContacts G S z
  have hvI := omitted_of_positive_low_contacts hI
    (by omega : 0 < bareContacts G (I \ H) v)
  have hSplit := bareContacts_partition (G := G) (I := I) (H := H) v
  have hLowTotal : bareContacts G (I \ H) v ≤ bareContacts G I v := by omega
  have hFloor := ten_centered_bare_sum_lower hG hNo14 hAlpha hI hI10 hvI hLowTotal
  have hCap := ten_bare_sum_add_grade_deficit_cap hAlpha hLowGrade I
  change (∑ z ∈ I, bareDegree G z) + (∑ z ∈ S, (10 - bareDegree G z)) ≤
    5 * I.card + 5 * S.card at hCap
  have hDelta : (∑ z ∈ S, (10 - bareDegree G z)) = S.card + ∑ z ∈ S, D z := by
    have hEach (z : Fin 67) (hz : z ∈ S) : 10 - bareDegree G z = 1 + D z := by
      have hB := hGrade z (mem_inter.mp hz).2
      change 10 - bareDegree G z = 1 + (9 - bareDegree G z)
      omega
    rw [sum_congr rfl hEach, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  change S.card ≤ 4 at hWidth
  have hS4 : S.card = 4 := by omega
  have hGradeBudget : (∑ z ∈ S, D z) + bareContacts G (I \ H) v ≤ 5 := by omega
  have hMarked := ten_twelve_high_marked_seven_spoke_budget hG hNo14 hAlpha hLowGrade
    hH hSpokes hI hI10 (mem_sdiff.mpr ⟨hv, hvI⟩)
  change 63 + bareContacts G (I \ H) v + (∑ z ∈ S, E z) + (∑ z ∈ Y, Q z) ≤ 74 at hMarked
  have hSpokeBudget : (∑ z ∈ S, E z) + ∑ z ∈ Y, Q z ≤ 7 := by omega
  have hvM : v ∈ M := mem_filter.mpr ⟨hv, hv7⟩
  change 2 ≤ M.card at hMany
  have hC5 (z : Fin 67) (hzH : z ∈ H) (hz9 : bareDegree G z = 9) : spokes G H z ≤ 5 := by
    have hSpoke := hSpokes z hzH
    have hNotSix : spokes G H z ≠ 6 := fun hz6 =>
      ten_twelve_high_no_six_spoke_grade_nine_with_multiple_seven_spokes hG hNo14
        hAlpha hLowGrade hH hSpokes hGrade hMany hzH hz6 hz9
    have hNotSeven : spokes G H z ≠ 7 := fun hz7 =>
      (show ¬ bareDegree G z ≤ 8 by omega)
        (ten_seven_spoke_grade_le_eight_of_twelve_highs hG hNo14 hAlpha hLowGrade hH hzH hz7)
    omega
  obtain ⟨w, hwS, hw7⟩ : ∃ w ∈ S, spokes G H w = 7 := by
    by_contra! hNo
    have hEach (z : Fin 67) (hz : z ∈ S) : 2 ≤ E z + D z := by
      have hzH := (mem_inter.mp hz).2
      have hC := hSpokes z hzH
      have hB := hGrade z hzH
      have hNe := hNo z hz
      change 2 ≤ (7 - spokes G H z) + (9 - bareDegree G z)
      by_cases hz9 : bareDegree G z = 9
      · have := hC5 z hzH hz9
        omega
      · omega
    have hE := sum_le_sum (s := S) hEach
    simp only [sum_const, smul_eq_mul, sum_add_distrib, hS4] at hE
    have hRem : 0 < (M.erase v).card := by
      have hCard := card_erase_of_mem hvM
      omega
    obtain ⟨p, hp⟩ := card_pos.mp hRem
    obtain ⟨hpNe, hpM⟩ := mem_erase.mp hp
    obtain ⟨hpH, hp7⟩ := mem_filter.mp hpM
    have hpI : p ∉ I := fun hpI => hNo p (mem_inter.mpr ⟨hpI, hpH⟩) hp7
    have hpY : p ∈ Y := mem_erase.mpr ⟨hpNe, mem_sdiff.mpr ⟨hpH, hpI⟩⟩
    have hp8 := ten_seven_spoke_grade_le_eight_of_twelve_highs hG hNo14 hAlpha hLowGrade hH hpH hp7
    have hAll := bareContacts_partition (G := G) (I := univ) (H := H) p
    rw [univ_inter] at hAll
    change spokes G H p + bareContacts G H p = bareDegree G p at hAll
    have hPCap : bareContacts G S p ≤ bareContacts G H p :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    have hShortP := single_le_sum (s := Y) (f := Q) (fun _ _ => Nat.zero_le _) hpY
    change 2 - bareContacts G S p ≤ _ at hShortP
    omega
  have hwH := (mem_inter.mp hwS).2
  have hwB := ten_seven_spoke_grade_le_eight_of_twelve_highs hG hNo14 hAlpha hLowGrade hH hwH hw7
  have hwDef := single_le_sum (s := S) (f := D) (fun _ _ => Nat.zero_le _) hwS
  change 9 - bareDegree G w ≤ _ at hwDef
  have hw8 : bareDegree G w = 8 := by omega
  have hQ4 : bareContacts G (I \ H) v = 4 := by omega
  have hDSplit := sum_erase_add S D hwS
  have hwD : D w = 1 := by simp [D, hw8]
  have hOther9 (z : Fin 67) (hz : z ∈ S) (hzw : z ≠ w) : bareDegree G z = 9 := by
    have hzDef := single_le_sum (s := S.erase w) (f := D)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hzw, hz⟩)
    change 9 - bareDegree G z ≤ _ at hzDef
    have hB := hGrade z (mem_inter.mp hz).2
    omega
  have hRemE (z : Fin 67) (hz : z ∈ S.erase w) : E z = 2 + (5 - spokes G H z) := by
    have hzS := mem_of_mem_erase hz
    have hC := hC5 z (mem_inter.mp hzS).2 (hOther9 z hzS (ne_of_mem_erase hz))
    change 7 - spokes G H z = _
    omega
  have hESplit := sum_erase_add S E hwS
  have hwE : E w = 0 := by simp [E, hw7]
  rw [hwE, add_zero, sum_congr rfl hRemE, sum_add_distrib, sum_const, smul_eq_mul] at hESplit
  have hThree : (S.erase w).card = 3 := by rw [card_erase_of_mem hwS, hS4]
  rw [hThree] at hESplit
  have hMSub : M ⊆ {v, w} := by
    intro p hpM
    by_contra hpNot
    have hpv : p ≠ v := by
      intro h
      subst p
      exact hpNot (mem_insert_self _ _)
    have hpw : p ≠ w := by
      intro h
      subst p
      exact hpNot (mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨hpH, hp7⟩ := mem_filter.mp hpM
    have hpI : p ∉ I := by
      intro h
      have hpS : p ∈ S := mem_inter.mpr ⟨h, hpH⟩
      have hPCap := hC5 p hpH (hOther9 p hpS hpw)
      omega
    have hpY : p ∈ Y := mem_erase.mpr ⟨hpv, mem_sdiff.mpr ⟨hpH, hpI⟩⟩
    have hEmpty : S.filter (Bare G p) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hzS, hpz⟩ := mem_filter.mp hz
      have hzH := (mem_inter.mp hzS).2
      by_cases hzw : z = w
      · subst z
        exact ten_twelve_high_no_bare_pair_of_seven_spoke_highs hG hNo14 hAlpha hLowGrade
          hH hSpokes hGrade hpH hwH hp7 hw7 hpz
      · exact ten_twelve_high_seven_spoke_no_grade_nine_mate hG hNo14 hAlpha hLowGrade
          hH hSpokes hGrade hpH hzH hp7 hpz (hOther9 z hzS hzw)
    have hpQ : Q p = 2 := by change 2 - (S.filter (Bare G p)).card = 2; simp [hEmpty]
    have hQ := single_le_sum (s := Y) (f := Q) (fun _ _ => Nat.zero_le _) hpY
    omega
  have hMCard : M.card = 2 := by
    have hCard := (card_le_card hMSub).trans (card_insert_le v ({w} : Finset (Fin 67)))
    simp only [card_singleton] at hCard
    omega
  have hPureW (z : Fin 67) (hz : G.Adj w z) : Bare G w z :=
    ten_seven_spoke_grade_eight_neighbors_bare hG hNo14 hAlpha hLowGrade hH
      hSpokes hwH hw8 hw7 hz
  have hImpure (z : Fin 67) (hz : z ∈ S) (hNot : ¬ (∀ x, G.Adj z x → Bare G z x)) :
      bareDegree G z = 9 ∧ spokes G H z = 4 := by
    have hNe : z ≠ w := fun heq => hNot (heq.symm ▸ hPureW)
    have hz9 := hOther9 z hz hNe
    have hzH := (mem_inter.mp hz).2
    have hUpper := hC5 z hzH hz9
    have hNe5 : spokes G H z ≠ 5 := fun h =>
      hNot (fun _ hx => ten_twelve_high_five_spoke_grade_nine_pure_with_multiple_seven_spokes
        hG hNo14 hAlpha hLowGrade hH hSpokes hGrade hMany hzH h hz9 hx)
    have hzDebit := single_le_sum (s := S.erase w) (f := fun y => 5 - spokes G H y)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hNe, hz⟩)
    exact ⟨hz9, by omega⟩
  refine ⟨hS4, hQ4, hMCard, hImpure, ?_⟩
  intro x hx y hy hxy
  by_contra hNot
  have hxImp : ¬ (∀ z, G.Adj x z → Bare G x z) := fun h => hNot (Or.inl h)
  have hyImp : ¬ (∀ z, G.Adj y z → Bare G y z) := fun h => hNot (Or.inr h)
  have hx4 := (hImpure x hx hxImp).2
  have hy4 := (hImpure y hy hyImp).2
  have hxNe : x ≠ w := fun heq => hxImp (heq.symm ▸ hPureW)
  have hyNe : y ≠ w := fun heq => hyImp (heq.symm ▸ hPureW)
  have hPair : ({x, y} : Finset (Fin 67)) ⊆ S.erase w :=
    insert_subset (mem_erase.mpr ⟨hxNe, hx⟩)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨hyNe, hy⟩))
  have hTerm := sum_le_sum_of_subset_of_nonneg (f := fun z => 5 - spokes G H z)
    hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (show x ∉ ({y} : Finset (Fin 67)) by simpa using hxy), sum_singleton] at hTerm
  omega

open Classical in
theorem ten_multiple_seven_spoke_no_adjacent_grade_nine_four_spoke_holders
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hMany : (H.filter (fun v => spokes G H v = 7)).card = 2)
    {v a x y : Fin 67} (hv : v ∈ H) (hv7 : spokes G H v = 7) (hva : Bare G v a)
    (hxH : x ∈ H) (hyH : y ∈ H) (hx9 : bareDegree G x = 9) (hy9 : bareDegree G y = 9)
    (hx4 : spokes G H x = 4) (hy4 : spokes G H y = 4)
    (hxa : G.Adj x a) (hya : G.Adj y a) (hxy : G.Adj x y) : False := by
  let A := univ.filter (Bare G x)
  let I := insert y A
  let S := I ∩ H
  let M := H.filter (fun z => spokes G H z = 7)
  let D := fun z => 9 - bareDegree G z
  have hA9 : A.card = 9 := hx9
  have hALow : A \ H = (lows H).filter (Bare G x) := by ext w; simp [A, lows, and_comm]
  have hA4 : (A \ H).card = 4 := by rw [hALow]; exact hx4
  have hA5 : (A ∩ H).card = 5 := by
    have hCut := card_sdiff_add_card_inter A H
    omega
  have hyA : y ∉ A := fun h => (mem_filter.mp h).2.2 ⟨a, hxa.symm, hya.symm⟩
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ x
  have hOld (w : Fin 67) (hw : w ∈ A) : Bare G x w := (mem_filter.mp hw).2
  have hI : G.IsIndepSet I := indep_insert_of_misses hA
    (fun w hw hEdge => (hOld w hw).2 ⟨y, hxy.symm, hEdge⟩)
  have hI10 : I.card = 10 := by
    change (insert y A).card = 10
    rw [card_insert_of_notMem hyA, hA9]
  have hxA : x ∉ A := fun h => (hOld x h).1.ne rfl
  have hxI : x ∉ I := by simp [I, hxA, hxy.ne]
  have hNotV : v ∉ I := by
    intro hvI
    rcases mem_insert.mp hvI with hvy | hvA
    · exact (show spokes G H v ≠ spokes G H y by omega) (congrArg (spokes G H) hvy)
    · exact hva.2 ⟨x, (hOld v hvA).1, hxa⟩
  have hP : 9 ≤ bareContacts G I x := by
    rw [← hA9]
    exact card_le_card (show A ⊆ I.filter (Bare G x) from fun w hw =>
      mem_filter.mpr ⟨mem_insert_of_mem hw, hOld w hw⟩)
  have hQ : 4 ≤ bareContacts G (I \ H) x := by
    rw [← hA4]
    exact card_le_card (show A \ H ⊆ (I \ H).filter (Bare G x) from fun w hw =>
      let h := mem_sdiff.mp hw
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem h.1, h.2⟩, hOld w h.1⟩)
  have hSEq : S = insert y (A ∩ H) := by
    ext z
    change z ∈ (insert y A) ∩ H ↔ z ∈ insert y (A ∩ H)
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨rfl | hzA, hzH⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hzA, hzH⟩
    · rintro (rfl | ⟨hzA, hzH⟩)
      · exact ⟨Or.inl rfl, hyH⟩
      · exact ⟨Or.inr hzA, hzH⟩
  have hS6 : S.card = 6 := by
    rw [hSEq, card_insert_of_notMem (fun h => hyA (mem_inter.mp h).1), hA5]
  have hyS : y ∈ S := mem_inter.mpr ⟨mem_insert_self _ _, hyH⟩
  have hFloor := ten_centered_bare_sum_lower hG hNo14 hAlpha hI hI10 hxI hP
  have hCap := ten_bare_sum_add_grade_deficit_cap hAlpha hLowGrade I
  change (∑ w ∈ I, bareDegree G w) + (∑ w ∈ S, (10 - bareDegree G w)) ≤
    5 * I.card + 5 * S.card at hCap
  have hDelta : (∑ w ∈ S, (10 - bareDegree G w)) = S.card + ∑ w ∈ S, D w := by
    have hEach (w : Fin 67) (hw : w ∈ S) : 10 - bareDegree G w = 1 + D w := by
      have hB := hGrade w (mem_inter.mp hw).2
      change 10 - bareDegree G w = 1 + (9 - bareDegree G w)
      omega
    rw [sum_congr rfl hEach, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  have hDCap : (∑ w ∈ S, D w) ≤ 4 := by omega
  obtain ⟨z, hz, hz9⟩ : ∃ z ∈ S.erase y, bareDegree G z = 9 := by
    by_contra! hNo
    have hEach (w : Fin 67) (hw : w ∈ S.erase y) : 1 ≤ D w := by
      have hB := hGrade w (mem_inter.mp (mem_of_mem_erase hw)).2
      have hNe := hNo w hw
      change 1 ≤ 9 - bareDegree G w
      omega
    have hSum := sum_le_sum (s := S.erase y) hEach
    simp only [sum_const, smul_eq_mul, mul_one] at hSum
    have hFive : (S.erase y).card = 5 := by rw [card_erase_of_mem hyS, hS6]
    rw [hFive] at hSum
    have hSub := sum_le_sum_of_subset_of_nonneg (f := D)
      (erase_subset y S) (fun _ _ _ => Nat.zero_le _)
    omega
  have hzS := mem_of_mem_erase hz
  have hzy := ne_of_mem_erase hz
  have hzH := (mem_inter.mp hzS).2
  have hzC := hSpokes z hzH
  have hzNonSeven : spokes G H z ≠ 7 := fun h =>
    (show ¬ bareDegree G z ≤ 8 by omega)
      (ten_seven_spoke_grade_le_eight_of_twelve_highs hG hNo14 hAlpha hLowGrade hH hzH h)
  have hzNonSix : spokes G H z ≠ 6 := fun h =>
    ten_twelve_high_no_six_spoke_grade_nine_with_multiple_seven_spokes hG hNo14
      hAlpha hLowGrade hH hSpokes hGrade hMany.ge hzH h hz9
  have hz5 : spokes G H z ≤ 5 := by omega
  have hS7Sub : S.filter (fun w => spokes G H w = 7) ⊆ M.erase v := by
    intro w hw
    obtain ⟨hwS, hw7⟩ := mem_filter.mp hw
    obtain ⟨hwI, hwH⟩ := mem_inter.mp hwS
    exact mem_erase.mpr ⟨fun h => hNotV (h ▸ hwI), mem_filter.mpr ⟨hwH, hw7⟩⟩
  have hvM : v ∈ M := mem_filter.mpr ⟨hv, hv7⟩
  have hMSize : M.card = 2 := hMany
  have hS7 : (S.filter (fun w => spokes G H w = 7)).card ≤ 1 := by
    have hCount := card_le_card hS7Sub
    rw [card_erase_of_mem hvM, hMSize] at hCount
    exact hCount
  have hEach (w : Fin 67) (hw : w ∈ S) :
      1 + (if w = y then 2 else 0) + (if w = z then 1 else 0) ≤
        (7 - spokes G H w) + (if spokes G H w = 7 then 1 else 0) := by
    by_cases hwy : w = y
    · subst w
      simp [hzy.symm, hy4]
    by_cases hwz : w = z
    · subst w
      simp only [hzy, if_true, if_false, add_zero, hzNonSeven]
      omega
    · have hSpoke := hSpokes w (mem_inter.mp hw).2
      by_cases hw7 : spokes G H w = 7
      · simp [hwy, hwz, hw7]
      · simp only [hwy, hwz, if_false, add_zero, hw7]
        omega
  have hSum := sum_le_sum (s := S) hEach
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hS6] at hSum
  have hYInd : (∑ w ∈ S, if w = y then (2 : Nat) else 0) = 2 := by simp [hyS]
  have hZInd : (∑ w ∈ S, if w = z then (1 : Nat) else 0) = 1 := by simp [hzS]
  have hCInd : (∑ w ∈ S, if spokes G H w = 7 then (1 : Nat) else 0) =
      (S.filter (fun w => spokes G H w = 7)).card := by rw [← sum_filter]; simp
  rw [hYInd, hZInd, hCInd] at hSum
  have hMarked := ten_twelve_high_marked_seven_spoke_budget hG hNo14 hAlpha hLowGrade
    hH hSpokes hI hI10 (mem_sdiff.mpr ⟨hxH, hxI⟩)
  change 63 + bareContacts G (I \ H) x + (∑ w ∈ S, (7 - spokes G H w)) + _ ≤ 74 at hMarked
  omega

#print axioms ten_multiple_seven_spoke_width_four_profile
#print axioms ten_multiple_seven_spoke_no_adjacent_grade_nine_four_spoke_holders

end
end Erdos151.Order67.ElevenHighThirteen
