import Order67TwelveHighTenSevenMultipleRotation
import Order67TwelveHighTenSevenSoleMate

/-! The retained ten-set of a six-spoke grade-nine high selects the sole seven-spoke high. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem sole_seven_bare_symm {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

open Classical in
theorem ten_sole_seven_spoke_six_spoke_grade_nine_rotation
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ w ∉ H, bareDegree G w ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (hGrade : ∀ w ∈ H, bareDegree G w ≤ 9)
    {v s : Fin 67} (hv : v ∈ H) (hv7 : spokes G H v = 7)
    (hUnique : ∀ w ∈ H, spokes G H w = 7 → w = v)
    (hs : s ∈ H) (hs6 : spokes G H s = 6) (hs9 : bareDegree G s = 9) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 10 ∧ v ∈ I ∩ H ∧
      (I ∩ H).card = 5 ∧ bareDegree G v = 8 ∧
      (univ.filter (Bare G s)) ∩ H ⊆ (I ∩ H).erase v ∧
      (∀ w ∈ (I ∩ H).erase v, bareDegree G w = 9 ∧ 4 ≤ spokes G H w ∧ spokes G H w ≤ 6) ∧
      (∑ w ∈ (I ∩ H).erase v, (6 - spokes G H w)) + ManyHigh.markedShortage G H I s ≤ 2 := by
  let A := univ.filter (Bare G s)
  have hA9 : A.card = 9 := hs9
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ s
  have hOld (z : Fin 67) (hz : z ∈ A) : Bare G s z := (mem_filter.mp hz).2
  have hsA : s ∉ A := fun h => (hOld s h).1.ne rfl
  have hCL : A \ H = (lows H).filter (Bare G s) := by ext x; simp [A, lows, and_comm]
  have hA6 : (A \ H).card = 6 := by rw [hCL]; exact hs6
  have hA3 : (A ∩ H).card = 3 := by
    have hCut := card_sdiff_add_card_inter A H
    omega
  have hNoLocal : ¬ OrdinaryLocal G A := by
    intro hLocal
    have hFloor : 52 ≤ effective G A := effective_floor_at_local_nine hG hNo14 hA hLocal hA9
    have hRaw := bareDegree_sum_eq_effective_add_excess hA
    change (∑ z ∈ A, bareDegree G z) = effective G A + _ at hRaw
    have hCap := independent_bare_sum_high_low_cap (I := A) (r := 9) hLowGrade
      (fun z hz => hGrade z (mem_inter.mp hz).2)
    have hKeep : bareContacts G A s = 9 := by
      change (A.filter (Bare G s)).card = 9
      rw [filter_eq_self.mpr hOld, hA9]
    have hCharge := single_le_sum (s := univ \ A) (f := fun z => bareContacts G A z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hsA⟩)
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hA hNoLocal
  let S := I ∩ H
  let Y := (H \ I).erase s
  let D := fun z => 9 - bareDegree G z
  let E := fun z => 7 - spokes G H z
  let Q := fun z => 2 - bareContacts G S z
  have hI10 : I.card = 10 := by rw [hStep.size, hA9]
  have hChain : EnlargementChain A I 1 := .step hStep.size hStep.lost (.refl I)
  obtain ⟨hsI, hKeep⟩ := retained_center_contact hOld hI hChain (by omega)
  change A.card - 1 ≤ bareContacts G I s at hKeep
  have hLowLoss := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) s hStep
  have hLowOld : bareContacts G (A \ H) s = 6 := by
    change ((A \ H).filter (Bare G s)).card = 6
    rw [filter_eq_self.mpr (fun z hz => hOld z (mem_sdiff.mp hz).1), hA6]
  have hLowKeep : 5 ≤ bareContacts G (I \ H) s := by omega
  have hGrow := enlargement_chain_high_count (H := H) hChain
  change S.card + ((A ∩ H) \ I).card ≤ (A ∩ H).card + 2 * 1 at hGrow
  have hS5 : S.card = 5 := by
    by_contra! hNot
    exact ten_no_width_four_retaining_six_of_grade_le_nine hG hNo14 hAlpha hLowGrade
      hGrade (u := s) hI hI10 (by change S.card ≤ 4; omega) (by omega)
  have hKeepHigh : A ∩ H ⊆ S := by
    have hNone : ((A ∩ H) \ I).card = 0 := by omega
    have hSub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hNone)
    exact fun z hz => mem_inter.mpr ⟨hSub hz, (mem_inter.mp hz).2⟩
  have hFloor := ten_centered_bare_sum_lower hG hNo14 hAlpha hI hI10 hsI
    (by omega : 8 ≤ bareContacts G I s)
  have hCap := ten_bare_sum_add_grade_deficit_cap hAlpha hLowGrade I
  change (∑ z ∈ I, bareDegree G z) + (∑ z ∈ S, (10 - bareDegree G z)) ≤
    5 * I.card + 5 * S.card at hCap
  have hDelta : (∑ z ∈ S, (10 - bareDegree G z)) = S.card + ∑ z ∈ S, D z := by
    have hEach (z : Fin 67) (hz : z ∈ S) : 10 - bareDegree G z = 1 + D z := by
      have hB := hGrade z (mem_inter.mp hz).2
      change 10 - bareDegree G z = 1 + (9 - bareDegree G z)
      omega
    rw [sum_congr rfl hEach, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  have hD : (∑ z ∈ S, D z) ≤ 1 := by omega
  have hMarked := ten_twelve_high_marked_seven_spoke_budget hG hNo14 hAlpha hLowGrade
    hH hSpokes hI hI10 (mem_sdiff.mpr ⟨hs, hsI⟩)
  change 63 + bareContacts G (I \ H) s + (∑ z ∈ S, E z) + (∑ z ∈ Y, Q z) ≤ 74 at hMarked
  have hBudget : (∑ z ∈ S, E z) + ∑ z ∈ Y, Q z ≤ 6 := by omega

  have hvS : v ∈ S := by
    by_contra hNo
    have hvI : v ∉ I := fun h => hNo (mem_inter.mpr ⟨h, hv⟩)
    have hvs : v ≠ s := fun h => (show spokes G H s ≠ 7 by omega) (h ▸ hv7)
    have hvY : v ∈ Y := mem_erase.mpr ⟨hvs, mem_sdiff.mpr ⟨hv, hvI⟩⟩
    have hNoBare (z : Fin 67) (hz : z ∈ S) : ¬ Bare G v z := by
      intro hvz
      have hzD := single_le_sum (s := S) (f := D) (fun _ _ => Nat.zero_le _) hz
      have hzMate := ten_twelve_high_sole_seven_spoke_mate_grade_le_seven hG hNo14
        hAlpha hLowGrade hH hSpokes hGrade hv (mem_inter.mp hz).2 hv7 hUnique hvz
      change 9 - bareDegree G z ≤ _ at hzD
      omega
    have hEmpty : S.filter (Bare G v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hNoBare z (mem_filter.mp hz).1 (mem_filter.mp hz).2
    have hQv : Q v = 2 := by
      change 2 - (S.filter (Bare G v)).card = 2
      simp [hEmpty]
    have hQ := single_le_sum (s := Y) (f := Q) (fun _ _ => Nat.zero_le _) hvY
    have hEEach (z : Fin 67) (hz : z ∈ S) : 1 ≤ E z := by
      have hzH := (mem_inter.mp hz).2
      have hzCap := hSpokes z hzH
      have hzNe : spokes G H z ≠ 7 := fun h => hNo (hUnique z hzH h ▸ hz)
      change 1 ≤ 7 - spokes G H z
      omega
    have hESum := sum_le_sum (s := S) hEEach
    simp only [sum_const, smul_eq_mul, mul_one, hS5] at hESum
    omega
  have hvCap := ten_seven_spoke_grade_le_eight_of_twelve_highs hG hNo14 hAlpha hLowGrade
    hH hv hv7
  have hvD := single_le_sum (s := S) (f := D) (fun _ _ => Nat.zero_le _) hvS
  change 9 - bareDegree G v ≤ _ at hvD
  have hv8 : bareDegree G v = 8 := by omega
  have hvOne : D v = 1 := by simp [D, hv8]
  have hDSplit := sum_erase_add S D hvS
  have hOther9 (z : Fin 67) (hz : z ∈ S.erase v) : bareDegree G z = 9 := by
    have hzD := single_le_sum (s := S.erase v) (f := D) (fun _ _ => Nat.zero_le _) hz
    have hzCap := hGrade z (mem_inter.mp (mem_of_mem_erase hz)).2
    change 9 - bareDegree G z ≤ _ at hzD
    omega
  have hSix (z : Fin 67) (hz : z ∈ S.erase v) : spokes G H z ≤ 6 := by
    have hzH := (mem_inter.mp (mem_of_mem_erase hz)).2
    have hzCap := hSpokes z hzH
    have hzNe : spokes G H z ≠ 7 := fun h => (ne_of_mem_erase hz) (hUnique z hzH h)
    omega
  have hEEach (z : Fin 67) (hz : z ∈ S.erase v) : E z = 1 + (6 - spokes G H z) := by
    have hz6 := hSix z hz
    change 7 - spokes G H z = _
    omega
  have hESplit := sum_erase_add S E hvS
  have hEv : E v = 0 := by simp [E, hv7]
  rw [hEv, add_zero, sum_congr rfl hEEach, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    at hESplit
  have hFour : (S.erase v).card = 4 := by rw [card_erase_of_mem hvS, hS5]
  rw [hFour] at hESplit
  have hFine : (∑ w ∈ S.erase v, (6 - spokes G H w)) +
      ManyHigh.markedShortage G H I s ≤ 2 := by
    change _ + (∑ w ∈ Y, Q w) ≤ 2
    omega
  refine ⟨I, hI, hI10, hvS, hS5, hv8, ?_, ?_, hFine⟩
  · intro z hz
    refine mem_erase.mpr ⟨?_, hKeepHigh hz⟩
    intro h
    have hsv : Bare G s v := h ▸ hOld z (mem_inter.mp hz).1
    exact ten_twelve_high_seven_spoke_no_grade_nine_mate hG hNo14 hAlpha hLowGrade
      hH hSpokes hGrade hv hs hv7 (sole_seven_bare_symm hsv) hs9
  · intro z hz
    have hTerm := single_le_sum (s := S.erase v) (f := fun w => 6 - spokes G H w)
      (fun _ _ => Nat.zero_le _) hz
    exact ⟨hOther9 z hz, by omega, hSix z hz⟩

open Classical in
theorem ten_sole_seven_spoke_six_spoke_grade_nine_mate_profile
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ w ∉ H, bareDegree G w ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (hGrade : ∀ w ∈ H, bareDegree G w ≤ 9)
    {v s z : Fin 67} (hv : v ∈ H) (hv7 : spokes G H v = 7)
    (hUnique : ∀ w ∈ H, spokes G H w = 7 → w = v)
    (hs : s ∈ H) (hs6 : spokes G H s = 6) (hs9 : bareDegree G s = 9)
    (hz : z ∈ H) (hsz : Bare G s z) :
    bareDegree G z = 9 ∧ 4 ≤ spokes G H z := by
  obtain ⟨I, _, _, _, _, _, hKeep, hProfile, _⟩ :=
    ten_sole_seven_spoke_six_spoke_grade_nine_rotation hG hNo14 hAlpha hLowGrade
      hH hSpokes hGrade hv hv7 hUnique hs hs6 hs9
  have hIn := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hsz⟩, hz⟩)
  exact ⟨(hProfile z hIn).1, (hProfile z hIn).2.1⟩

#print axioms ten_sole_seven_spoke_six_spoke_grade_nine_rotation
#print axioms ten_sole_seven_spoke_six_spoke_grade_nine_mate_profile

end
end Erdos151.Order67.ElevenHighThirteen
