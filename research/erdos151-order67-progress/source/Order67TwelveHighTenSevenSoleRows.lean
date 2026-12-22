import Order67TwelveHighTenSevenSolePurity

/-! Maximum ten-sets near the sole seven-spoke high. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open TwelveHighUpper (omitted_of_positive_low_contacts)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem ten_sole_seven_spoke_width_four_profile
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ w ∉ H, bareDegree G w ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (hGrade : ∀ w ∈ H, bareDegree G w ≤ 9)
    {I : Finset (Fin 67)} {v : Fin 67} (hv : v ∈ H) (hv7 : spokes G H v = 7)
    (hUnique : ∀ w ∈ H, spokes G H w = 7 → w = v)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (hLow : 4 ≤ bareContacts G (I \ H) v) :
    (I ∩ H).card = 4 ∧
      (∑ w ∈ I ∩ H, (9 - bareDegree G w)) + bareContacts G (I \ H) v ≤ 5 ∧
      (∑ w ∈ I ∩ H, (6 - spokes G H w)) + ManyHigh.markedShortage G H I v +
        bareContacts G (I \ H) v ≤ 7 ∧
      ∀ w ∈ I ∩ H, ¬ (∀ a ∉ H, G.Adj w a → Bare G w a) →
        bareDegree G w = 8 ∧ spokes G H w ≤ 5 ∧
          ∃ u ∈ H, spokes G H u = 6 ∧ bareDegree G u = 9 := by
  let S := I ∩ H
  let D := fun w => 9 - bareDegree G w
  let E := fun w => 6 - spokes G H w
  have hvI := omitted_of_positive_low_contacts hI
    (by omega : 0 < bareContacts G (I \ H) v)
  have hSplit := bareContacts_partition (G := G) (I := I) (H := H) v
  have hLowTotal : bareContacts G (I \ H) v ≤ bareContacts G I v := by omega
  have hFloor := ten_centered_bare_sum_lower hG hNo14 hAlpha hI hI10 hvI hLowTotal
  have hCap := ten_bare_sum_add_grade_deficit_cap hAlpha hLowGrade I
  change (∑ w ∈ I, bareDegree G w) + (∑ w ∈ S, (10 - bareDegree G w)) ≤
    5 * I.card + 5 * S.card at hCap
  have hDelta : (∑ w ∈ S, (10 - bareDegree G w)) = S.card + ∑ w ∈ S, D w := by
    have hEach (w : Fin 67) (hw : w ∈ S) : 10 - bareDegree G w = 1 + D w := by
      have hB := hGrade w (mem_inter.mp hw).2
      change 10 - bareDegree G w = 1 + (9 - bareDegree G w)
      omega
    rw [sum_congr rfl hEach, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  change S.card ≤ 4 at hWidth
  have hS4 : S.card = 4 := by omega
  have hGradeBudget : (∑ w ∈ S, D w) + bareContacts G (I \ H) v ≤ 5 := by omega
  have hSix (w : Fin 67) (hw : w ∈ S) : spokes G H w ≤ 6 := by
    obtain ⟨hwI, hwH⟩ := mem_inter.mp hw
    have hCap := hSpokes w hwH
    have hNe : spokes G H w ≠ 7 := fun h => hvI (hUnique w hwH h ▸ hwI)
    omega
  have hChange (w : Fin 67) (hw : w ∈ S) : 7 - spokes G H w = 1 + E w := by
    have hCap := hSix w hw
    change 7 - spokes G H w = 1 + (6 - spokes G H w)
    omega
  have hMarked := ten_twelve_high_marked_seven_spoke_budget hG hNo14 hAlpha hLowGrade
    hH hSpokes hI hI10 (mem_sdiff.mpr ⟨hv, hvI⟩)
  change 63 + bareContacts G (I \ H) v + (∑ w ∈ S, (7 - spokes G H w)) +
    ManyHigh.markedShortage G H I v ≤ 74 at hMarked
  rw [sum_congr rfl hChange, sum_add_distrib, sum_const, smul_eq_mul, mul_one, hS4] at hMarked
  have hSpokeBudget : (∑ w ∈ S, E w) + ManyHigh.markedShortage G H I v +
      bareContacts G (I \ H) v ≤ 7 := by omega
  refine ⟨hS4, hGradeBudget, hSpokeBudget, ?_⟩
  intro w hw hBad
  have hwH := (mem_inter.mp hw).2
  have hwCap := hGrade w hwH
  have hwSix := hSix w hw
  have hwTerm := single_le_sum (s := S) (f := D) (fun _ _ => Nat.zero_le _) hw
  change 9 - bareDegree G w ≤ _ at hwTerm
  have hwE := single_le_sum (s := S) (f := E) (fun _ _ => Nat.zero_le _) hw
  change 6 - spokes G H w ≤ _ at hwE
  have hwC3 : 3 ≤ spokes G H w := by omega
  have hwCNe6 : spokes G H w ≠ 6 := by
    intro hw6
    apply hBad
    intro a ha hwa
    by_cases hw9 : bareDegree G w = 9
    · exact ten_grade_nine_six_spoke_neighbors_bare_of_twelve_highs hG hNo14 hAlpha
        hLowGrade hH hwH hw9 hw6 hwa
    · exact ten_six_spoke_grade_eight_low_neighbors_bare_of_grade_le_nine hG hNo14 hAlpha
        hLowGrade hGrade (by omega) hw6 ha hwa
  have hwCNe5IfNine (hw9 : bareDegree G w = 9) : spokes G H w ≠ 5 := by
    intro hw5
    apply hBad
    intro a _ hwa
    exact ten_sole_seven_spoke_five_spoke_grade_nine_pure hG hNo14 hAlpha hLowGrade
      hH hSpokes hGrade hv hv7 hUnique hwH hw5 hw9 hwa
  have hExists : ∃ u ∈ H, spokes G H u = 6 ∧ bareDegree G u = 9 := by
    by_contra hAbsent
    let F := fun u => D u + E u
    have hEach (u : Fin 67) (hu : u ∈ S) : 1 ≤ F u := by
      have huH := (mem_inter.mp hu).2
      have huB := hGrade u huH
      have huC := hSix u hu
      change 1 ≤ (9 - bareDegree G u) + (6 - spokes G H u)
      by_cases hSixU : spokes G H u = 6
      · have hTest : bareDegree G u ≠ 9 := fun h => hAbsent ⟨u, huH, hSixU, h⟩
        omega
      · omega
    have hOthers := sum_le_sum (s := S.erase w) (fun u hu => hEach u (mem_of_mem_erase hu))
    have hThree : (S.erase w).card = 3 := by rw [card_erase_of_mem hw, hS4]
    simp only [sum_const, smul_eq_mul, mul_one, hThree] at hOthers
    have hSum := sum_erase_add S F hw
    have hSplit : (∑ u ∈ S, F u) = (∑ u ∈ S, D u) + ∑ u ∈ S, E u := by
      change (∑ u ∈ S, (D u + E u)) = _
      rw [sum_add_distrib]
    rw [hSplit] at hSum
    change (∑ u ∈ S.erase w, F u) + ((9 - bareDegree G w) + (6 - spokes G H w)) =
      (∑ u ∈ S, D u) + ∑ u ∈ S, E u at hSum
    have hNe := hwCNe5IfNine
    by_cases hw9 : bareDegree G w = 9
    · have := hNe hw9
      omega
    · omega
  have hw8 : bareDegree G w = 8 := by
    by_contra hNe
    have hw9 : bareDegree G w = 9 := by omega
    have hwCNe5 := hwCNe5IfNine hw9
    apply hBad
    intro a _ hwa
    exact ten_sole_seven_spoke_three_or_four_spoke_grade_nine_pure hG hNo14 hAlpha
      hLowGrade hH hSpokes hGrade hv hv7 hUnique hExists hwH ⟨hwC3, by omega⟩ hw9 hwa
  exact ⟨hw8, by omega, hExists⟩

open Classical in
theorem ten_sole_seven_spoke_adjacent_grade_eight_holders_rotation
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ w ∉ H, bareDegree G w ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (hGrade : ∀ w ∈ H, bareDegree G w ≤ 9)
    {I : Finset (Fin 67)} {v a p x y : Fin 67} (hv : v ∈ H) (hv7 : spokes G H v = 7)
    (hUnique : ∀ w ∈ H, spokes G H w = 7 → w = v) (ha : a ∉ H)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hWidth : (I ∩ H).card ≤ 4)
    (hRetain : 4 ≤ bareContacts G (I \ H) v)
    (hp : p ∈ I ∩ H) (hx : x ∈ I ∩ H) (hy : y ∈ H)
    (hpa : Bare G p a) (hxa : G.Adj x a) (hya : G.Adj y a) (hxy : G.Adj x y)
    (hx8 : bareDegree G x = 8) (hy8 : bareDegree G y = 8)
    (hx5 : spokes G H x ≤ 5) (hy5 : spokes G H y ≤ 5) :
    bareDegree G p = 9 ∧ spokes G H p = 6 ∧
      (∀ w ∈ I ∩ H, w ≠ x → bareDegree G w = 9) ∧
      ∀ w ∈ (H \ I).erase v, w ≠ y → 2 ≤ bareContacts G (I ∩ H) w := by
  obtain ⟨hI4, hBareBudget, hSpokeBudget, hProfile⟩ :=
    ten_sole_seven_spoke_width_four_profile hG hNo14 hAlpha hLowGrade hH hSpokes hGrade
      hv hv7 hUnique hI hI10 hWidth hRetain
  have hxBad : ¬ (∀ w ∉ H, G.Adj x w → Bare G x w) := fun h =>
    (h a ha hxa).2 ⟨y, hxy.symm, hya⟩
  have hExist := (hProfile x hx hxBad).2.2
  let S := I ∩ H
  let Y := (H \ I).erase v
  let D := fun w => 9 - bareDegree G w
  let E := fun w => 6 - spokes G H w
  let Q := fun w => 2 - bareContacts G S w
  have hpx : p ≠ x := by
    intro h
    have hBare : Bare G x a := h ▸ hpa
    exact hBare.2 ⟨y, hxy.symm, hya⟩
  change (∑ w ∈ S, D w) + bareContacts G (I \ H) v ≤ 5 at hBareBudget
  change (∑ w ∈ S, E w) + (∑ w ∈ Y, Q w) + bareContacts G (I \ H) v ≤ 7 at hSpokeBudget
  have hDSplit := sum_erase_add S D hx
  have hDx : D x = 1 := by simp [D, hx8]
  have hOther9 (w : Fin 67) (hw : w ∈ S) (hNe : w ≠ x) : bareDegree G w = 9 := by
    have hwCap := hGrade w (mem_inter.mp hw).2
    have hTerm := single_le_sum (s := S.erase x) (f := D)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hNe, hw⟩)
    change 9 - bareDegree G w ≤ _ at hTerm
    omega
  have hp9 := hOther9 p hp hpx
  have hvI := omitted_of_positive_low_contacts hI
    (by omega : 0 < bareContacts G (I \ H) v)
  have hSix (w : Fin 67) (hw : w ∈ S) : spokes G H w ≤ 6 := by
    obtain ⟨hwI, hwH⟩ := mem_inter.mp hw
    have hCap := hSpokes w hwH
    have hNe : spokes G H w ≠ 7 := fun h => hvI (hUnique w hwH h ▸ hwI)
    omega
  have hyI : y ∉ I := fun h => hI (mem_inter.mp hx).1 h hxy.ne hxy
  have hyv : y ≠ v := fun h => (show spokes G H y ≠ 7 by omega) (h.symm ▸ hv7)
  have hyY : y ∈ Y := mem_erase.mpr ⟨hyv, mem_sdiff.mpr ⟨hy, hyI⟩⟩
  let R := (S.erase x).erase p
  let T := R.filter (fun w => spokes G H w ≤ 5)
  have hpR : p ∈ S.erase x := mem_erase.mpr ⟨hpx, hp⟩
  have hR2 : R.card = 2 := by
    change ((S.erase x).erase p).card = 2
    rw [card_erase_of_mem hpR, card_erase_of_mem hx, hI4]
  have hT2 : T.card ≤ 2 := (card_le_card (filter_subset _ _)).trans_eq hR2
  have hYSub : S.filter (Bare G y) ⊆ T := by
    intro w hw
    obtain ⟨hwS, hyw⟩ := mem_filter.mp hw
    have hwNeX : w ≠ x := by
      intro h
      subst w
      exact hyw.2 ⟨a, hya.symm, hxa.symm⟩
    have hwNeP : w ≠ p := by
      intro h
      subst w
      exact hpa.2 ⟨y, hyw.1, hya⟩
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hwNeP, mem_erase.mpr ⟨hwNeX, hwS⟩⟩, ?_⟩
    have hUpper := hSix w hwS
    by_contra! hLarge
    have hw6 : spokes G H w = 6 := by omega
    have hw9 := hOther9 w hwS hwNeX
    have hwy : Bare G w y := ⟨hyw.1.symm, fun ⟨z, hzw, hzy⟩ => hyw.2 ⟨z, hzy, hzw⟩⟩
    have hY := ten_sole_seven_spoke_six_spoke_grade_nine_mate_profile hG hNo14 hAlpha
      hLowGrade hH hSpokes hGrade hv hv7 hUnique (mem_inter.mp hwS).2 hw6 hw9 hy hwy
    omega
  have hYCap : bareContacts G S y ≤ T.card := card_le_card hYSub
  have hShortY : 2 - T.card ≤ Q y := by
    change 2 - T.card ≤ 2 - bareContacts G S y
    omega
  have hQY := single_le_sum (s := Y) (f := Q) (fun _ _ => Nat.zero_le _) hyY
  have hTWeights : T.card ≤ ∑ w ∈ R, E w := by
    have hEach (w : Fin 67) (hw : w ∈ T) : 1 ≤ E w := by
      have hC := (mem_filter.mp hw).2
      change 1 ≤ 6 - spokes G H w
      omega
    have hSum := sum_le_sum (s := T) hEach
    simp only [sum_const, smul_eq_mul, mul_one] at hSum
    exact hSum.trans (sum_le_sum_of_subset_of_nonneg (f := E) (filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _))
  have hEAtX := sum_erase_add S E hx
  have hEAtP := sum_erase_add (S.erase x) E hpR
  change (∑ w ∈ R, E w) + E p = _ at hEAtP
  have hEx : 1 ≤ E x := by change 1 ≤ 6 - spokes G H x; omega
  have hpUpper := hSix p hp
  have hp6 : spokes G H p = 6 := by
    have hpZero : E p = 0 := by omega
    change 6 - spokes G H p = 0 at hpZero
    omega
  refine ⟨hp9, hp6, hOther9, ?_⟩
  intro w hw hwy
  have hPair : insert w ({y} : Finset (Fin 67)) ⊆ Y :=
    insert_subset hw (singleton_subset_iff.mpr hyY)
  have hQPair := sum_le_sum_of_subset_of_nonneg (f := Q) hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (show w ∉ ({y} : Finset (Fin 67)) by simpa using hwy), sum_singleton] at hQPair
  change 2 ≤ bareContacts G S w
  change (2 - bareContacts G S w) + Q y ≤ _ at hQPair
  omega

#print axioms ten_sole_seven_spoke_width_four_profile
#print axioms ten_sole_seven_spoke_adjacent_grade_eight_holders_rotation

end
end Erdos151.Order67.ElevenHighThirteen
