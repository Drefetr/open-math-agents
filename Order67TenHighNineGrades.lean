import Order67TenHighNineNeighbor
import Order67TenHighThirteenRigidity

/-! Grade nine is impossible, and grade eight has at most five low spokes. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.nine_bare_grade_le_eight (c : Context G H)
    (hAlpha : G.indepNum = 9) (u : Fin 67) : bareDegree G u ≤ 8 := by
  by_contra! hLarge
  have hU9 : bareDegree G u = 9 := by
    have := (bare_degree_le_independence_number G u).trans_eq hAlpha
    omega
  have huH : u ∈ H := by
    by_contra hOut
    have := c.lowGrade u hOut
    omega
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let S := B ∩ H
  let P := S.filter fun x => bareDegree G x = 9
  have hB9 : B.card = 9 := hU9
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hLocal := ordinary_local_of_maximum_independent hB (hB9.trans hAlpha.symm)
  have hFloor := c.nine_floor hAlpha B hB hB9
  have hPart := card_sdiff_add_card_inter B H
  change (B \ H).card + S.card = B.card at hPart
  have hHigh := c.high_partition B
  change (H \ B).card + S.card = 10 at hHigh
  have hContact : bareContacts G B u = 9 := by
    change (B.filter (Bare G u)).card = 9
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2), hB9]
  have hLowContact : bareContacts G (B \ H) u = (B \ H).card := by
    change (((B \ H).filter (Bare G u))).card = _
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2)]
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ v ∈ B, bareDegree G v) = effective G B + _ at hRaw
  have hCharge := single_le_sum (f := fun v => bareContacts G B v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
  rw [hContact] at hCharge
  have hGate := independent_bare_sum_high_low_cap c.lowGrade (I := B) (r := 9)
    (fun v _ => (bare_degree_le_independence_number G v).trans hAlpha.le)
  change _ ≤ 5 * (B \ H).card + 9 * S.card at hGate
  have hSpoke (v : Fin 67) (hv : v ∈ S) : spokes G H v ≤ 5 := by
    have hvH := (mem_inter.mp hv).2
    have hCap := c.nine_spokes_le_six hAlpha v hvH
    have hBare := (mem_filter.mp (mem_inter.mp hv).1).2
    by_contra! hBig
    exact c.nine_grade_at_least_eight_no_six_spoke_neighbor hAlpha huH hvH
      (by omega) (by omega) hBare
  have hMark := c.marked_spoke_budget hB (mem_sdiff.mpr ⟨huH, huB⟩)
  rw [hLowContact] at hMark
  change _ ≤ 5 * (B \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ B).card at hMark
  have hSpokeCap : (∑ v ∈ S, spokes G H v) ≤ 5 * S.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := S) hSpoke
  have hS4 : S.card = 4 := by omega
  have hL5 : (B \ H).card = 5 := by omega
  have hLowSum : (∑ v ∈ B \ H, bareDegree G v) ≤ 25 := by
    have h := sum_le_sum (s := B \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    simpa [hL5] using h
  have hCut := sum_sdiff (f := bareDegree G) (show S ⊆ B from inter_subset_left)
  change (∑ v ∈ B \ (B ∩ H), bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hCut
  rw [sdiff_inter_self_left] at hCut
  have hGradeSum : 34 ≤ ∑ v ∈ S, bareDegree G v := by omega
  have hPSub : P ⊆ B := (filter_subset _ _).trans inter_subset_left
  have hPure (v : Fin 67) (hv : v ∈ P) : ∀ z, G.Adj v z → Bare G v z :=
    nine_grade_nine_pure hAlpha (mem_filter.mp hv).2
  have hOrd := ordinary_local_deficit_private_excess_bound c.fourFree hB hLocal hPSub hPure
    (fun v _ => c.degree v)
  have hDef := sum_le_sum_of_subset_of_nonneg (show S ⊆ B from inter_subset_left)
    (f := fun v => 13 - G.degree v) (fun _ _ _ => Nat.zero_le _)
  have hCount : (∑ v ∈ S, if bareDegree G v = 9 then 1 else 0) = P.card := by
    rw [← sum_filter]
    simp [P]
  have hStrict (v : Fin 67) (hLarge : 8 ≤ bareDegree G v) :
      2 * bareDegree G v < 14 + (13 - G.degree v) + (if bareDegree G v = 9 then 1 else 0) := by
    have hMax := (bare_degree_le_independence_number G v).trans_eq hAlpha
    by_cases hNine : bareDegree G v = 9
    · rw [if_pos hNine, pure_vertex_degree_eq_bare_degree (nine_grade_nine_pure hAlpha hNine)]
      omega
    · have := c.nine_large_grade_ordinary_degree_le_ten hAlpha hLarge
      rw [if_neg hNine]
      omega
  have hAt (v : Fin 67) (_ : v ∈ S) :
      2 * bareDegree G v ≤ 14 + (13 - G.degree v) + (if bareDegree G v = 9 then 1 else 0) := by
    by_cases hLarge : 8 ≤ bareDegree G v
    · exact (hStrict v hLarge).le
    · omega
  obtain ⟨v, hv, hvLarge⟩ : ∃ v ∈ S, 8 ≤ bareDegree G v := by
    by_contra! hNone
    have h := sum_le_sum (s := S) (f := bareDegree G) (g := fun _ => (7 : Nat))
      (fun v hv => by have := hNone v hv; omega)
    have hCap : (∑ v ∈ S, bareDegree G v) ≤ 28 := by simpa [hS4] using h
    omega
  have hStrictSum := sum_lt_sum (s := S) hAt ⟨v, hv, hStrict v hvLarge⟩
  simp only [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hS4] at hStrictSum
  rw [hCount] at hStrictSum
  omega

open Classical in
/-- A grade-eight six-spoke center has a maximum-nine successor of width
four whose chosen highs all have grade eight. -/
private theorem Context.nine_grade_eight_six_spoke_successor (c : Context G H)
    (hAlpha : G.indepNum = 9) {u : Fin 67} (hu8 : bareDegree G u = 8)
    (hu6 : spokes G H u = 6) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I ∧
      7 ≤ bareContacts G I u ∧ (I ∩ H).card = 4 ∧
        ∀ x ∈ I ∩ H, bareDegree G x = 8 := by
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  have hB8 : B.card = 8 := hu8
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hBW2 : (B ∩ H).card = 2 := by
    have hPart := card_sdiff_add_card_inter B H
    have hLow : B \ H = (lows H).filter (Bare G u) := by ext v; simp [B, lows]; tauto
    rw [hLow] at hPart
    change spokes G H u + (B ∩ H).card = B.card at hPart
    omega
  have hBContact : bareContacts G B u = 8 := by
    change (B.filter (Bare G u)).card = 8
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2), hB8]
  have hBNot : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hCharge := single_le_sum (s := univ \ B) (f := fun v => bareContacts G B v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
    have hBudget := ordinary_local_deficit_private_excess_bound c.fourFree hB hLocal (empty_subset _)
      (by simp) (fun v _ => c.degree v)
    rw [hBContact] at hCharge
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hB hBNot
  have hI9 : I.card = 9 := by have := hStep.size; omega
  have hWidth := step_high_bound (H := H) hStep
  have hRetained : 7 ≤ bareContacts G I u := by
    have hSub : B ∩ I ⊆ I.filter (Bare G u) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2⟩
    have h := card_le_card hSub
    have hp := card_sdiff_add_card_inter B I
    have hLost := hStep.lost
    change 7 ≤ (I.filter (Bare G u)).card
    omega
  have huI : u ∉ I := by
    intro huI
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < bareContacts G I u by omega)
    exact hI huI (mem_filter.mp hx).1 (mem_filter.mp hx).2.1.ne (mem_filter.mp hx).2.1
  have hPart := card_sdiff_add_card_inter I H
  have hFloor := c.nine_floor hAlpha I hI hI9
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCharge := single_le_sum (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := 8)
    (fun v _ => c.nine_bare_grade_le_eight hAlpha v)
  have hW4 : (I ∩ H).card = 4 := by omega
  have hL5 : (I \ H).card = 5 := by omega
  have hLowSum : (∑ v ∈ I \ H, bareDegree G v) ≤ 25 := by
    have h := sum_le_sum (s := I \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
    simpa [hL5] using h
  have hCut := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hCut
  refine ⟨I, hI, hI9, huI, hRetained, hW4, ?_⟩
  intro v hv
  by_contra hNe
  have hStrict := lt_of_le_of_ne (c.nine_bare_grade_le_eight hAlpha v) hNe
  have hSum := sum_lt_sum (s := I ∩ H) (fun v _ => c.nine_bare_grade_le_eight hAlpha v) ⟨v, hv, hStrict⟩
  have hLess : (∑ v ∈ I ∩ H, bareDegree G v) < 32 := by simpa [hW4] using hSum
  omega

open Classical in
theorem Context.nine_grade_eight_spokes_le_five (c : Context G H)
    (hAlpha : G.indepNum = 9) {u : Fin 67} (hu : u ∈ H) (hu8 : bareDegree G u = 8) :
    spokes G H u ≤ 5 := by
  by_contra! hBig
  have hu6 : spokes G H u = 6 := by have := c.nine_spokes_le_six hAlpha u hu; omega
  obtain ⟨I, _, _, _, hRetain, _, hGrades⟩ := c.nine_grade_eight_six_spoke_successor hAlpha hu8 hu6
  have hEmpty : (I ∩ H).filter (Bare G u) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvI, huv⟩ := mem_filter.mp hv
    have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨x, hxv, hxu⟩ => huv.2 ⟨x, hxu, hxv⟩⟩
    exact c.nine_grade_at_least_eight_no_six_spoke_neighbor hAlpha
      (mem_inter.mp hvI).2 hu (by rw [hGrades v hvI]) hu6 hvu
  have hHigh : bareContacts G (I ∩ H) u = 0 := by simp [bareContacts, hEmpty]
  have hPart := bareContacts_partition (I := I) (H := H) (G := G) u
  have hSub : I \ H ⊆ lows H := fun v hv => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩
  have hLow : bareContacts G (I \ H) u ≤ spokes G H u := card_le_card (filter_subset_filter _ hSub)
  omega

#print axioms Context.nine_bare_grade_le_eight
#print axioms Context.nine_grade_eight_spokes_le_five

end
end Erdos151.Order67.TenHighThirteen
