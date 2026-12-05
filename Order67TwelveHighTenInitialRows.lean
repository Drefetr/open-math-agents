import Order67TwelveHighTenInitialFoundation

/-! Four-high maximum ten-sets near an omitted hub in the twelve-high case. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open TwelveHighUpper (low_contacts_drop_at_most_one omitted_of_positive_low_contacts)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem ten_twelve_high_marked_spoke_deficit_bound (hG : G.CliqueFree 4)
    (hNo14 : ∀ T, Safe G T → T.card ≤ 13) (hAlpha : G.indepNum = 10)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hu : u ∈ H \ I) :
    63 + bareContacts G (I \ H) u + ∑ v ∈ I ∩ H, (8 - spokes G H v) ≤
      74 + (I ∩ H).card := by
  let c : ManyHigh.Context G H := ⟨hG, hNo14, hH.trans_le (by decide), hLowGrade,
    fun v _ => ten_spokes_le_eight_of_low_grades hG hNo14 hAlpha hLowGrade v⟩
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten hG hNo14 hI
    (ordinary_local_of_maximum_independent hI (hI10.trans hAlpha.symm)) hI10
  have hMark := c.marked_budget hI hu
  change effective G I + bareContacts G (I \ H) u + (∑ v ∈ I ∩ H, (8 - spokes G H v)) +
    ManyHigh.markedShortage G H I u ≤ 5 * I.card + 2 * H.card + (I ∩ H).card at hMark
  omega

open Classical in
private theorem ten_selected_spoke_grade_tradeoff (hG : G.CliqueFree 4)
    (hNo14 : ∀ T, Safe G T → T.card ≤ 13) (hAlpha : G.indepNum = 10)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (v : Fin 67) :
    3 ≤ (8 - spokes G H v) + 2 * (10 - bareDegree G v) := by
  have hB := (bare_degree_le_independence_number G v).trans hAlpha.le
  have hC := ten_spokes_le_eight_of_low_grades hG hNo14 hAlpha hLowGrade v
  by_cases hTen : bareDegree G v = 10
  · have hCap := ten_grade_ten_spokes_le_five_of_low_grades hG hNo14 hAlpha hLowGrade hTen
    omega
  by_cases hNine : bareDegree G v = 9
  · have hNotEight : spokes G H v ≠ 8 := fun hEight =>
      (show bareDegree G v ≠ 8 by omega)
        (ten_eight_spoke_grade_eq_eight hG hNo14 hAlpha hLowGrade hEight)
    omega
  omega

open Classical in
private theorem ten_four_with_low_retention_budgets (hG : G.CliqueFree 4)
    (hNo14 : ∀ T, Safe G T → T.card ≤ 13) (hAlpha : G.indepNum = 10)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hu : u ∈ H) (hWidth : (I ∩ H).card ≤ 4) (hLow : 6 ≤ bareContacts G (I \ H) u) :
    (I ∩ H).card = 4 ∧ (∑ v ∈ I ∩ H, (10 - bareDegree G v)) ≤ 3 ∧
      (∑ v ∈ I ∩ H, (8 - spokes G H v)) ≤ 9 := by
  have huI := omitted_of_positive_low_contacts hI
    (by omega : 0 < bareContacts G (I \ H) u)
  have hPart := bareContacts_partition (I := I) (H := H) (G := G) u
  have hLower := ten_centered_bare_sum_lower hG hNo14 hAlpha hI hI10 huI
    (by omega : 6 ≤ bareContacts G I u)
  have hCap := ten_bare_sum_add_grade_deficit_cap hAlpha hLowGrade I
  have hMark := ten_twelve_high_marked_spoke_deficit_bound hG hNo14 hAlpha hLowGrade hH
    hI hI10 (mem_sdiff.mpr ⟨hu, huI⟩)
  exact ⟨by omega, by omega, by omega⟩

open Classical in
theorem ten_twelve_high_no_width_four_retaining_eight_and_six
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hu : u ∈ H) (hWidth : (I ∩ H).card ≤ 4) (hLow : 6 ≤ bareContacts G (I \ H) u)
    (hTotal : 8 ≤ bareContacts G I u) : False := by
  obtain ⟨hFour, _, hE⟩ := ten_four_with_low_retention_budgets hG hNo14 hAlpha hLowGrade
    hH hI hI10 hu hWidth hLow
  have huI := omitted_of_positive_low_contacts hI
    (by omega : 0 < bareContacts G (I \ H) u)
  have hLower := ten_centered_bare_sum_lower hG hNo14 hAlpha hI hI10 huI hTotal
  have hCap := ten_bare_sum_add_grade_deficit_cap hAlpha hLowGrade I
  have hSum := sum_le_sum (s := I ∩ H)
    (fun v _ => ten_selected_spoke_grade_tradeoff hG hNo14 hAlpha hLowGrade v)
  simp only [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, hFour] at hSum
  omega

open Classical in
theorem ten_seven_spoke_grade_le_eight_of_twelve_highs
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) : bareDegree G u ≤ 8 := by
  by_contra! hLarge
  have hTop := (bare_degree_le_independence_number G u).trans hAlpha.le
  have hNotTen : bareDegree G u ≠ 10 := by
    intro hTen
    have hCap := ten_grade_ten_spokes_le_five_of_low_grades hG hNo14 hAlpha hLowGrade hTen
    omega
  have hu9 : bareDegree G u = 9 := by omega
  let A := univ.filter (Bare G u)
  have hA9 : A.card = 9 := hu9
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ u
  have hOld (v : Fin 67) (hv : v ∈ A) : Bare G u v := (mem_filter.mp hv).2
  have hCL : A \ H = (lows H).filter (Bare G u) := by ext v; simp [A, lows, and_comm]
  have hA7 : (A \ H).card = 7 := by rw [hCL]; exact hu7
  have hWidth : (A ∩ H).card = 2 := by
    have hPart := card_sdiff_add_card_inter A H
    omega
  have hNoLocal : ¬ OrdinaryLocal G A := by
    intro hLocal
    have hFloor : 52 ≤ effective G A := effective_floor_at_local_nine hG hNo14 hA hLocal hA9
    have hRaw := bareDegree_sum_eq_effective_add_excess hA
    change (∑ v ∈ A, bareDegree G v) = effective G A + _ at hRaw
    have hCap := ten_bare_sum_cap_of_low_grades hAlpha hLowGrade A
    have huA : u ∉ A := fun hv => (hOld u hv).1.ne rfl
    have hCost := single_le_sum (s := univ \ A) (f := fun v => bareContacts G A v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huA⟩)
    have hAll : bareContacts G A u = 9 := by
      change (A.filter (Bare G u)).card = 9
      rw [filter_eq_self.mpr hOld, hA9]
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hA hNoLocal
  have hI10 : I.card = 10 := by rw [hStep.size, hA9]
  have hIWidth := step_high_bound (H := H) hStep
  have hChain : EnlargementChain A I 1 := .step hStep.size hStep.lost (.refl I)
  obtain ⟨_, hKeep⟩ := retained_center_contact hOld hI hChain (by omega)
  change A.card - 1 ≤ bareContacts G I u at hKeep
  have hLowKeep := low_contacts_drop_at_most_one (H := H) u hStep
  have hLowA : bareContacts G (A \ H) u = 7 := by
    change ((A \ H).filter (Bare G u)).card = 7
    rw [filter_eq_self.mpr (fun v hv => hOld v (mem_sdiff.mp hv).1), hA7]
  exact ten_twelve_high_no_width_four_retaining_eight_and_six hG hNo14 hAlpha hLowGrade hH
    hI hI10 hu (by omega) (by omega) (by omega)

open Classical in
theorem ten_grade_nine_six_spoke_neighbors_bare_of_twelve_highs
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    {u x : Fin 67} (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hx : G.Adj u x) : Bare G u x := by
  by_contra hxBare
  let A := univ.filter (Bare G u)
  let I := insert x A
  have hA9 : A.card = 9 := hu9
  have hxA : x ∉ A := fun hxA => hxBare (mem_filter.mp hxA).2
  have hOld (v : Fin 67) (hv : v ∈ A) : Bare G u v := (mem_filter.mp hv).2
  have hI : G.IsIndepSet I := indep_insert_of_misses (bareNeighbors_independent G univ u)
    (fun v hv hEdge => (hOld v hv).2 ⟨x, hx.symm, hEdge⟩)
  have hI10 : I.card = 10 := by
    change (insert x A).card = 10
    rw [card_insert_of_notMem hxA, hA9]
  have hKeep : A.card ≤ bareContacts G I u := card_le_card
    (show A ⊆ I.filter (Bare G u) from
      fun v hv => mem_filter.mpr ⟨mem_insert_of_mem hv, hOld v hv⟩)
  have hC : A \ H = (lows H).filter (Bare G u) := by ext v; simp [A, lows, and_comm]
  have hLowA : (A \ H).card = 6 := by rw [hC]; exact hu6
  have hPart := card_sdiff_add_card_inter A H
  have hSub : I ∩ H ⊆ insert x (A ∩ H) := by
    intro v hv
    obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
    rcases mem_insert.mp hvI with rfl | hvA
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hvA, hvH⟩)
  have hWidth := (card_le_card hSub).trans (card_insert_le x (A ∩ H))
  have hLowSub : A \ H ⊆ (I \ H).filter (Bare G u) := by
    intro v hv
    obtain ⟨hvA, hvH⟩ := mem_sdiff.mp hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hvA, hvH⟩, hOld v hvA⟩
  have hLowKeep : (A \ H).card ≤ bareContacts G (I \ H) u := card_le_card hLowSub
  exact ten_twelve_high_no_width_four_retaining_eight_and_six hG hNo14 hAlpha hLowGrade hH
    hI hI10 hu (by omega) (by omega) (by omega)

open Classical in
theorem ten_twelve_high_retained_four_one_impure
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hu : u ∈ H) (hWidth : (I ∩ H).card ≤ 4) (hLow : 6 ≤ bareContacts G (I \ H) u)
    {x y : Fin 67} (hx : x ∈ I ∩ H) (hy : y ∈ I ∩ H) (hxy : x ≠ y) :
    (∀ w, G.Adj x w → Bare G x w) ∨ (∀ w, G.Adj y w → Bare G y w) := by
  by_contra hImpure
  let S := I ∩ H
  let D := fun v => 10 - bareDegree G v
  let E := fun v => 8 - spokes G H v
  let R := (S.erase x).erase y
  obtain ⟨hS4, hD, hE⟩ := ten_four_with_low_retention_budgets hG hNo14 hAlpha hLowGrade
    hH hI hI10 hu hWidth hLow
  change S.card = 4 at hS4
  change (∑ v ∈ S, D v) ≤ 3 at hD
  change (∑ v ∈ S, E v) ≤ 9 at hE
  have hxS : x ∈ S := hx
  have hyErase : y ∈ S.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
  have hR2 : R.card = 2 := by
    change ((S.erase x).erase y).card = 2
    rw [card_erase_of_mem hyErase, card_erase_of_mem hxS, hS4]
  have hSplit (f : Fin 67 → Nat) :
      (∑ v ∈ R, f v) + f y + f x = ∑ v ∈ S, f v := by
    have h1 := sum_erase_add S f hxS
    have h2 := sum_erase_add (S.erase x) f hyErase
    change (∑ v ∈ R, f v) + f y = ∑ v ∈ S.erase x, f v at h2
    rw [h2, h1]
  have hSplitD := hSplit D
  have hSplitE := hSplit E
  have hTrade := sum_le_sum (s := R) (fun v _ =>
    ten_selected_spoke_grade_tradeoff hG hNo14 hAlpha hLowGrade v)
  change (∑ _v ∈ R, (3 : Nat)) ≤ ∑ v ∈ R, (E v + 2 * D v) at hTrade
  simp only [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, hR2] at hTrade
  have hImpureBudget (v : Fin 67) (hv : v ∈ S) (hNot : ¬ (∀ z, G.Adj v z → Bare G v z)) :
      1 ≤ D v ∧ 1 ≤ E v ∧ (D v = 1 → 3 ≤ E v) := by
    have hB := (bare_degree_le_independence_number G v).trans hAlpha.le
    have hC := ten_spokes_le_eight_of_low_grades hG hNo14 hAlpha hLowGrade v
    have hNotTen : bareDegree G v ≠ 10 := fun h =>
      hNot (fun _ hz => ten_grade_ten_neighbors_bare hAlpha h hz)
    have hNotEight : spokes G H v ≠ 8 := fun h =>
      hNot (fun _ hz => (mem_filter.mp
        (ten_eight_spoke_neighbors_low_and_bare hG hNo14 hAlpha hLowGrade h hz)).2)
    have hFirst : 1 ≤ D v := by change 1 ≤ 10 - bareDegree G v; omega
    have hSecond : 1 ≤ E v := by change 1 ≤ 8 - spokes G H v; omega
    refine ⟨hFirst, hSecond, fun hTiny => ?_⟩
    change 10 - bareDegree G v = 1 at hTiny
    change 3 ≤ 8 - spokes G H v
    have hNine : bareDegree G v = 9 := by omega
    have hNotSeven : spokes G H v ≠ 7 := fun h =>
      (show ¬ bareDegree G v ≤ 8 by omega)
        (ten_seven_spoke_grade_le_eight_of_twelve_highs hG hNo14 hAlpha hLowGrade hH
          (mem_inter.mp hv).2 h)
    have hNotSix : spokes G H v ≠ 6 := fun h =>
      hNot (fun _ hz => ten_grade_nine_six_spoke_neighbors_bare_of_twelve_highs
        hG hNo14 hAlpha hLowGrade hH (mem_inter.mp hv).2 hNine h hz)
    omega
  obtain ⟨hDx, hEx, hTinyX⟩ := hImpureBudget x hx (fun h => hImpure (Or.inl h))
  obtain ⟨hDy, hEy, hTinyY⟩ := hImpureBudget y hy (fun h => hImpure (Or.inr h))
  by_cases hxOne : D x = 1 <;> by_cases hyOne : D y = 1
  · have := hTinyX hxOne
    have := hTinyY hyOne
    omega
  · have := hTinyX hxOne
    omega
  · have := hTinyY hyOne
    omega
  · omega

#print axioms ten_twelve_high_marked_spoke_deficit_bound
#print axioms ten_twelve_high_no_width_four_retaining_eight_and_six
#print axioms ten_seven_spoke_grade_le_eight_of_twelve_highs
#print axioms ten_grade_nine_six_spoke_neighbors_bare_of_twelve_highs
#print axioms ten_twelve_high_retained_four_one_impure

end
end Erdos151.Order67.ElevenHighThirteen
