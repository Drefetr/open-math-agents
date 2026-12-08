import Order67ElevenHighThirteenInitial

/-! Upper-grade restrictions for the thirteen- and fourteen-high branches. -/
namespace Erdos151.Order67.ManyHigh

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective retained_center_contact)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

structure Context (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) where
  fourFree : G.CliqueFree 4
  no14 : ∀ S, Safe G S → S.card ≤ 13
  highCount : H.card ≤ 14
  lowGrade : ∀ v ∉ H, bareDegree G v ≤ 5
  spokesCap : ∀ v ∈ H, spokes G H v ≤ 8

noncomputable def spokeDeficit (G : SimpleGraph (Fin 67)) (H I : Finset (Fin 67)) : ℕ :=
  ∑ v ∈ I ∩ H, (8 - spokes G H v)

noncomputable def markedShortage (G : SimpleGraph (Fin 67)) (H I : Finset (Fin 67))
    (u : Fin 67) : ℕ :=
  ∑ v ∈ (H \ I).erase u, (2 - bareContacts G (I ∩ H) v)

private theorem high_partition (I H : Finset (Fin 67)) :
    (H \ I).card + (I ∩ H).card = H.card := by
  rw [inter_comm I H, card_sdiff_add_card_inter]

open Classical in
private theorem Context.spoke_sum (c : Context G H) (I : Finset (Fin 67)) :
    spokeDeficit G H I + ∑ v ∈ I ∩ H, spokes G H v = 8 * (I ∩ H).card := by
  unfold spokeDeficit
  rw [← sum_add_distrib]
  exact (sum_congr rfl fun v hv => Nat.sub_add_cancel (c.spokesCap v (mem_inter.mp hv).2)).trans
    (by simp [Nat.mul_comm])

open Classical in
/-- The upper cap keeps the shortage at unmarked highs as well as the retained low spokes. -/
theorem Context.marked_budget (c : Context G H) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hu : u ∈ H \ I) :
    effective G I + bareContacts G (I \ H) u + spokeDeficit G H I + markedShortage G H I u ≤
      5 * I.card + 2 * H.card + (I ∩ H).card := by
  let charge (v : Fin 67) := if v = u then bareContacts G (I \ H) v
    else 2 - bareContacts G (I ∩ H) v
  have hMark := bare_packing_marked_cap (H := H) {u} hI
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  simp only [mem_singleton] at hMark
  change (∑ x ∈ I, bareDegree G x) + (∑ v ∈ H \ I, charge v) ≤ _ at hMark
  rw [← sum_erase_add _ _ hu] at hMark
  have hRest : (∑ v ∈ (H \ I).erase u, charge v) = markedShortage G H I u :=
    sum_congr rfl fun v hv => by simp [charge, ne_of_mem_erase hv]
  have hCenter : charge u = bareContacts G (I \ H) u := by simp [charge]
  rw [hRest, hCenter, bareDegree_sum_eq_effective_add_excess hI] at hMark
  change effective G I + _ + (markedShortage G H I u + bareContacts G (I \ H) u) ≤
    5 * (I \ H).card + (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card + _ at hMark
  have hSpoke := c.spoke_sum I
  have hCut := card_sdiff_add_card_inter I H
  have hH := high_partition I H
  omega

open Classical in
theorem Context.unmarked_budget (c : Context G H) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) :
    effective G I + spokeDeficit G H I ≤ 5 * I.card + 2 * H.card + (I ∩ H).card := by
  have hCap := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  change effective G I + _ ≤ 5 * (I \ H).card +
    (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card at hCap
  have hSpoke := c.spoke_sum I
  have hCut := card_sdiff_add_card_inter I H
  have hH := high_partition I H
  omega

open Classical in
theorem Context.raw_partition_bound (c : Context G H) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) ≤
      5 * (I \ H).card + ∑ v ∈ I ∩ H, bareDegree G v := by
  have hLow := sum_le_sum (s := I \ H) fun v hv => c.lowGrade v (mem_sdiff.mp hv).2
  rw [sum_const, smul_eq_mul] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  omega

open Classical in
private theorem Context.raw_deficit_bound (c : Context G H) {I : Finset (Fin 67)} {s : ℕ}
    (hGrade : ∀ v ∈ I ∩ H, bareDegree G v ≤ s + (8 - spokes G H v)) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * (I \ H).card + s * (I ∩ H).card + spokeDeficit G H I := by
  have hSum := sum_le_sum hGrade
  rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm (I ∩ H).card s] at hSum
  change _ ≤ s * (I ∩ H).card + spokeDeficit G H I at hSum
  have hSplit := c.raw_partition_bound I
  omega

open Classical in
noncomputable def bareRow (G : SimpleGraph (Fin 67)) (u : Fin 67) : Finset (Fin 67) :=
  univ.filter (Bare G u)

private theorem bare_row_card (u : Fin 67) : (bareRow G u).card = bareDegree G u := rfl

open Classical in
private theorem bare_row_independent (u : Fin 67) : G.IsIndepSet (bareRow G u) :=
  bareNeighbors_independent G univ u

open Classical in
theorem bare_row_cut (u : Fin 67) :
    (bareRow G u ∩ H).card + spokes G H u = bareDegree G u ∧
      (bareRow G u ∩ H).card = bareContacts G H u := by
  have hLow : bareRow G u \ H = (lows H).filter (Bare G u) := by
    ext v
    simp [bareRow, lows, and_comm]
  have hHigh : bareRow G u ∩ H = H.filter (Bare G u) := by
    ext v
    simp [bareRow, and_comm]
  have hPart := card_sdiff_add_card_inter (bareRow G u) H
  rw [hLow, bare_row_card] at hPart
  exact ⟨(Nat.add_comm _ _).trans hPart, congrArg card hHigh⟩

open Classical in
private theorem bare_chain_low_retention {I : Finset (Fin 67)} {u : Fin 67} {m : ℕ}
    (hChain : EnlargementChain (bareRow G u) I m) :
    spokes G H u - m ≤ bareContacts G (I \ H) u := by
  let C := (lows H).filter (Bare G u)
  have hCB : C ⊆ bareRow G u := fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
  have hRetention := enlargement_chain_retains_lows hChain (empty_subset _) hCB (by simp)
  simp at hRetention
  have hSub : C ∩ I ⊆ (I \ H).filter (Bare G u) := fun v hv =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hv).2,
      (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hv).1).1).2⟩, (mem_filter.mp (mem_inter.mp hv).1).2⟩
  have hCard := card_le_card hSub
  change (C ∩ I).card ≤ bareContacts G (I \ H) u at hCard
  change C.card - m ≤ bareContacts G (I \ H) u
  omega

open Classical in
/-- A bare-neighborhood enlargement pays both the retained-low charge and the centered excess. -/
theorem Context.bare_chain_budgets (c : Context G H) {I : Finset (Fin 67)}
    {u : Fin 67} {m : ℕ} (hu : u ∈ H) (hI : G.IsIndepSet I)
    (hChain : EnlargementChain (bareRow G u) I m) (hm : m < bareDegree G u) :
    (effective G I + (spokes G H u - m) + spokeDeficit G H I + markedShortage G H I u ≤
      5 * I.card + 2 * H.card + (I ∩ H).card) ∧
    (effective G I + (bareDegree G u - m - 2) ≤ ∑ v ∈ I, bareDegree G v) := by
  have hOld (v : Fin 67) (hv : v ∈ bareRow G u) : Bare G u v := (mem_filter.mp hv).2
  obtain ⟨huI, hContacts⟩ := retained_center_contact hOld hI hChain (by rwa [bare_row_card])
  have hMark := c.marked_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
  have hRetain := bare_chain_low_retention (H := H) hChain
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  change bareDegree G u - m ≤ _ at hContacts
  exact ⟨by omega, by omega⟩

open Classical in
/-- A multi-step enlargement chain is impossible once the floor table at its
endpoint exceeds the linear budget obtained from the high-growth bound.  This is
the reusable form of the slope argument: the endpoint's high width grows by at
most `2m`, so the raw budget grows by at most `7m` in the endpoint cardinality. -/
theorem Context.no_chain_of_floor_table (c : Context G H)
    {I₀ I : Finset (Fin 67)} {m : ℕ} (floor : ℕ → ℕ)
    (hI : G.IsIndepSet I) (hChain : EnlargementChain I₀ I m)
    (hLookup : floor (I₀.card + m) ≤ effective G I)
    (hExceeds : 5 * (I₀.card + m) + 2 * H.card + ((I₀ ∩ H).card + 2 * m) <
      floor (I₀.card + m)) : False := by
  have hBudget := c.unmarked_budget hI
  have hHigh := enlargement_chain_high_count (H := H) hChain
  have hSize := (enlargement_chain_bounds hChain).1
  omega

open Classical in
/-- The bare-row specialization of the chain-exclusion lemma, with the start
cardinality and high width computed from `bareDegree` and `bareContacts`. -/
theorem Context.no_bare_chain_of_floor_table (c : Context G H)
    {u : Fin 67} {I : Finset (Fin 67)} {m : ℕ} (floor : ℕ → ℕ)
    (hI : G.IsIndepSet I) (hChain : EnlargementChain (bareRow G u) I m)
    (hLookup : floor (bareDegree G u + m) ≤ effective G I)
    (hExceeds : 5 * (bareDegree G u + m) + 2 * H.card +
      (bareContacts G H u + 2 * m) < floor (bareDegree G u + m)) : False := by
  have hStart : (bareRow G u).card = bareDegree G u := bare_row_card u
  have hWidth : (bareRow G u ∩ H).card = bareContacts G H u :=
    (bare_row_cut (G := G) (H := H) u).2
  refine c.no_chain_of_floor_table floor hI hChain ?_ ?_
  · simpa [hStart] using hLookup
  · simpa [hStart, hWidth] using hExceeds

open Classical in
theorem Context.grade_thirteen_spokes_le_five (c : Context G H) {u : Fin 67}
    (hu : u ∈ H) (hu13 : bareDegree G u = 13) : spokes G H u ≤ 5 := by
  let I := bareRow G u
  have hI := bare_row_independent (G := G) u
  have hSize : I.card = 13 := (bare_row_card u).trans hu13
  have hFloor : 95 ≤ effective G I := effective_floor_at_independent_thirteen c.no14 hI hSize
  have hMark := (c.bare_chain_budgets (I := I) hu hI (.refl I) (by omega)).1
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change I.card = 13 at hSize
  change (I ∩ H).card + spokes G H u = _ at hCut
  have hCount := c.highCount
  omega

open Classical in
theorem Context.grade_thirteen_highs_independent (c : Context G H) :
    G.IsIndepSet (H.filter fun v => bareDegree G v = 13 : Finset (Fin 67)) := by
  intro x hx y hy _ hxy
  obtain ⟨hxH, hx13⟩ := mem_filter.mp hx
  obtain ⟨hyH, hy13⟩ := mem_filter.mp hy
  let X := H.filter (Bare G x)
  let Y := H.filter (Bare G y)
  have hxCount : 8 ≤ X.card := by
    have hCap := c.grade_thirteen_spokes_le_five hxH hx13
    obtain ⟨hSum, hWidth⟩ := bare_row_cut (G := G) (H := H) x
    change _ = X.card at hWidth
    omega
  have hyCount : 8 ≤ Y.card := by
    have hCap := c.grade_thirteen_spokes_le_five hyH hy13
    obtain ⟨hSum, hWidth⟩ := bare_row_cut (G := G) (H := H) y
    change _ = Y.card at hWidth
    omega
  have hDis : Disjoint X Y := disjoint_left.mpr fun v hvX hvY =>
    (mem_filter.mp hvX).2.2 ⟨y, hxy.symm, (mem_filter.mp hvY).2.1⟩
  have hUnion : X ∪ Y ⊆ H := union_subset (filter_subset _ _) (filter_subset _ _)
  have hLe := card_le_card hUnion
  rw [card_union_of_disjoint hDis] at hLe
  have hCount := c.highCount
  omega

open Classical in
private theorem Context.bare_twelve_local (c : Context G H) {u : Fin 67} (hu : u ∈ H)
    (hu12 : bareDegree G u = 12) (hu7 : 7 ≤ spokes G H u) : OrdinaryLocal G (bareRow G u) := by
  by_contra hNot
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step (bare_row_independent u) hNot
  have hChain : EnlargementChain (bareRow G u) J 1 := .step hStep.size hStep.lost (.refl J)
  have hJ13 : J.card = 13 := hStep.size.trans (by rw [bare_row_card, hu12])
  have hFloor : 95 ≤ effective G J := effective_floor_at_independent_thirteen c.no14 hJ hJ13
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  have hBudget := (c.bare_chain_budgets hu hJ hChain (by omega)).1
  have hCount := c.highCount
  omega

open Classical in
private theorem Context.bare_twelve_caps (c : Context G H) {u : Fin 67} (hu : u ∈ H)
    (hu12 : bareDegree G u = 12) (hu7 : 7 ≤ spokes G H u) :
    (84 + spokes G H u + spokeDeficit G H (bareRow G u) ≤
      60 + 2 * H.card + (bareRow G u ∩ H).card) ∧
    (94 ≤ ∑ v ∈ bareRow G u, bareDegree G v) := by
  have hSize : (bareRow G u).card = 12 := (bare_row_card u).trans hu12
  have hI := bare_row_independent (G := G) u
  have hLocal := c.bare_twelve_local hu hu12 hu7
  have hFloor : 84 ≤ effective G (bareRow G u) :=
    effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal hSize
  obtain ⟨hMark, hRaw⟩ := c.bare_chain_budgets hu hI (.refl (bareRow G u)) (by omega)
  exact ⟨by omega, by omega⟩

open Classical in
private theorem Context.eight_spoke_grade_le_eleven (c : Context G H) (hAlpha : G.indepNum ≤ 13)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) : bareDegree G u ≤ 11 := by
  have hMax := (bare_degree_le_independence_number G u).trans hAlpha
  have hNot13 : bareDegree G u ≠ 13 := fun h => by
    have := c.grade_thirteen_spokes_le_five hu h
    omega
  have hNot12 : bareDegree G u ≠ 12 := by
    intro hu12
    let I := bareRow G u
    obtain ⟨hMark, hRaw⟩ := c.bare_twelve_caps hu hu12 (by omega)
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    have hPart := card_sdiff_add_card_inter I H
    have hSize : I.card = 12 := (bare_row_card u).trans hu12
    have hCount := c.highCount
    have hCap := c.raw_deficit_bound (I := I) (s := 12) (by
      intro v hv
      have hvH := (mem_inter.mp hv).2
      have hGrade := (bare_degree_le_independence_number G v).trans hAlpha
      by_cases hv13 : bareDegree G v = 13
      · have := c.grade_thirteen_spokes_le_five hvH hv13
        omega
      · omega)
    change 84 + spokes G H u + spokeDeficit G H I ≤ 60 + 2 * H.card + (I ∩ H).card at hMark
    change 94 ≤ ∑ v ∈ I, bareDegree G v at hRaw
    change (I ∩ H).card + spokes G H u = _ at hCut
    omega
  omega

open Classical in
theorem Context.grade_twelve_spokes_le_six (c : Context G H) (hAlpha : G.indepNum ≤ 13)
    {u : Fin 67} (hu : u ∈ H) (hu12 : bareDegree G u = 12) : spokes G H u ≤ 6 := by
  by_contra! hu7
  have huCap := c.spokesCap u hu
  have hc7 : spokes G H u = 7 := by
    by_contra! hNe
    have := c.eight_spoke_grade_le_eleven hAlpha hu (by omega)
    omega
  let I := bareRow G u
  obtain ⟨hMark, hRaw⟩ := c.bare_twelve_caps hu hu12 hu7
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  have hPart := card_sdiff_add_card_inter I H
  have hSize : I.card = 12 := (bare_row_card u).trans hu12
  have hCount := c.highCount
  have hCap := c.raw_deficit_bound (I := I) (s := 11) (by
    intro v hv
    have hvH := (mem_inter.mp hv).2
    have hGrade := (bare_degree_le_independence_number G v).trans hAlpha
    have hSpoke := c.spokesCap v hvH
    by_cases hv13 : bareDegree G v = 13
    · have := c.grade_thirteen_spokes_le_five hvH hv13
      omega
    · by_cases hv8 : spokes G H v = 8
      · have := c.eight_spoke_grade_le_eleven hAlpha hvH hv8
        omega
      · omega)
  change 84 + spokes G H u + spokeDeficit G H I ≤ 60 + 2 * H.card + (I ∩ H).card at hMark
  change 94 ≤ ∑ v ∈ I, bareDegree G v at hRaw
  change (I ∩ H).card + spokes G H u = _ at hCut
  omega

open Classical in
theorem Context.eight_spoke_grade_le_ten (c : Context G H) (hAlpha : G.indepNum ≤ 13)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) : bareDegree G u ≤ 10 := by
  have hCap := c.eight_spoke_grade_le_eleven hAlpha hu hu8
  by_contra! hLarge
  have hu11 : bareDegree G u = 11 := by omega
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB11 : B.card = 11 := (bare_row_card u).trans hu11
  have hWidth : (B ∩ H).card = 3 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = _ at hCut
    omega
  have hNo : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hFloor : 74 ≤ effective G B :=
      effective_floor_at_local_eleven c.fourFree c.no14 hB hLocal hB11
    have hRaw := (c.bare_chain_budgets hu hB (.refl B) (by omega)).2
    have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := B) (r := 13)
      (fun v _ => (bare_degree_le_independence_number G v).trans hAlpha)
    have hPart := card_sdiff_add_card_inter B H
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hB hNo
  have hJ12 : J.card = 12 := hStep.size.trans (by omega)
  have hJChain : EnlargementChain B J 1 := .step hStep.size hStep.lost (.refl J)
  have hJWidth := enlargement_chain_high_count (H := H) hJChain
  have hCount := c.highCount
  have hLocal : OrdinaryLocal G J := by
    by_contra hNonlocal
    obtain ⟨K, hK, hKStep⟩ := exists_ordinary_enlargement_step hJ hNonlocal
    have hK13 : K.card = 13 := hKStep.size.trans (by omega)
    have hKChain : EnlargementChain B K 2 :=
      .step hStep.size hStep.lost (.step hKStep.size hKStep.lost (.refl K))
    have hKWidth := enlargement_chain_high_count (H := H) hKChain
    have hKFloor : 95 ≤ effective G K := effective_floor_at_independent_thirteen c.no14 hK hK13
    have hMark := (c.bare_chain_budgets hu hK hKChain (by omega)).1
    omega
  have hFloor : 84 ≤ effective G J :=
    effective_floor_at_local_twelve c.fourFree c.no14 hJ hLocal hJ12
  obtain ⟨hMark, hRaw⟩ := c.bare_chain_budgets hu hJ hJChain (by omega)
  have hD : spokeDeficit G H J ≤ 2 := by omega
  have hEach (v : Fin 67) (hv : v ∈ J ∩ H) :
      2 * bareDegree G v ≤ 22 + (8 - spokes G H v) := by
    have hvH := (mem_inter.mp hv).2
    have hGrade := (bare_degree_le_independence_number G v).trans hAlpha
    have hOne := single_le_sum (s := J ∩ H) (f := fun v => 8 - spokes G H v)
      (fun _ _ => Nat.zero_le _) hv
    change _ ≤ spokeDeficit G H J at hOne
    by_cases hv13 : bareDegree G v = 13
    · have := c.grade_thirteen_spokes_le_five hvH hv13
      omega
    · by_cases hv12 : bareDegree G v = 12
      · have := c.grade_twelve_spokes_le_six hAlpha hvH hv12
        omega
      · omega
  have hSum := sum_le_sum hEach
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at hSum
  change _ ≤ (J ∩ H).card * 22 + spokeDeficit G H J at hSum
  have hSplit := c.raw_partition_bound J
  have hPart := card_sdiff_add_card_inter J H
  omega

open Classical in
theorem Context.grade_add_spokes_le_eighteen (c : Context G H) (hAlpha : G.indepNum ≤ 13)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u + spokes G H u ≤ 18 := by
  have hGrade := (bare_degree_le_independence_number G u).trans hAlpha
  have hSpoke := c.spokesCap u hu
  by_cases hu13 : bareDegree G u = 13
  · have := c.grade_thirteen_spokes_le_five hu hu13
    omega
  · by_cases hu12 : bareDegree G u = 12
    · have := c.grade_twelve_spokes_le_six hAlpha hu hu12
      omega
    · by_cases hu8 : spokes G H u = 8
      · have := c.eight_spoke_grade_le_ten hAlpha hu hu8
        omega
      · omega

open Classical in
theorem Context.thirteen_high_width_and_eight_spokes (c : Context G H) (hAlpha : G.indepNum ≤ 13)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    6 ≤ (I ∩ H).card ∧ 30 ≤ 2 * H.card + ((I ∩ H).filter (fun v => spokes G H v = 8)).card := by
  have hFloor : 95 ≤ effective G I := effective_floor_at_independent_thirteen c.no14 hI hI13
  have hMark := c.unmarked_budget hI
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCap := c.raw_deficit_bound (I := I) (s := 10) (by
    intro v hv
    have := c.grade_add_spokes_le_eighteen hAlpha (mem_inter.mp hv).2
    omega)
  have hPart := card_sdiff_add_card_inter I H
  have hCount := c.highCount
  let P := (I ∩ H).filter fun v => spokes G H v = 8
  let Q := (I ∩ H).filter fun v => spokes G H v ≠ 8
  have hPQ : P.card + Q.card = (I ∩ H).card := card_filter_add_card_filter_not _
  have hQSub : Q ⊆ I ∩ H := filter_subset _ _
  have hQEach (v : Fin 67) (hv : v ∈ Q) : 1 ≤ 8 - spokes G H v := by
    have hNe := (mem_filter.mp hv).2
    have hC := c.spokesCap v (mem_inter.mp (hQSub hv)).2
    omega
  have hQCount := sum_le_sum hQEach
  simp only [sum_const, smul_eq_mul, mul_one] at hQCount
  have hDef := sum_le_sum_of_subset_of_nonneg hQSub
    (f := fun v => 8 - spokes G H v) (fun _ _ _ => Nat.zero_le _)
  change _ ≤ spokeDeficit G H I at hDef
  change 6 ≤ (I ∩ H).card ∧ 30 ≤ 2 * H.card + P.card
  exact ⟨by omega, by omega⟩

open Classical in
/-- The graph-level initial envelope, conditional on the predecessor bound of eight low spokes. -/
theorem upper_grade_envelope (hFourFree : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hHigh : H.card ≤ 14) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum ≤ 13) :
    (∀ v ∈ H, bareDegree G v = 13 → spokes G H v ≤ 5) ∧
    G.IsIndepSet (H.filter fun v => bareDegree G v = 13 : Finset (Fin 67)) ∧
    (∀ v ∈ H, bareDegree G v = 12 → spokes G H v ≤ 6) ∧
    (∀ v ∈ H, spokes G H v = 8 → bareDegree G v ≤ 10) ∧
    (∀ v ∈ H, bareDegree G v + spokes G H v ≤ 18) := by
  let c : Context G H := ⟨hFourFree, hNo14, hHigh, hLow, hSpokes⟩
  exact ⟨fun _ hv => c.grade_thirteen_spokes_le_five hv, c.grade_thirteen_highs_independent,
    fun _ hv => c.grade_twelve_spokes_le_six hAlpha hv,
    fun _ hv => c.eight_spoke_grade_le_ten hAlpha hv, fun _ hv => c.grade_add_spokes_le_eighteen hAlpha hv⟩

open Classical in
theorem thirteen_high_width_and_eight_spokes (hFourFree : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hHigh : H.card ≤ 14)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hAlpha : G.indepNum = 13) {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    6 ≤ (I ∩ H).card ∧
      2 ≤ ((I ∩ H).filter (fun v => spokes G H v = 8)).card ∧
      (H.card ≤ 13 → 4 ≤ ((I ∩ H).filter (fun v => spokes G H v = 8)).card) := by
  let c : Context G H := ⟨hFourFree, hNo14, hHigh, hLow, hSpokes⟩
  obtain ⟨hWidth, hCount⟩ := c.thirteen_high_width_and_eight_spokes hAlpha.le hI hI13
  exact ⟨hWidth, by omega, fun hSmall => by omega⟩

#print axioms upper_grade_envelope
#print axioms thirteen_high_width_and_eight_spokes

end Erdos151.Order67.ManyHigh
