import Order67ElevenHighTwelveSmallEightComplete

/-! Grade bounds in the presence of isolated eight-spoke highs at independence eleven. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem bare_grade_eight_of_isolated_eight
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) :
    bareDegree G u = 8 := by
  have hEmpty : H.filter (Bare G u) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun v hv =>
      hIsolated u hu hu8 v (mem_filter.mp hv).1 (mem_filter.mp hv).2
  have hZero : bareContacts G H u = 0 := by simp [bareContacts, hEmpty]
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  omega

open Classical in
private theorem bare_neighbor_not_eight_spoke
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    {u v : Fin 67} (hu : u ∈ H) (huv : Bare G u v) :
    v ∉ H.filter (fun w => spokes G H w = 8) := by
  intro hv
  obtain ⟨hvH, hv8⟩ := mem_filter.mp hv
  have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hzv, hzu⟩ => huv.2 ⟨z, hzu, hzv⟩⟩
  exact hIsolated v hvH hv8 u hu hvu

open Classical in
/-- A local terminal of a bare-neighborhood enlargement retains the usual
width and contact bounds, and every selected eight-spoke high is new. -/
private theorem eleven_isolated_bare_terminal (hAlpha : G.indepNum = 11)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    {u : Fin 67} (hu : u ∈ H) (hGrade : 9 ≤ bareDegree G u) :
    let A := H.filter fun v => spokes G H v = 8
    ∃ (I : Finset (Fin 67)) (m : Nat), G.IsIndepSet I ∧ OrdinaryLocal G I ∧
      u ∈ H \ I ∧ I.card = bareDegree G u + m ∧
      (I ∩ H).card + spokes G H u ≤ bareDegree G u + 2 * m ∧
      (I ∩ A).card ≤ 2 * m ∧
      spokes G H u - m ≤ bareContacts G (I \ H) u ∧
      bareDegree G u - m ≤ bareContacts G I u := by
  let A := H.filter fun v => spokes G H v = 8
  let B := univ.filter (Bare G u)
  have hB : B.card = bareDegree G u := rfl
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hUpper := hI.card_le_indepNum
  have hSmall : m < bareDegree G u := by omega
  obtain ⟨huI, hKeep⟩ := bare_chain_retained_spoke_count (H := H) hI hChain hSmall
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  obtain ⟨_, hAll⟩ := retained_center_contact hOld hI hChain (by omega)
  have hBH : (B ∩ H).card = bareContacts G H u := by
    have hEq : B ∩ H = H.filter (Bare G u) := by ext v; simp [B, and_comm]
    exact congrArg card hEq
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBH] at hWidth
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hNew : I ∩ A ⊆ I \ B := by
    intro v hv
    exact mem_sdiff.mpr ⟨(mem_inter.mp hv).1, fun hvB =>
      bare_neighbor_not_eight_spoke hIsolated hu (hOld v hvB) (mem_inter.mp hv).2⟩
  exact ⟨I, m, hI, hLocal, mem_sdiff.mpr ⟨hu, huI⟩, by omega, by omega,
    (card_le_card hNew).trans hBounds.2.2, hKeep, by omega⟩

open Classical in
theorem Context.eleven_bare_grade_le_ten_after_isolation
    (c : Context G H) (hAlpha : G.indepNum = 11)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    (hAtLeastOne : 1 ≤ (H.filter fun v => spokes G H v = 8).card)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≤ 10 := by
  by_contra! hLarge
  have hTop := bare_degree_le_independence_number G u
  have hGrade : bareDegree G u = 11 := by omega
  have huNot : spokes G H u ≠ 8 := by
    intro hu8
    have := bare_grade_eight_of_isolated_eight hIsolated hu hu8
    omega
  let A := H.filter fun v => spokes G H v = 8
  have hSupport : H.filter (Bare G u) ⊆ (H \ A).erase u := by
    intro v hv
    obtain ⟨hvH, huv⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨huv.1.ne.symm,
      mem_sdiff.mpr ⟨hvH, bare_neighbor_not_eight_spoke hIsolated hu huv⟩⟩
  have huRest : u ∈ H \ A := mem_sdiff.mpr ⟨hu, fun h => huNot (mem_filter.mp h).2⟩
  have hAsub : A ⊆ H := filter_subset _ _
  have hHighCap := card_le_card hSupport
  rw [card_erase_of_mem huRest, card_sdiff_of_subset hAsub, c.eleven] at hHighCap
  change bareContacts G H u ≤ 11 - A.card - 1 at hHighCap
  have hRestPos := card_pos.mpr ⟨u, huRest⟩
  rw [card_sdiff_of_subset hAsub, c.eleven] at hRestPos
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  obtain ⟨I, m, hI, hLocal, huI, hSize, _, hFresh, hQ, _⟩ :=
    eleven_isolated_bare_terminal hAlpha hIsolated hu (by omega)
  have hMax := hI.card_le_indepNum
  have hI11 : I.card = 11 := by omega
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  simp [rankFloor, hI11] at hFloor
  have hMark := c.non_eight_spoke_isolated_linear_cap hSpokes hIsolated hI huI huNot
  change effective G I + bareContacts G (I \ H) u + 2 * A.card ≤
    5 * I.card + 22 + 3 * (I ∩ A).card at hMark
  change (I ∩ A).card ≤ 2 * m at hFresh
  change 1 ≤ A.card at hAtLeastOne
  omega

open Classical in
private theorem Context.isolated_eight_raw_budget (c : Context G H)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hu : u ∈ H \ I) :
    let A := H.filter fun v => spokes G H v = 8
    effective G I + (bareContacts G I u - 2) + 2 * (I ∩ A).card ≤
      5 * I.card + 5 * (I ∩ H).card := by
  let A := H.filter fun v => spokes G H v = 8
  let S := I ∩ H
  have hK : S.filter (fun v => spokes G H v = 8) = I ∩ A := by
    ext v
    simp [S, A, and_assoc]
  have hEach (v : Fin 67) (hv : v ∈ S) :
      bareDegree G v + (if spokes G H v = 8 then 2 else 0) ≤ 10 := by
    have hvH := (mem_inter.mp hv).2
    by_cases hv8 : spokes G H v = 8
    · simp [hv8, bare_grade_eight_of_isolated_eight hIsolated hvH hv8]
    · simpa [hv8] using hGrade v hvH
  have hRawHigh : (∑ v ∈ S, bareDegree G v) + 2 * (I ∩ A).card ≤ 10 * S.card := by
    have h := sum_le_sum (s := S) hEach
    rw [sum_add_distrib, ← sum_filter, hK] at h
    simpa [Nat.mul_comm] using h
  have hRawSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [show I \ S = I \ H from sdiff_inter_self_left I H] at hRawSplit
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hExtra := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hu).2⟩)
  have hLow := c.low_raw_cap (J := I \ H)
    (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
  have hLowPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  change effective G I + (bareContacts G I u - 2) + 2 * (I ∩ A).card ≤
    5 * I.card + 5 * S.card
  omega

open Classical in
private theorem Context.eleven_isolated_ten_seven_impossible
    (c : Context G H) (hAlpha : G.indepNum = 11)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    {u : Fin 67} (hu : u ∈ H) (hu10 : bareDegree G u = 10) (hu7 : spokes G H u = 7) :
    False := by
  let A := H.filter fun v => spokes G H v = 8
  obtain ⟨I, m, hI, hLocal, huI, hSize, hWidth, hFresh, hQ, hP⟩ :=
    eleven_isolated_bare_terminal hAlpha hIsolated hu (by omega)
  have hMax := hI.card_le_indepNum
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hMark := c.non_eight_spoke_isolated_linear_cap hSpokes hIsolated hI huI (by omega)
  have hRaw := c.isolated_eight_raw_budget hIsolated hGrade hI huI
  change effective G I + bareContacts G (I \ H) u + 2 * A.card ≤
    5 * I.card + 22 + 3 * (I ∩ A).card at hMark
  change effective G I + (bareContacts G I u - 2) + 2 * (I ∩ A).card ≤
    5 * I.card + 5 * (I ∩ H).card at hRaw
  change (I ∩ A).card ≤ 2 * m at hFresh
  have hK : (I ∩ A).card ≤ A.card := card_le_card inter_subset_right
  have hCases : I.card = 10 ∨ I.card = 11 := by omega
  rcases hCases with h | h <;> simp [rankFloor, h] at hFloor <;> omega

open Classical in
private theorem Context.eleven_isolated_remaining_pairs_impossible
    (c : Context G H) (hAlpha : G.indepNum = 11)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 16)
    (hAtLeastOne : 1 ≤ (H.filter fun v => spokes G H v = 8).card)
    {u : Fin 67} (hu : u ∈ H)
    (hPair : (bareDegree G u = 10 ∧ spokes G H u = 6) ∨
      (bareDegree G u = 9 ∧ spokes G H u = 7)) : False := by
  let A := H.filter fun v => spokes G H v = 8
  have hLower : 9 ≤ bareDegree G u := by rcases hPair with h | h <;> omega
  have huNot : spokes G H u ≠ 8 := by rcases hPair with h | h <;> omega
  obtain ⟨I, m, hI, hLocal, huI, hSize, hWidth, _, hQ, hP⟩ :=
    eleven_isolated_bare_terminal hAlpha hIsolated hu hLower
  have hMax := hI.card_le_indepNum
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hComb := c.non_eight_spoke_isolated_raw_marked_cap hIsolated hSum hI huI huNot
  have hRaw := c.isolated_eight_raw_budget hIsolated hGrade hI huI
  change 2 * effective G I + bareContacts G (I \ H) u + (bareContacts G I u - 2) +
    2 * (A.card - (I ∩ A).card) ≤ 10 * I.card + 22 + 4 * (I ∩ H).card at hComb
  change effective G I + (bareContacts G I u - 2) + 2 * (I ∩ A).card ≤
    5 * I.card + 5 * (I ∩ H).card at hRaw
  change 1 ≤ A.card at hAtLeastOne
  have hCases : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 := by omega
  rcases hCases with h | h | h <;> simp [rankFloor, h] at hFloor <;>
    rcases hPair with ⟨hb, hc⟩ | ⟨hb, hc⟩ <;> omega

open Classical in
theorem Context.eleven_non_eight_grade_sum_le_fifteen
    (c : Context G H) (hAlpha : G.indepNum = 11)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    (hAtLeastOne : 1 ≤ (H.filter fun v => spokes G H v = 8).card)
    {u : Fin 67} (hu : u ∈ H) (huNot : spokes G H u ≠ 8) :
    bareDegree G u + spokes G H u ≤ 15 := by
  have hGrade (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 10 :=
    c.eleven_bare_grade_le_ten_after_isolation hAlpha hSpokes hIsolated hAtLeastOne hv
  have hSum (v : Fin 67) (hv : v ∈ H) : bareDegree G v + spokes G H v ≤ 16 := by
    have hB := hGrade v hv
    have hC := hSpokes v hv
    by_cases hv8 : spokes G H v = 8
    · have := bare_grade_eight_of_isolated_eight hIsolated hv hv8
      omega
    by_contra! hLarge
    exact c.eleven_isolated_ten_seven_impossible hAlpha hSpokes hIsolated hGrade hv
      (by omega) (by omega)
  by_contra! hLarge
  have hB := hGrade u hu
  have hC := hSpokes u hu
  have hTotal := hSum u hu
  have hPair : (bareDegree G u = 10 ∧ spokes G H u = 6) ∨
      (bareDegree G u = 9 ∧ spokes G H u = 7) := by omega
  exact c.eleven_isolated_remaining_pairs_impossible hAlpha hIsolated hGrade hSum
    hAtLeastOne hu hPair

#print axioms bare_grade_eight_of_isolated_eight
#print axioms Context.eleven_bare_grade_le_ten_after_isolation
#print axioms Context.eleven_non_eight_grade_sum_le_fifteen

end Erdos151.Order67.ElevenHighThirteen
