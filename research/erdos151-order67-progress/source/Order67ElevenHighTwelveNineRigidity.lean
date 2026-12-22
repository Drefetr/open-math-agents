import Order67ElevenHighThirteenInitial

/-! Nine-spoke rigidity for eleven highs at independence twelve. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- With at most nine low spokes, a nine-spoke high has bare grade at most ten. -/
theorem Context.twelve_nine_spokes_grade_le_ten_of_bound (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    {u : Fin 67} (hu : u ∈ H) (hNine : spokes G H u = 9) :
    bareDegree G u ≤ 10 := by
  by_contra! hLarge
  have hUpper := (bare_degree_le_independence_number G u).trans_eq hAlpha
  let B := univ.filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  have hB : B.card = bareDegree G u := rfl
  have hC : C.card = 9 := hNine
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hBH : (B ∩ H).card + 9 = bareDegree G u := by
    have hPart := card_sdiff_add_card_inter B H
    have hDiff : B \ H = C := by ext x; simp [B, C, lows]; tauto
    rw [hDiff, hC, hB] at hPart
    omega
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hMax := hI.card_le_indepNum
  have hm : m ≤ 1 := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hBudget := c.retained_subset_spoke_budget hu hCLow hCB hOld hI hChain
    (by omega) (s := 9) (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCases : I.card = 11 ∨ I.card = 12 := by omega
  rcases hCases with h11 | h12
  · simp [rankFloor, h11] at hFloor
    omega
  · simp [rankFloor, h12] at hFloor
    omega

open Classical in
/-- At c≤9, each selected high supplies at most one crossing plus three
per unit of its nine-spoke deficit. -/
theorem Context.twelve_nine_peer_demand_of_bound (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    {S U : Finset (Fin 67)} (hSH : S ⊆ H) (hUH : U ⊆ H) :
    2 * U.card ≤ S.card + 3 * (∑ v ∈ S, (9 - spokes G H v)) +
      ∑ v ∈ U, (2 - bareContacts G S v) := by
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareContacts G U x ≤ 1 + 3 * (9 - spokes G H x) := by
    have hxH := hSH hx
    have hc := hSpokes x hxH
    have hb := (bare_degree_le_independence_number G x).trans_eq hAlpha
    have hSplit : bareDegree G x = spokes G H x + bareContacts G H x := by
      simpa [bareDegree, bareContacts, spokes, lows] using
        (bareContacts_partition (I := univ) (H := H) (G := G) x).symm
    have hSub : bareContacts G U x ≤ bareContacts G H x :=
      card_le_card (filter_subset_filter _ hUH)
    by_cases hNine : spokes G H x = 9
    · have := c.twelve_nine_spokes_grade_le_ten_of_bound hAlpha hSpokes hxH hNine
      omega
    · omega
  have hCross := sum_le_sum (s := S) hEach
  rw [sum_bareContacts_comm, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hCross
  have hNeeded := sum_le_sum (s := U) (f := fun _ => 2)
    (g := fun v => bareContacts G S v + (2 - bareContacts G S v))
    (fun _ _ => by omega)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hNeeded
  omega


open Classical in
/-- A grade-ten nine-spoke high forces a second grade-ten nine-spoke high
with a bare neighbor below nine spokes. -/
theorem Context.twelve_nine_spokes_grade_ten_impossible_of_bound (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    {u y : Fin 67} (hu : u ∈ H) (hy : y ∈ H)
    (hNine : spokes G H u = 9) (hGrade : bareDegree G u = 10)
    (huy : Bare G u y) : False := by
  let B := univ.filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  have hB : B.card = 10 := hGrade
  have hC : C.card = 9 := hNine
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hBare (x : Fin 67) (hx : x ∈ B) : Bare G u x := (mem_filter.mp hx).2
  have hyB : y ∈ B := mem_filter.mpr ⟨mem_univ _, huy⟩
  have hBH : (B ∩ H).card = 1 := by
    have hSplit : bareDegree G u = spokes G H u + bareContacts G H u := by
      simpa [bareDegree, bareContacts, spokes, lows] using
        (bareContacts_partition (I := univ) (H := H) (G := G) u).symm
    have hEq : B ∩ H = H.filter (Bare G u) := by ext x; simp [B, and_comm]
    rw [hEq]
    change bareContacts G H u = 1
    omega
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBH] at hWidth
  have hUpper := hI.card_le_indepNum
  have hm : m ≤ 2 := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hCenter : u ∉ I ∧ C.card - m ≤ bareContacts G (I \ H) u := by
    have h := c.retained_subset_spoke_budget hu hCLow hCB hOld hI hChain
      (by omega) (s := 9) (fun v hv => hSpokes v (mem_inter.mp hv).2)
    have hRetain : C.card - m ≤ (C ∩ I).card := by
      have hSub : C \ I ⊆ B \ I := fun v hv =>
        mem_sdiff.mpr ⟨hCB (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩
      have hLoss := (card_le_card hSub).trans hBounds.2.1
      have hCut := card_sdiff_add_card_inter C I
      omega
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (C ∩ I).card by omega)
    have huI : u ∉ I := by
      intro huI
      have huw := hOld w (mem_inter.mp hw).1
      exact hI huI (mem_inter.mp hw).2 huw.1.ne huw.1
    have hSub : C ∩ I ⊆ (I \ H).filter (Bare G u) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).2,
        (mem_sdiff.mp (hCLow (mem_inter.mp hx).1)).2⟩, hOld x (mem_inter.mp hx).1⟩
    exact ⟨huI, hRetain.trans (card_le_card hSub)⟩
  obtain ⟨huI, hContact⟩ := hCenter
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  let S := I ∩ H
  let U := (H \ I).erase u
  change S.card + ((B ∩ H) \ I).card ≤ 1 + 2 * m at hWidth
  change (I \ H).card + S.card = I.card at hPart
  change (H \ I).card + S.card = 11 at hHigh
  have hUCard : U.card + 1 = (H \ I).card := by
    dsimp [U]
    rw [card_erase_of_mem huOut]
    have hPos : 0 < (H \ I).card := card_pos.mpr ⟨u, huOut⟩
    omega
  have hDef :
      (∑ x ∈ S, spokes G H x) + (∑ x ∈ S, (9 - spokes G H x)) = 9 * S.card := by
    rw [← sum_add_distrib]
    calc
      (∑ x ∈ S, (spokes G H x + (9 - spokes G H x))) = ∑ _x ∈ S, (9 : Nat) := by
        apply sum_congr rfl
        intro x hx
        have h := hSpokes x (mem_inter.mp hx).2
        omega
      _ = 9 * S.card := by simp [Nat.mul_comm]
  have hFull := c.marked_spoke_budget hI huOut
  change effective G I + bareContacts G (I \ H) u +
      (∑ x ∈ U, (2 - bareContacts G S x)) ≤
      5 * (I \ H).card + (∑ x ∈ S, spokes G H x) + 2 * (H \ I).card at hFull
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hRawCap := c.raw_rank_cap (I := I)
  rw [hAlpha] at hRawCap
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hSize : I.card = 10 + m := by omega
  rw [hSize] at hFloor
  have hDemand := c.twelve_nine_peer_demand_of_bound hAlpha hSpokes (S := S) (U := U)
    inter_subset_right ((erase_subset _ _).trans sdiff_subset)
  have hRawTight := c.retained_raw_budget hBare hI hChain (by omega) (s := 12)
    (fun v _ => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hCases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hCases with rfl | rfl | rfl <;> simp [rankFloor] at hFloor <;> omega


open Classical in
/-- At ordinary independence twelve, a nine-spoke high has bare grade nine. -/
theorem Context.twelve_nine_spokes_grade_of_bound (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    {u : Fin 67} (hu : u ∈ H) (hNine : spokes G H u = 9) :
    bareDegree G u = 9 := by
  have hSplit : bareDegree G u = spokes G H u + bareContacts G H u := by
    simpa [bareDegree, bareContacts, spokes, lows] using
      (bareContacts_partition (I := univ) (H := H) (G := G) u).symm
  have hCap := c.twelve_nine_spokes_grade_le_ten_of_bound hAlpha hSpokes hu hNine
  by_contra hNot
  have hu10 : bareDegree G u = 10 := by omega
  have hPos : 0 < bareContacts G H u := by omega
  obtain ⟨y, hy⟩ := card_pos.mp hPos
  obtain ⟨hyH, huy⟩ := mem_filter.mp hy
  exact c.twelve_nine_spokes_grade_ten_impossible_of_bound hAlpha hSpokes hu hyH hNine hu10 huy

end
end Erdos151.Order67.ElevenHighThirteen

#print axioms Erdos151.Order67.ElevenHighThirteen.Context.twelve_nine_peer_demand_of_bound
#print axioms Erdos151.Order67.ElevenHighThirteen.Context.twelve_nine_spokes_grade_of_bound
