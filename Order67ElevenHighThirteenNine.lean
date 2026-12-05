import Order67ElevenHighThirteenInitial

/-! Ten- and nine-spoke rigidity for eleven highs at independence thirteen. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.thirteen_spokes_ten (c : Context G H) (hAlpha : G.indepNum = 13) :
    ∀ v ∈ H, spokes G H v ≤ 10 := by
  intro v hv
  have h := c.spokes_three_below hAlpha rfl hv
  omega

open Classical in
/-- A grade-thirteen high has at most six low spokes. -/
theorem Context.thirteen_grade_thirteen_spokes_le_six (c : Context G H)
    (hAlpha : G.indepNum = 13) {u : Fin 67} (hu : u ∈ H)
    (hGrade : bareDegree G u = 13) : spokes G H u ≤ 6 := by
  by_contra! hLarge
  have hSpokes := c.thirteen_spokes_ten hAlpha
  let B := univ.filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  have hB : B.card = 13 := hGrade
  have hC : C.card = spokes G H u := rfl
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hWidth : (B ∩ H).card ≤ 10 := by
    have hSub : B ∩ H ⊆ H.erase u := by
      intro x hx
      exact mem_erase.mpr ⟨fun h => huB (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
    have h := card_le_card hSub
    simpa [hu, c.eleven] using h
  have hSelected (v : Fin 67) (hv : v ∈ B ∩ H) : spokes G H v ≤ 9 := by
    have hvH := (mem_inter.mp hv).2
    have hCap := hSpokes v hvH
    by_contra! h
    have hTen : spokes G H v = 10 := by omega
    have huv := (mem_filter.mp (mem_inter.mp hv).1).2
    have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hzv, hzu⟩ => huv.2 ⟨z, hzu, hzv⟩⟩
    exact c.thirteen_ten_spokes_no_high hAlpha hSpokes hvH hu hTen hvu
  have hBudget := c.retained_subset_spoke_budget hu hCLow hCB hOld hInd
    (EnlargementChain.refl B) (m := 0) (s := 9) (by omega) hSelected
  have hPart := card_sdiff_add_card_inter B H
  have hDiff : B \ H = C := by
    ext x
    simp [B, C, lows]
    tauto
  rw [hDiff, hB] at hPart
  have hHigh := c.high_partition B
  have hFloor := effective_floor_at_independent_thirteen c.no14 hInd hB
  change 95 ≤ effective G B at hFloor
  rw [hDiff] at hBudget
  omega

open Classical in
/-- A nine-spoke high has bare grade at most eleven while c≤10. -/
theorem Context.thirteen_nine_spokes_grade_le_eleven (c : Context G H)
    (hAlpha : G.indepNum = 13) {u : Fin 67} (hu : u ∈ H)
    (hNine : spokes G H u = 9) : bareDegree G u ≤ 11 := by
  have hSpokes := c.thirteen_spokes_ten hAlpha
  by_contra! hLarge
  have hGrade : bareDegree G u = 12 := by
    have hUpper := bare_degree_le_independence_number G u
    by_cases h13 : bareDegree G u = 13
    · have := c.thirteen_grade_thirteen_spokes_le_six hAlpha hu h13
      omega
    · omega
  let B := univ.filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  have hB : B.card = 12 := hGrade
  have hC : C.card = 9 := hNine
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hBH : (B ∩ H).card = 3 := by
    have hSplit : bareDegree G u = spokes G H u + bareContacts G H u := by
      simpa [bareDegree, bareContacts, spokes, lows] using
        (bareContacts_partition (I := univ) (H := H) (G := G) u).symm
    have hEq : B ∩ H = H.filter (Bare G u) := by ext x; simp [B, and_comm]
    rw [hEq]
    change bareContacts G H u = 3
    omega
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBH] at hWidth
  have hUpper := hI.card_le_indepNum
  have hm : m ≤ 1 := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hBudget := c.retained_subset_spoke_budget hu hCLow hCB hOld hI hChain
    (by omega) (s := 10) (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hSize : I.card = 12 + m := by omega
  rw [hSize] at hFloor
  have hCases : m = 0 ∨ m = 1 := by omega
  rcases hCases with rfl | rfl
  · have hSelected (v : Fin 67) (hv : v ∈ I ∩ H) : spokes G H v ≤ 9 := by
      have hKeep : B = I := by
        have := enlargement_chain_bounds hChain
        have hLoss : B \ I = ∅ := card_eq_zero.mp (by omega)
        have hSub := sdiff_eq_empty_iff_subset.mp hLoss
        exact eq_of_subset_of_card_le hSub (by omega)
      have hvB : v ∈ B := hKeep ▸ (mem_inter.mp hv).1
      have huv := (mem_filter.mp hvB).2
      have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hzv, hzu⟩ => huv.2 ⟨z, hzu, hzv⟩⟩
      have hvH := (mem_inter.mp hv).2
      have h := hSpokes v hvH
      by_contra! hLarge
      have hTen : spokes G H v = 10 := by omega
      exact c.thirteen_ten_spokes_no_high hAlpha hSpokes hvH hu hTen hvu
    have hTight := c.retained_subset_spoke_budget hu hCLow hCB hOld hI hChain
      (by omega) (s := 9) hSelected
    simp [rankFloor] at hFloor
    omega
  · simp [rankFloor] at hFloor
    omega

open Classical in
theorem Context.thirteen_high_degree_bound (c : Context G H)
    (hAlpha : G.indepNum = 13) {v : Fin 67} (hv : v ∈ H) :
    bareContacts G H v ≤ 2 * (10 - spokes G H v) := by
  have hSpokes := c.thirteen_spokes_ten hAlpha v hv
  have hGrade := (bare_degree_le_independence_number G v).trans_eq hAlpha
  have hSplit : bareDegree G v = spokes G H v + bareContacts G H v := by
    simpa [bareDegree, bareContacts, spokes, lows] using
      (bareContacts_partition (I := univ) (H := H) (G := G) v).symm
  by_cases hTen : spokes G H v = 10
  · have := c.thirteen_ten_spokes_grade hAlpha (c.thirteen_spokes_ten hAlpha) hv hTen
    omega
  · by_cases hNine : spokes G H v = 9
    · have := c.thirteen_nine_spokes_grade_le_eleven hAlpha hv hNine
      omega
    · by_cases h13 : bareDegree G v = 13
      · have := c.thirteen_grade_thirteen_spokes_le_six hAlpha hv h13
        omega
      · omega

open Classical in
theorem Context.thirteen_grade_three_spokes_bound (c : Context G H)
    (hAlpha : G.indepNum = 13) {v : Fin 67} (hv : v ∈ H) :
    bareDegree G v + 3 * spokes G H v ≤ 40 := by
  have hSpokes := c.thirteen_spokes_ten hAlpha v hv
  have hGrade := (bare_degree_le_independence_number G v).trans_eq hAlpha
  by_cases hTen : spokes G H v = 10
  · have := c.thirteen_ten_spokes_grade hAlpha (c.thirteen_spokes_ten hAlpha) hv hTen
    omega
  · omega

open Classical in
/-- Selected high-degree supply is bounded by twice the ten-spoke deficit. -/
theorem Context.thirteen_ten_peer_demand (c : Context G H)
    (hAlpha : G.indepNum = 13) {S U : Finset (Fin 67)} (hSH : S ⊆ H) (hUH : U ⊆ H) :
    2 * U.card ≤ 2 * (∑ v ∈ S, (10 - spokes G H v)) +
      ∑ v ∈ U, (2 - bareContacts G S v) := by
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareContacts G U x ≤ 2 * (10 - spokes G H x) := by
    have hSub : bareContacts G U x ≤ bareContacts G H x :=
      card_le_card (filter_subset_filter _ hUH)
    have h := c.thirteen_high_degree_bound hAlpha (hSH hx)
    omega
  have hCross := sum_le_sum (s := S) hEach
  rw [sum_bareContacts_comm, ← mul_sum] at hCross
  have hNeeded := sum_le_sum (s := U) (f := fun _ => 2)
    (g := fun v => bareContacts G S v + (2 - bareContacts G S v))
    (fun _ _ => by omega)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hNeeded
  omega


open Classical in
/-- A terminal obtained from ten bare lows fails at ranks eleven to thirteen. -/
theorem Context.thirteen_low_ten_nonlocal (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 10)
    {C I : Finset (Fin 67)} {u : Fin 67} {m : Nat}
    (hu : u ∈ H) (hC : C.card = 10) (hCLow : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (hI : G.IsIndepSet I)
    (hChain : EnlargementChain C I m) (hm : 1 ≤ m ∧ m ≤ 3) :
    ¬ OrdinaryLocal G I := by
  intro hLocal
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := low_chain_high_bound hCLow hChain
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hRaw := c.retained_raw_budget hOld hI hChain (by omega)
    (s := 13) (fun v hv => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hMarked := c.retained_spoke_budget hu hCLow hOld hI hChain (by omega)
    (s := 10) (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hSize : I.card = 10 + m := by omega
  rw [hSize] at hFloor
  have hRetain : 10 - m ≤ (C ∩ I).card := by
    have h := card_sdiff_add_card_inter C I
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
  have hContact : 10 - m ≤ bareContacts G (I \ H) u :=
    hRetain.trans (card_le_card hSub)
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  let S := I ∩ H
  let U := (H \ I).erase u
  change S.card ≤ 2 * m at hWidth
  change (I \ H).card + S.card = I.card at hPart
  change (H \ I).card + S.card = 11 at hHigh
  have hUCard : U.card + 1 = (H \ I).card := by
    dsimp [U]
    rw [card_erase_of_mem huOut]
    have hPos : 0 < (H \ I).card := card_pos.mpr ⟨u, huOut⟩
    omega
  have hDef :
      (∑ v ∈ S, spokes G H v) + (∑ v ∈ S, (10 - spokes G H v)) = 10 * S.card := by
    rw [← sum_add_distrib]
    calc
      (∑ v ∈ S, (spokes G H v + (10 - spokes G H v))) = ∑ _v ∈ S, (10 : Nat) := by
        apply sum_congr rfl
        intro v hv
        have h := hSpokes v (mem_inter.mp hv).2
        omega
      _ = 10 * S.card := by simp [Nat.mul_comm]
  have hFull := c.marked_spoke_budget hI huOut
  change effective G I + bareContacts G (I \ H) u +
      (∑ v ∈ U, (2 - bareContacts G S v)) ≤
      5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hFull
  have hSpokeCap : (∑ v ∈ S, spokes G H v) ≤ 10 * S.card := by omega
  have hDemand := c.thirteen_ten_peer_demand hAlpha (S := S) (U := U)
    inter_subset_right ((erase_subset _ _).trans sdiff_subset)
  have hCases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hCases with rfl | rfl | rfl
  · simp [rankFloor] at hFloor
    omega
  · simp [rankFloor] at hFloor
    have hGradeSum := sum_le_sum (s := S)
      (fun v hv => c.thirteen_grade_three_spokes_bound hAlpha (mem_inter.mp hv).2)
    rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hGradeSum
    have hLowSum : (∑ v ∈ I \ H, bareDegree G v) ≤ 5 * (I \ H).card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := I \ H)
        (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
    have hDiff : I \ (I ∩ H) = I \ H := by ext v; simp
    have hSplit := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
    rw [hDiff] at hSplit
    have hRawEq := bareDegree_sum_eq_effective_add_excess hI
    change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRawEq
    obtain ⟨_, hCenter⟩ := retained_center_contact hOld hI hChain (by omega)
    have hExcess := single_le_sum (f := fun z => bareContacts G I z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    change (∑ v ∈ S, bareDegree G v) + 3 * (∑ v ∈ S, spokes G H v) ≤ S.card * 40 at hGradeSum
    omega
  · simp [rankFloor] at hFloor
    omega



open Classical in
/-- Every high has at most nine bare low neighbors. -/
theorem Context.thirteen_spokes_nine (c : Context G H) (hAlpha : G.indepNum = 13) :
    ∀ v ∈ H, spokes G H v ≤ 9 := by
  have hSpokes (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 10 := by
    have h := c.spokes_three_below hAlpha rfl hv
    omega
  intro u hu
  by_contra! hLarge
  let C := (lows H).filter (Bare G u)
  have hC : C.card = 10 := by change spokes G H u = 10; have h := hSpokes u hu; omega
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hInd : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hNot : ¬ OrdinaryLocal G C := by
    intro hLocal
    have hRaw := bareDegree_sum_eq_effective_add_excess hInd
    have hCap := c.low_raw_cap hCLow
    have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hInd hLocal hC
    omega
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hUpper := hI.card_le_indepNum
  have hm : 1 ≤ m ∧ m ≤ 3 := by
    constructor
    · by_contra! h
      have hm0 : m = 0 := by omega
      subst m
      cases hChain
      exact hNot hLocal
    · omega
  exact c.thirteen_low_ten_nonlocal hAlpha hSpokes hu hC hCLow hOld hI hChain hm hLocal



open Classical in
/-- An eight-spoke high cannot have bare degree eleven at independence thirteen. -/
theorem Context.thirteen_nine_spokes_grade_eleven_impossible (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 13)
    {u : Fin 67} (hu : u ∈ H) (hNine : spokes G H u = 9)
    (hU : bareDegree G u = 11) : False := by
  let B := univ.filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  have hB : B.card = 11 := hU
  have hC : C.card = 9 := hNine
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have hBH : (B ∩ H).card = 2 := by
    have hSplit : bareDegree G u = spokes G H u + bareContacts G H u := by
      simpa [bareDegree, bareContacts, spokes, lows] using
        (bareContacts_partition (I := univ) (H := H) (G := G) u).symm
    have hEq : B ∩ H = H.filter (Bare G u) := by
      ext x
      simp [B, and_comm]
    rw [hEq]
    change bareContacts G H u = 2
    omega
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hBare (x : Fin 67) (hx : x ∈ B) : Bare G u x := (mem_filter.mp hx).2
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBH] at hWidth
  have hUpper := hI.card_le_indepNum
  have hm : m ≤ 2 := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hRaw := c.retained_raw_budget hBare hI hChain (by omega)
    (s := 13) (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hBudget := c.retained_subset_spoke_budget hu hCLow hCB hOld hI hChain
    (by omega) (s := 9) (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hSize : I.card = 11 + m := by omega
  rw [hSize] at hFloor
  have hCases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hCases with rfl | rfl | rfl <;> simp [rankFloor] at hFloor <;> omega



open Classical in
theorem Context.thirteen_nine_spokes_grade_le_ten (c : Context G H)
    (hAlpha : G.indepNum = 13) {u : Fin 67} (hu : u ∈ H)
    (hNine : spokes G H u = 9) : bareDegree G u ≤ 10 := by
  have hGrade := c.thirteen_nine_spokes_grade_le_eleven hAlpha hu hNine
  by_contra! h
  have hu11 : bareDegree G u = 11 := by omega
  exact c.thirteen_nine_spokes_grade_eleven_impossible hAlpha (c.thirteen_spokes_nine hAlpha)
    (fun v _ => (bare_degree_le_independence_number G v).trans_eq hAlpha) hu hNine hu11

open Classical in
/-- With c≤9, each selected high supplies at most one crossing plus
three per unit of its shortfall from nine spokes. -/
theorem Context.thirteen_nine_peer_demand (c : Context G H)
    (hAlpha : G.indepNum = 13) {S U : Finset (Fin 67)} (hSH : S ⊆ H) (hUH : U ⊆ H) :
    2 * U.card ≤ S.card + 3 * (∑ v ∈ S, (9 - spokes G H v)) +
      ∑ v ∈ U, (2 - bareContacts G S v) := by
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareContacts G U x ≤ 1 + 3 * (9 - spokes G H x) := by
    have hxH := hSH hx
    have hc := c.thirteen_spokes_nine hAlpha x hxH
    have hb := (bare_degree_le_independence_number G x).trans_eq hAlpha
    have hSplit : bareDegree G x = spokes G H x + bareContacts G H x := by
      simpa [bareDegree, bareContacts, spokes, lows] using
        (bareContacts_partition (I := univ) (H := H) (G := G) x).symm
    have hSub : bareContacts G U x ≤ bareContacts G H x :=
      card_le_card (filter_subset_filter _ hUH)
    by_cases hNine : spokes G H x = 9
    · have := c.thirteen_nine_spokes_grade_le_ten hAlpha hxH hNine
      omega
    · by_cases h13 : bareDegree G x = 13
      · have := c.thirteen_grade_thirteen_spokes_le_six hAlpha hxH h13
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
theorem Context.thirteen_nine_grade_ten_peer_nine (c : Context G H)
    (hAlpha : G.indepNum = 13)
    {u y : Fin 67} (hu : u ∈ H) (hy : y ∈ H)
    (hNine : spokes G H u = 9) (hGrade : bareDegree G u = 10)
    (huy : Bare G u y) : spokes G H y = 9 ∧
      ∃ x ∈ H, ∃ z ∈ H, spokes G H x = 9 ∧ bareDegree G x = 10 ∧
        Bare G x z ∧ spokes G H z ≤ 8 := by
  have hSpokes := c.thirteen_spokes_nine hAlpha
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
  have hm : m ≤ 3 := by omega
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
  have hDemand := c.thirteen_nine_peer_demand hAlpha (S := S) (U := U)
    inter_subset_right ((erase_subset _ _).trans sdiff_subset)
  have hCases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hCases with rfl | rfl | rfl | rfl
  · simp [rankFloor] at hFloor
    omega
  · simp [rankFloor] at hFloor
    have hDefLe : (∑ x ∈ S, (9 - spokes G H x)) ≤ 1 := by omega
    have hSelected (x : Fin 67) (hx : x ∈ I ∩ H) : bareDegree G x ≤ 12 := by
      have hxS : x ∈ S := hx
      have hDefOne := single_le_sum (f := fun z => 9 - spokes G H z)
        (fun _ _ => Nat.zero_le _) hxS
      have hxSpoke := hSpokes x (mem_inter.mp hx).2
      have hAtLeast : 8 ≤ spokes G H x := by omega
      have h := (bare_degree_le_independence_number G x).trans_eq hAlpha
      by_contra! hBig
      have hx13 : bareDegree G x = 13 := by omega
      have := c.thirteen_grade_thirteen_spokes_le_six hAlpha (mem_inter.mp hx).2 hx13
      omega
    have hTight := c.retained_raw_budget hBare hI hChain (by omega) (s := 12) hSelected
    omega
  · simp [rankFloor] at hFloor
    omega
  · simp [rankFloor] at hFloor
    have hS7 : S.card = 7 := by omega
    have hDefZero : (∑ x ∈ S, (9 - spokes G H x)) = 0 := by omega
    have hShortZero : (∑ x ∈ U, (2 - bareContacts G S x)) = 0 := by omega
    have hU3 : U.card = 3 := by omega
    have hEach (x : Fin 67) (hx : x ∈ S) : spokes G H x = 9 := by
      have hTerm := single_le_sum (f := fun z => 9 - spokes G H z)
        (fun _ _ => Nat.zero_le _) hx
      have h := hSpokes x (mem_inter.mp hx).2
      omega
    have hLost : ((B ∩ H) \ I).card = 0 := by omega
    have hKeep : B ∩ H ⊆ I := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
    have hyNine := hEach y (mem_inter.mpr ⟨hKeep (mem_inter.mpr ⟨hyB, hy⟩), hy⟩)
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < U.card by omega)
    have hzH : z ∈ H := (mem_sdiff.mp (mem_of_mem_erase hz)).1
    have hzTerm := single_le_sum (f := fun w => 2 - bareContacts G S w)
      (fun _ _ => Nat.zero_le _) hz
    have hzCross : 2 ≤ bareContacts G S z := by omega
    obtain ⟨x, hx, w, hw, hxw⟩ := one_lt_card.mp
      (show 1 < (S.filter (Bare G z)).card by change 1 < bareContacts G S z; omega)
    have hxS := (mem_filter.mp hx).1
    have hxH : x ∈ H := (mem_inter.mp hxS).2
    have hzx : Bare G z x := (mem_filter.mp hx).2
    have hxz : Bare G x z := ⟨hzx.1.symm, fun ⟨a, hax, haz⟩ => hzx.2 ⟨a, haz, hax⟩⟩
    have hxNine := hEach x hxS
    have hxSplit : bareDegree G x = spokes G H x + bareContacts G H x := by
      simpa [bareDegree, bareContacts, spokes, lows] using
        (bareContacts_partition (I := univ) (H := H) (G := G) x).symm
    have hxPos : 0 < bareContacts G H x := card_pos.mpr ⟨z, mem_filter.mpr ⟨hzH, hxz⟩⟩
    have hxAtMost := c.thirteen_nine_spokes_grade_le_ten hAlpha hxH hxNine
    have hx10 : bareDegree G x = 10 := by omega
    have hzCrossH : 2 ≤ bareContacts G H z :=
      hzCross.trans (card_le_card (filter_subset_filter _ inter_subset_right))
    have hzCap := hSpokes z hzH
    have hzLow : spokes G H z ≤ 8 := by
      by_contra! h
      have hzNine : spokes G H z = 9 := by omega
      have hzGrade := c.thirteen_nine_spokes_grade_le_ten hAlpha hzH hzNine
      have hzSplit : bareDegree G z = spokes G H z + bareContacts G H z := by
        simpa [bareDegree, bareContacts, spokes, lows] using
          (bareContacts_partition (I := univ) (H := H) (G := G) z).symm
      omega
    exact ⟨hyNine, x, hxH, z, hzH, hxNine, hx10, hxz, hzLow⟩

open Classical in
/-- Every nine-spoke high is bare-isolated among highs. -/
theorem Context.thirteen_nine_spokes_no_high (c : Context G H)
    (hAlpha : G.indepNum = 13) {u y : Fin 67} (hu : u ∈ H) (hy : y ∈ H)
    (hNine : spokes G H u = 9) (huy : Bare G u y) : False := by
  have hSplit : bareDegree G u = spokes G H u + bareContacts G H u := by
    simpa [bareDegree, bareContacts, spokes, lows] using
      (bareContacts_partition (I := univ) (H := H) (G := G) u).symm
  have hPos : 0 < bareContacts G H u := card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, huy⟩⟩
  have hAtMost := c.thirteen_nine_spokes_grade_le_ten hAlpha hu hNine
  have hu10 : bareDegree G u = 10 := by omega
  obtain ⟨_, x, hx, z, hz, hx9, hx10, hxz, hzLow⟩ :=
    c.thirteen_nine_grade_ten_peer_nine hAlpha hu hy hNine hu10 huy
  have hz9 := (c.thirteen_nine_grade_ten_peer_nine hAlpha hx hz hx9 hx10 hxz).1
  omega

open Classical in
theorem Context.thirteen_nine_spokes_grade (c : Context G H)
    (hAlpha : G.indepNum = 13) {u : Fin 67} (hu : u ∈ H)
    (hNine : spokes G H u = 9) : bareDegree G u = 9 := by
  have hEmpty : H.filter (Bare G u) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyH, huy⟩ := mem_filter.mp hy
    exact c.thirteen_nine_spokes_no_high hAlpha hu hyH hNine huy
  have hSplit : bareDegree G u = spokes G H u + bareContacts G H u := by
    simpa [bareDegree, bareContacts, spokes, lows] using
      (bareContacts_partition (I := univ) (H := H) (G := G) u).symm
  have hZero : bareContacts G H u = 0 := by simp [bareContacts, hEmpty]
  omega

end
end Erdos151.Order67.ElevenHighThirteen

#print axioms Erdos151.Order67.ElevenHighThirteen.Context.thirteen_nine_spokes_grade_le_eleven
#print axioms Erdos151.Order67.ElevenHighThirteen.Context.thirteen_ten_peer_demand

#print axioms Erdos151.Order67.ElevenHighThirteen.Context.thirteen_spokes_nine
#print axioms Erdos151.Order67.ElevenHighThirteen.Context.thirteen_nine_peer_demand
#print axioms Erdos151.Order67.ElevenHighThirteen.Context.thirteen_nine_grade_ten_peer_nine
#print axioms Erdos151.Order67.ElevenHighThirteen.Context.thirteen_nine_spokes_grade
