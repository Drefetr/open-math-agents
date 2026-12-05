import Order67TenHighThirteenEleven

/-! Nine-spoke terminal deficits at independence thirteen. -/
namespace Erdos151.Order67.TenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- Chosen high vertices can supply at most four high contacts per
unit of shortfall from ten spokes. -/
theorem Context.thirteen_nine_peer_demand (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    {S U : Finset (Fin 67)} (hSH : S ⊆ H) (hUH : U ⊆ H) :
    2 * U.card ≤ 4 * (∑ v ∈ S, (9 - spokes G H v)) +
      ∑ v ∈ U, (2 - bareContacts G S v) := by
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareContacts G U x ≤ 4 * (9 - spokes G H x) := by
    have hxH := hSH hx
    have hCap := hSpokes x hxH
    by_cases hNine : spokes G H x = 9
    · have hZero : bareContacts G H x = 0 := by
        change (H.filter (Bare G x)).card = 0
        rw [filter_false_of_mem (fun y hy hb =>
          c.thirteen_nine_spokes_no_high hAlpha hSpokes hxH hy hNine hb), card_empty]
      have hSub : bareContacts G U x ≤ bareContacts G H x :=
        card_le_card (filter_subset_filter _ hUH)
      omega
    · have hGrade := c.thirteen_bare_grade_le_twelve hAlpha hSpokes hxH
      have hSplit : bareDegree G x = spokes G H x + bareContacts G H x := by
        simpa [bareDegree, bareContacts, spokes, lows] using
          (bareContacts_partition (I := univ) (H := H) (G := G) x).symm
      have hSub : bareContacts G U x ≤ bareContacts G H x :=
        card_le_card (filter_subset_filter _ hUH)
      omega
  have hCross := sum_le_sum (s := S) hEach
  rw [sum_bareContacts_comm, ← mul_sum] at hCross
  have hNeeded := sum_le_sum (s := U) (f := fun _ => 2)
    (g := fun v => bareContacts G S v + (2 - bareContacts G S v))
    (fun _ _ => by omega)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hNeeded
  omega


open Classical in
theorem Context.thirteen_nine_single_peer_demand (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    {S U : Finset (Fin 67)} (hSH : S ⊆ H) (hUH : U ⊆ H) (hU : U.card ≤ 1) :
    2 * U.card ≤ (∑ v ∈ S, (9 - spokes G H v)) +
      ∑ v ∈ U, (2 - bareContacts G S v) := by
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareContacts G U x ≤ 9 - spokes G H x := by
    have hxH := hSH hx
    have hCap := hSpokes x hxH
    have hContact : bareContacts G U x ≤ U.card := card_le_card (filter_subset _ _)
    by_cases hNine : spokes G H x = 9
    · have hZero : bareContacts G H x = 0 := by
        change (H.filter (Bare G x)).card = 0
        rw [filter_false_of_mem (fun y hy hb =>
          c.thirteen_nine_spokes_no_high hAlpha hSpokes hxH hy hNine hb), card_empty]
      have hSub : bareContacts G U x ≤ bareContacts G H x :=
        card_le_card (filter_subset_filter _ hUH)
      omega
    · omega
  have hCross := sum_le_sum (s := S) hEach
  rw [sum_bareContacts_comm] at hCross
  have hNeeded := sum_le_sum (s := U) (f := fun _ => 2)
    (g := fun v => bareContacts G S v + (2 - bareContacts G S v))
    (fun _ _ => by omega)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hNeeded
  omega

open Classical in
/-- At most three omitted peers supply at most two contacts per selected
spoke-deficit unit: three contacts at an eight-spoke high would give
the already excluded bare grade eleven. -/
theorem Context.thirteen_nine_three_peer_demand (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H)
    (hNine : spokes G H u = 9) (hI : G.IsIndepSet I) (huI : u ∉ I)
    (hU : ((H \ I).erase u).card ≤ 3) :
    let S := I ∩ H
    let U := (H \ I).erase u
    2 * U.card ≤ 2 * (∑ v ∈ S, (9 - spokes G H v)) +
      ∑ v ∈ U, (2 - bareContacts G S v) := by
  dsimp only
  let S := I ∩ H
  let U := (H \ I).erase u
  have hGrade (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 12 :=
    c.thirteen_bare_grade_le_twelve hAlpha hSpokes hv
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareContacts G U x ≤ 2 * (9 - spokes G H x) := by
    have hxI := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hCap := hSpokes x hxH
    have hSub : H.filter (Bare G x) ⊆ U := by
      intro y hy
      obtain ⟨hyH, hxy⟩ := mem_filter.mp hy
      have hyI : y ∉ I := by
        intro hyI
        exact hI hxI hyI hxy.1.ne hxy.1
      have hyu : y ≠ u := by
        intro h
        subst y
        have hux : Bare G u x :=
          ⟨hxy.1.symm, fun ⟨z, hzu, hzx⟩ => hxy.2 ⟨z, hzx, hzu⟩⟩
        exact c.thirteen_nine_spokes_no_high hAlpha hSpokes hu hxH hNine hux
      exact mem_erase.mpr ⟨hyu, mem_sdiff.mpr ⟨hyH, hyI⟩⟩
    have hHigh : bareContacts G H x ≤ 3 :=
      (card_le_card hSub).trans hU
    have hContact : bareContacts G U x ≤ bareContacts G H x :=
      card_le_card (filter_subset_filter _ ((erase_subset _ _).trans sdiff_subset))
    by_cases hNineX : spokes G H x = 9
    · have hZero : bareContacts G H x = 0 := by
        change (H.filter (Bare G x)).card = 0
        rw [filter_false_of_mem (fun y hy hb =>
          c.thirteen_nine_spokes_no_high hAlpha hSpokes hxH hy hNineX hb), card_empty]
      omega
    · by_cases hEight : spokes G H x = 8
      · have hSplit : bareDegree G x = spokes G H x + bareContacts G H x := by
          simpa [bareDegree, bareContacts, spokes, lows] using
            (bareContacts_partition (I := univ) (H := H) (G := G) x).symm
        have hNot : bareContacts G H x ≠ 3 := by
          intro hThree
          have hx11 : bareDegree G x = 11 := by omega
          exact c.thirteen_eight_spokes_grade_eleven_impossible hAlpha hSpokes hGrade
            hxH hEight hx11
        omega
      · omega
  have hCross := sum_le_sum (s := S) hEach
  rw [sum_bareContacts_comm, ← mul_sum] at hCross
  have hNeeded := sum_le_sum (s := U) (f := fun _ => 2)
    (g := fun v => bareContacts G S v + (2 - bareContacts G S v))
    (fun _ _ => by omega)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hNeeded
  change 2 * U.card ≤ 2 * (∑ v ∈ S, (9 - spokes G H v)) +
    ∑ v ∈ U, (2 - bareContacts G S v)
  omega


open Classical in
/-- A terminal obtained from ten bare lows fails at ranks eleven to thirteen. -/
theorem Context.thirteen_low_nine_nonlocal (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    {C I : Finset (Fin 67)} {u : Fin 67} {m : Nat}
    (hu : u ∈ H) (hNine : spokes G H u = 9) (hC : C.card = 9) (hCLow : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (hI : G.IsIndepSet I)
    (hChain : EnlargementChain C I m) (hm : 1 ≤ m ∧ m ≤ 4) :
    ¬ OrdinaryLocal G I := by
  intro hLocal
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := low_chain_high_bound hCLow hChain
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hRaw := c.retained_raw_budget hOld hI hChain (by omega)
    (s := 13) (fun v hv => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hMarked := c.retained_spoke_budget hu hCLow hOld hI hChain (by omega)
    (s := 9) (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hSize : I.card = 9 + m := by omega
  rw [hSize] at hFloor
  have hRetain : 9 - m ≤ (C ∩ I).card := by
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
  have hContact : 9 - m ≤ bareContacts G (I \ H) u :=
    hRetain.trans (card_le_card hSub)
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  let S := I ∩ H
  let U := (H \ I).erase u
  change S.card ≤ 2 * m at hWidth
  change (I \ H).card + S.card = I.card at hPart
  change (H \ I).card + S.card = 10 at hHigh
  have hUCard : U.card + 1 = (H \ I).card := by
    dsimp [U]
    rw [card_erase_of_mem huOut]
    have hPos : 0 < (H \ I).card := card_pos.mpr ⟨u, huOut⟩
    omega
  have hDef :
      (∑ v ∈ S, spokes G H v) + (∑ v ∈ S, (9 - spokes G H v)) = 9 * S.card := by
    rw [← sum_add_distrib]
    calc
      (∑ v ∈ S, (spokes G H v + (9 - spokes G H v))) = ∑ _v ∈ S, (9 : Nat) := by
        apply sum_congr rfl
        intro v hv
        have h := hSpokes v (mem_inter.mp hv).2
        omega
      _ = 9 * S.card := by simp [Nat.mul_comm]
  have hFull := c.marked_spoke_budget hI huOut
  change effective G I + bareContacts G (I \ H) u +
      (∑ v ∈ U, (2 - bareContacts G S v)) ≤
      5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hFull
  have hSpokeCap : (∑ v ∈ S, spokes G H v) ≤ 9 * S.card := by omega
  have hDemand := c.thirteen_nine_peer_demand hAlpha hSpokes (S := S) (U := U)
    inter_subset_right ((erase_subset _ _).trans sdiff_subset)
  have hCases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hCases with rfl | rfl | rfl | rfl
  · simp [rankFloor] at hFloor
    omega
  · simp [rankFloor] at hFloor
    omega
  · simp [rankFloor] at hFloor
    have hUthree : U.card ≤ 3 := by omega
    have hSmall := c.thirteen_nine_three_peer_demand hAlpha hSpokes hu hNine hI huI hUthree
    change 2 * U.card ≤ 2 * (∑ v ∈ S, (9 - spokes G H v)) +
      ∑ v ∈ U, (2 - bareContacts G S v) at hSmall
    omega
  · simp [rankFloor] at hFloor
    have hUone : U.card ≤ 1 := by omega
    have hSmall := c.thirteen_nine_single_peer_demand hAlpha hSpokes
      (S := S) (U := U) inter_subset_right ((erase_subset _ _).trans sdiff_subset) hUone
    omega


end
end Erdos151.Order67.TenHighThirteen

#print axioms Erdos151.Order67.TenHighThirteen.Context.thirteen_nine_peer_demand

#print axioms Erdos151.Order67.TenHighThirteen.Context.thirteen_low_nine_nonlocal
