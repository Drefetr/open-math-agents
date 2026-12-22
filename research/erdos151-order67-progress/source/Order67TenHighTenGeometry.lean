import Order67TenHighThirteenRigidity
import Order67AtMostFiveHighCommon

/-! Ten highs at independence ten, conditional on six low spokes per high. -/
namespace Erdos151.Order67.TenHighThirteen
open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- The six-spoke marked cap excludes bare grade ten. -/
theorem Context.ten_bare_grade_le_nine (c : Context G H)
    (hAlpha : G.indepNum = 10) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (u : Fin 67) : bareDegree G u ≤ 9 := by
  by_contra! hLarge
  have hU : bareDegree G u = 10 := by
    have h := bare_degree_le_independence_number G u
    omega
  have huH : u ∈ H := by
    by_contra h
    have := c.lowGrade u h
    omega
  let I := univ.filter (Bare G u)
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ u
  have hI10 : I.card = 10 := hU
  have huI : u ∉ I := fun h => (mem_filter.mp h).2.1.ne rfl
  have hWidth : (I ∩ H).card ≤ 9 := by
    have hSub : I ∩ H ⊆ H.erase u := by
      intro x hx
      exact mem_erase.mpr ⟨fun h => huI (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
    have h := card_le_card hSub
    simpa [huH, c.ten] using h
  let C := I \ H
  have hCLow : C ⊆ lows H := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x :=
    (mem_filter.mp (mem_sdiff.mp hx).1).2
  have hPart := card_sdiff_add_card_inter I H
  have hCpos : 0 < C.card := by dsimp [C]; omega
  have hBudget := c.retained_subset_spoke_budget huH hCLow sdiff_subset hOld hI
    (EnlargementChain.refl I) (m := 0) (s := 6) (by omega)
    (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hHigh := c.high_partition I
  have hLocal := ordinary_local_of_maximum_independent hI (by omega)
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  change 63 ≤ effective G I at hFloor
  dsimp [C] at hCpos hBudget
  omega

open Classical in
/-- A maximum ten contains between four and seven highs. -/
theorem Context.ten_maximum_high_width (c : Context G H)
    (hAlpha : G.indepNum = 10) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI10 : I.card = 10) :
    4 ≤ (I ∩ H).card ∧ (I ∩ H).card ≤ 7 := by
  have hGrade (v : Fin 67) : bareDegree G v ≤ 9 :=
    c.ten_bare_grade_le_nine hAlpha hSpokes v
  have hCap := independent_bare_sum_high_low_cap (I := I) c.lowGrade
    (fun v _ => hGrade v)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hLocal := ordinary_local_of_maximum_independent hI (by omega)
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  change 63 ≤ effective G I at hFloor
  have hMarked := c.effective_rank_cap hI (s := 6)
    (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  omega

open Classical in
/-- A six-spoke high cannot have bare grade nine. -/
theorem Context.ten_six_spokes_grade_le_eight (c : Context G H)
    (hAlpha : G.indepNum = 10) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {u : Fin 67} (hu : u ∈ H) (hSix : spokes G H u = 6) :
    bareDegree G u ≤ 8 := by
  by_contra! hLarge
  have hGrade (v : Fin 67) : bareDegree G v ≤ 9 :=
    c.ten_bare_grade_le_nine hAlpha hSpokes v
  have hU : bareDegree G u = 9 := by have h := hGrade u; omega
  let B := univ.filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  have hB : B.card = 9 := hU
  have hC : C.card = 6 := hSix
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have hBH : (B ∩ H).card = 3 := by
    have hSplit : bareDegree G u = spokes G H u + bareContacts G H u := by
      simpa [bareDegree, bareContacts, spokes, lows] using
        (bareContacts_partition (I := univ) (H := H) (G := G) u).symm
    have hEq : B ∩ H = H.filter (Bare G u) := by
      ext x
      simp [B, and_comm]
    rw [hEq]
    change bareContacts G H u = 3
    omega
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hBare (x : Fin 67) (hx : x ∈ B) : Bare G u x := (mem_filter.mp hx).2
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBH] at hWidth
  have hUpper := hI.card_le_indepNum
  have hm : m ≤ 1 := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hRaw := c.retained_raw_budget hBare hI hChain (by omega)
    (s := 9) (fun v _ => hGrade v)
  have hBudget := c.retained_subset_spoke_budget hu hCLow hCB hOld hI hChain
    (by omega) (s := 6) (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hSize : I.card = 9 + m := by omega
  rw [hSize] at hFloor
  have hCases : m = 0 ∨ m = 1 := by omega
  rcases hCases with rfl | rfl <;> simp [rankFloor] at hFloor <;> omega

open Classical in
/-- A maximum ten retains at most two low bare neighbors of any omitted high. -/
theorem Context.ten_maximum_retained_low_le_two (c : Context G H)
    (hAlpha : G.indepNum = 10) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    {u : Fin 67} (hu : u ∈ H) :
    bareContacts G (I \ H) u ≤ 2 := by
  by_contra! hThree
  have huI : u ∉ I := by
    intro huI
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < bareContacts G (I \ H) u by omega)
    obtain ⟨hvI, huv⟩ := mem_filter.mp hv
    exact hI huI (mem_sdiff.mp hvI).1 huv.1.ne huv.1
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  let S := I ∩ H
  let U := (H \ I).erase u
  have hWidth := c.ten_maximum_high_width hAlpha hSpokes hI hI10
  change 4 ≤ S.card ∧ S.card ≤ 7 at hWidth
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  have hHigh := c.high_partition I
  change (H \ I).card + S.card = 10 at hHigh
  have hUCard : U.card + 1 = (H \ I).card := by
    dsimp [U]
    rw [card_erase_of_mem huOut]
    have hPos : 0 < (H \ I).card := card_pos.mpr ⟨u, huOut⟩
    omega
  have hLocal := ordinary_local_of_maximum_independent hI (by omega)
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  change 63 ≤ effective G I at hFloor
  have hFull := c.marked_spoke_budget hI huOut
  change effective G I + bareContacts G (I \ H) u +
      (∑ v ∈ U, (2 - bareContacts G S v)) ≤
      5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hFull
  have hEach (v : Fin 67) (hv : v ∈ S) : spokes G H v ≤ 6 :=
    hSpokes v (mem_inter.mp hv).2
  have hSpokeCap := sum_le_sum (s := S) hEach
  simp only [sum_const, smul_eq_mul] at hSpokeCap
  have hS4 : S.card = 4 := by omega
  have hU5 : U.card = 5 := by omega
  have hShort : (∑ v ∈ U, (2 - bareContacts G S v)) = 0 := by omega
  have hEq : (∑ v ∈ S, spokes G H v) = ∑ _v ∈ S, (6 : Nat) := by
    simp only [sum_const, smul_eq_mul]
    omega
  have hAll := (sum_eq_sum_iff_of_le hEach).mp hEq
  have hEachCross (v : Fin 67) (hv : v ∈ S) : bareContacts G U v ≤ 2 := by
    have hvH := (mem_inter.mp hv).2
    have hGrade := c.ten_six_spokes_grade_le_eight hAlpha hSpokes hvH (hAll v hv)
    have hSplit : bareDegree G v = spokes G H v + bareContacts G H v := by
      simpa [bareDegree, bareContacts, spokes, lows] using
        (bareContacts_partition (I := univ) (H := H) (G := G) v).symm
    have hSub : bareContacts G U v ≤ bareContacts G H v :=
      card_le_card (filter_subset_filter _ ((erase_subset _ _).trans sdiff_subset))
    have hSix := hAll v hv
    omega
  have hCross := sum_le_sum (s := S) hEachCross
  rw [sum_bareContacts_comm, sum_const, smul_eq_mul, hS4] at hCross
  have hNeeded := sum_le_sum (s := U) (f := fun _ => 2)
    (g := fun v => bareContacts G S v + (2 - bareContacts G S v))
    (fun _ _ => by omega)
  rw [sum_add_distrib, sum_const, smul_eq_mul, hU5, hShort, add_zero] at hNeeded
  omega

open Classical in
/-- Every low independent eight ordinarily meets every high. -/
theorem Context.ten_low_eight_meets_high (c : Context G H)
    (hAlpha : G.indepNum = 10) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJL : J ⊆ lows H)
    (hJ8 : J.card = 8) {v : Fin 67} (hv : v ∈ H) :
    0 < ordinaryContacts G J v := by
  by_contra! hZero
  have hMiss (x : Fin 67) (hx : x ∈ J) : ¬ G.Adj v x := by
    intro hAdj
    have hPos : 0 < ordinaryContacts G J v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hAdj⟩⟩
    omega
  have hvJ : v ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 hv
  let I := insert v J
  have hI : G.IsIndepSet I := indep_insert_of_misses hJ hMiss
  have hI9 : I.card = 9 := by simp [I, hvJ, hJ8]
  have hWidth : (I ∩ H).card ≤ 1 := by
    have hSub : I ∩ H ⊆ {v} := by
      intro x hx
      obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxI with rfl | hxJ
      · exact mem_singleton_self _
      · exact ((mem_sdiff.mp (hJL hxJ)).2 hxH).elim
    simpa using card_le_card hSub
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hK10 : K.card = 10 := by have := hStep.size; omega
    have hWidthK := step_high_bound (H := H) hStep
    have hWide := c.ten_maximum_high_width hAlpha hSpokes hK hK10
    omega
  have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := independent_bare_sum_high_low_cap (I := I) c.lowGrade
    (fun x _ => c.ten_bare_grade_le_nine hAlpha hSpokes x)
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
/-- Every maximum ten contains a high with six low bare neighbors. -/
theorem Context.ten_maximum_selects_six_spokes (c : Context G H)
    (hAlpha : G.indepNum = 10) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI10 : I.card = 10) :
    ∃ v ∈ I ∩ H, spokes G H v = 6 := by
  by_contra! hNo
  have hLess (v : Fin 67) (hv : v ∈ I ∩ H) : spokes G H v ≤ 5 := by
    have h := hSpokes v (mem_inter.mp hv).2
    have hNe := hNo v hv
    omega
  have hWidth := c.ten_maximum_high_width hAlpha hSpokes hI hI10
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hCap := c.effective_rank_cap hI (s := 5) hLess
  have hLocal := ordinary_local_of_maximum_independent hI (by omega)
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  change 63 ≤ effective G I at hFloor
  omega

end
end Erdos151.Order67.TenHighThirteen

#print axioms Erdos151.Order67.TenHighThirteen.Context.ten_six_spokes_grade_le_eight
#print axioms Erdos151.Order67.TenHighThirteen.Context.ten_maximum_high_width
#print axioms Erdos151.Order67.TenHighThirteen.Context.ten_maximum_retained_low_le_two
#print axioms Erdos151.Order67.TenHighThirteen.Context.ten_low_eight_meets_high
#print axioms Erdos151.Order67.TenHighThirteen.Context.ten_maximum_selects_six_spokes
