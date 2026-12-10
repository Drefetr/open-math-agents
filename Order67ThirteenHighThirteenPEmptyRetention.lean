import Order67ThirteenHighThirteenPEmptyBounds
import Order67ThirteenHighThirteenPQ
import Order67AtMostFiveHighCommon

/-!
# Near-spoke retention exclusions when `P` is empty

The empty-`P` grade envelope bounds every raw bare-degree sum by
`5 |I| + 4 |I ∩ H| + spokeDeficit(I)`.  The centered excess and the marked
packing budget then exclude the two near-spoke profiles used in the local
analysis: twelve-sets retaining six spokes with width at most six, and
eleven-sets retaining seven spokes with width at most four.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts
  low_contacts_drop_at_most_one)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

open Classical in
/-- With `P` empty, the raw bare-degree sum is at most
`5 |I| + 4 |I ∩ H| + spokeDeficit(I)`. -/
theorem noP_raw_sum_envelope
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) ≤
      5 * I.card + 4 * (I ∩ H).card + spokeDeficit G H I := by
  have hSplit := sum_sdiff (f := fun v => bareDegree G v)
    (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hLowSum : (∑ v ∈ I \ H, bareDegree G v) ≤ 5 * (I \ H).card := by
    have h := sum_le_sum (s := I \ H) (fun v hv => hLow v (mem_sdiff.mp hv).2)
    rw [sum_const, smul_eq_mul] at h
    simpa [Nat.mul_comm] using h
  have hHighSum : (∑ v ∈ I ∩ H, bareDegree G v) ≤
      9 * (I ∩ H).card + spokeDeficit G H I := by
    have hEach (v : Fin 67) (hv : v ∈ I ∩ H) :
        bareDegree G v ≤ 9 + (8 - spokes G H v) := by
      have hGrade := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes
        hAlpha hP (mem_inter.mp hv).2
      omega
    have h := sum_le_sum hEach
    rw [sum_add_distrib, sum_const, smul_eq_mul] at h
    simpa [spokeDeficit, Nat.mul_comm] using h
  have hCard := card_sdiff_add_card_inter I H
  omega

#print axioms noP_raw_sum_envelope

open Classical in
/-- A local twelve-set retaining six low bare spokes of an omitted high cannot
have width at most six in the empty-`P` branch. -/
theorem noP_twelve_retains_six_width_le_six_false
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H \ I)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card ≤ 6)
    (hRetain : 6 ≤ bareContacts G (I \ H) u) : False := by
  let c : Erdos151.Order67.ManyHigh.Context G H := ⟨hG, hNo14, by omega, hLow, hSpokes⟩
  obtain ⟨hLocal, hBudget⟩ := twelve_local_and_budget_of_width_six_retaining_six
    hG hNo14 hH hLow hSpokes (mem_sdiff.mp hu).1 hI hI12 hWidth hRetain
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve hG hNo14 hI hLocal hI12
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hRawLower : 88 ≤ ∑ v ∈ I, bareDegree G v := by
    have hCenter : 4 ≤ bareContacts G I u - 2 := by
      have hAll : bareContacts G (I \ H) u ≤ bareContacts G I u := by
        unfold bareContacts
        exact card_le_card (filter_subset_filter _ sdiff_subset)
      omega
    have huOut : u ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hu).2⟩
    have hExcess : 4 ≤ ∑ v ∈ univ \ I, (bareContacts G I v - 2) := by
      have hone := single_le_sum (s := univ \ I)
        (f := fun v => bareContacts G I v - 2) (fun _ _ => Nat.zero_le _) huOut
      omega
    change (∑ v ∈ I, bareDegree G v) =
      effective G I + ∑ v ∈ univ \ I, (bareContacts G I v - 2) at hRaw
    omega
  have hEnvelope := noP_raw_sum_envelope hG hNo14 hH hLow hSpokes hAlpha hP I
  have hT : (I ∩ H).card ≤ 6 := hWidth
  have hDeltaLower : 4 ≤ spokeDeficit G H I := by omega
  have hContactsBound : bareContacts G (I \ H) u ≤ 2 + (I ∩ H).card := by
    have := hBudget
    omega
  omega

#print axioms noP_twelve_retains_six_width_le_six_false

open Classical in
/-- The empty-`P` eleven-set profile with seven retained spokes is impossible:
if it were nonlocal, its one-step successor would be an excluded twelve-set. -/
theorem noP_eleven_retains_seven_width_le_four_false
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H \ I)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 4)
    (hRetain : 7 ≤ bareContacts G (I \ H) u) : False := by
  let c : Erdos151.Order67.ManyHigh.Context G H := ⟨hG, hNo14, by omega, hLow, hSpokes⟩
  have huI : u ∉ I := (mem_sdiff.mp hu).2
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ12 : J.card = 12 := by rw [hStep.size, hI11]
    have hDrop := low_contacts_drop_at_most_one (H := H) u hStep
    have hJRetain : 6 ≤ bareContacts G (J \ H) u := by omega
    have huJ : u ∈ H \ J := by
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1, ?_⟩
      intro huJ
      have : bareContacts G (J \ H) u = 0 := by
        unfold bareContacts
        apply card_eq_zero.mpr
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        have hxJ : x ∈ J := (mem_sdiff.mp (mem_filter.mp hx).1).1
        have hAdj : G.Adj u x := (mem_filter.mp hx).2.1
        have hne : u ≠ x := hAdj.ne
        exact hJ huJ hxJ hne hAdj
      omega
    have hJWidth : (J ∩ H).card ≤ 6 := by
      have hStepWidth := Erdos151.Order67.AtMostFiveHigh.step_high_bound (H := H) hStep
      omega
    exact noP_twelve_retains_six_width_le_six_false hG hNo14 hH hLow hSpokes
      hAlpha hP huJ hJ hJ12 hJWidth hJRetain
  have hFloor : 74 ≤ effective G I :=
    effective_floor_at_local_eleven hG hNo14 hI hLocal hI11
  have hMark := c.marked_budget hI hu
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hRawLower : 79 ≤ ∑ v ∈ I, bareDegree G v := by
    have hCenter : 5 ≤ bareContacts G I u - 2 := by
      have hAll : bareContacts G (I \ H) u ≤ bareContacts G I u := by
        unfold bareContacts
        exact card_le_card (filter_subset_filter _ sdiff_subset)
      omega
    have huOut : u ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ _, huI⟩
    have hExcess : 5 ≤ ∑ v ∈ univ \ I, (bareContacts G I v - 2) := by
      have hone := single_le_sum (s := univ \ I)
        (f := fun v => bareContacts G I v - 2) (fun _ _ => Nat.zero_le _) huOut
      omega
    change (∑ v ∈ I, bareDegree G v) =
      effective G I + ∑ v ∈ univ \ I, (bareContacts G I v - 2) at hRaw
    omega
  have hEnvelope := noP_raw_sum_envelope hG hNo14 hH hLow hSpokes hAlpha hP I
  change effective G I + bareContacts G (I \ H) u + spokeDeficit G H I +
    markedShortage G H I u ≤ 5 * I.card + 2 * H.card + (I ∩ H).card at hMark
  have hT : (I ∩ H).card ≤ 4 := hWidth
  omega

#print axioms noP_eleven_retains_seven_width_le_four_false

open Classical in
/-- A ten-set with width at most two cannot retain eight low spokes in the
empty-`P` branch. If it is nonlocal, its enlargement is one of the excluded
eleven-set profiles. -/
theorem noP_ten_retains_eight_width_le_two
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H \ I)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 2)
    (hRetain : 8 ≤ bareContacts G (I \ H) u) : False := by
  by_cases hLocal : OrdinaryLocal G I
  · have hFloor : 63 ≤ effective G I :=
      effective_floor_at_local_ten hG hNo14 hI hLocal hI10
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    have hRawLower : 69 ≤ ∑ v ∈ I, bareDegree G v := by
      have hCenter : 6 ≤ bareContacts G I u - 2 := by
        have hAll : bareContacts G (I \ H) u ≤ bareContacts G I u := by
          unfold bareContacts
          exact card_le_card (filter_subset_filter _ sdiff_subset)
        omega
      have huOut : u ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hu).2⟩
      have hExcess : 6 ≤ ∑ v ∈ univ \ I, (bareContacts G I v - 2) := by
        have hone := single_le_sum (s := univ \ I)
          (f := fun v => bareContacts G I v - 2) (fun _ _ => Nat.zero_le _) huOut
        omega
      change (∑ v ∈ I, bareDegree G v) =
        effective G I + ∑ v ∈ univ \ I, (bareContacts G I v - 2) at hRaw
      omega
    have hRawUpper : (∑ v ∈ I, bareDegree G v) ≤ 66 := by
      have hEach (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 13 :=
        (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha)
      have hHigh := sum_le_sum hEach
      have hHighCap : (∑ v ∈ I ∩ H, bareDegree G v) ≤ 13 * (I ∩ H).card := by
        simpa [Nat.mul_comm] using hHigh
      have hLowCap : (∑ v ∈ I \ H, bareDegree G v) ≤ 5 * (I \ H).card := by
        have h := sum_le_sum (s := I \ H) (fun v hv => hLow v (mem_sdiff.mp hv).2)
        simpa [Nat.mul_comm] using h
      have hPart := sum_sdiff (f := fun v => bareDegree G v)
        (show I ∩ H ⊆ I from inter_subset_left)
      rw [sdiff_inter_self_left] at hPart
      have hLowCard : (I \ H).card = 10 - (I ∩ H).card := by
        have hc := card_sdiff_add_card_inter I H
        omega
      rw [hLowCard] at hLowCap
      omega
    omega
  · obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hLocal
    have hJ11 : J.card = 11 := by rw [hStep.size, hI10]
    have hDrop := low_contacts_drop_at_most_one (H := H) u hStep
    have hRetainJ : 7 ≤ bareContacts G (J \ H) u := by omega
    have huJ : u ∈ H \ J := by
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1, ?_⟩
      intro huJ
      have hZero : bareContacts G (J \ H) u = 0 := by
        unfold bareContacts
        apply card_eq_zero.mpr
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        have hxJ : x ∈ J := (mem_sdiff.mp (mem_filter.mp hx).1).1
        have hAdj : G.Adj u x := (mem_filter.mp hx).2.1
        exact hJ huJ hxJ hAdj.ne hAdj
      omega
    have hJWidth : (J ∩ H).card ≤ 4 := by
      have hStepWidth := Erdos151.Order67.AtMostFiveHigh.step_high_bound (H := H) hStep
      omega
    exact noP_eleven_retains_seven_width_le_four_false hG hNo14 hH hLow hSpokes
      hAlpha hP huJ hJ hJ11 hJWidth hRetainJ

#print axioms noP_ten_retains_eight_width_le_two

open Classical in
/-- Among highs other than `u`, those with no ordinary adjacency to the eight
low bare spokes of an eight-spoke `u` form a clique in the empty-`P` branch. -/
theorem noP_highs_missing_eight_low_spokes_form_clique
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) {u : Fin 67} (hu : u ∈ H)
    (hu8 : spokes G H u = 8) :
    let C := (lows H).filter (Bare G u)
    let M := H.filter fun v => v ≠ u ∧ ∀ x ∈ C, ¬ G.Adj v x
    ∀ v ∈ M, ∀ w ∈ M, v ≠ w → G.Adj v w := by
  classical
  dsimp
  let C := (lows H).filter (Bare G u)
  let M := H.filter fun v => v ≠ u ∧ ∀ x ∈ C, ¬ G.Adj v x
  have hCcard : C.card = 8 := by
    simpa [C, spokes, lows, bareContacts] using hu8
  have hCind : G.IsIndepSet C := by
    simpa [C] using bareNeighbors_independent G (lows H) u
  have hCLow (x : Fin 67) (hx : x ∈ C) : x ∉ H :=
    (mem_sdiff.mp (mem_filter.mp hx).1).2
  intro v hvM w hwM hvw
  have hvH : v ∈ H := (mem_filter.mp hvM).1
  have hwH : w ∈ H := (mem_filter.mp hwM).1
  have hvMiss := (mem_filter.mp hvM).2.2
  have hwMiss := (mem_filter.mp hwM).2.2
  by_contra hNotAdj
  let I := insert v (insert w C)
  have hwC : w ∉ C := fun hw => hCLow w hw hwH
  have hvC : v ∉ C := fun hv => hCLow v hv hvH
  have hInner : G.IsIndepSet (insert w C : Finset (Fin 67)) :=
    indep_insert_of_misses hCind (fun x hx => hwMiss x hx)
  have hIind : G.IsIndepSet I :=
    indep_insert_of_misses hInner (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hNotAdj
      · exact hvMiss x hx)
  have hI10 : I.card = 10 := by
    dsimp [I]
    rw [card_insert_of_notMem (by
      intro hv
      rcases mem_insert.mp hv with hvw' | hvC'
      · exact hvw hvw'
      · exact hvC hvC'), card_insert_of_notMem hwC, hCcard]
  have huI : u ∉ I := by
    dsimp [I]
    intro h
    rcases mem_insert.mp h with huv | huWC
    · exact (mem_filter.mp hvM).2.1 huv.symm
    · rcases mem_insert.mp huWC with huw | huC
      · exact (mem_filter.mp hwM).2.1 huw.symm
      · exact hCLow u huC hu
  have hWidth : (I ∩ H).card ≤ 2 := by
    have hSub : I ∩ H ⊆ {v, w} := by
      intro x hxInter
      have hxH := (mem_inter.mp hxInter).2
      rcases mem_insert.mp (mem_inter.mp hxInter).1 with rfl | hx
      · simp
      · rcases mem_insert.mp hx with rfl | hxC
        · simp
        · exact (hCLow x hxC hxH).elim
    have hCard := card_le_card hSub
    simpa [hvw] using hCard
  have hRetain : 8 ≤ bareContacts G (I \ H) u := by
    have hCsub : C ⊆ I \ H := by
      intro x hx
      refine mem_sdiff.mpr ⟨?_, hCLow x hx⟩
      simp [I, hx]
    have hSub : C ⊆ (I \ H).filter (Bare G u) := by
      intro x hx
      exact mem_filter.mpr ⟨hCsub hx, (mem_filter.mp hx).2⟩
    change 8 ≤ ((I \ H).filter (Bare G u)).card
    have hle := card_le_card hSub
    omega
  have huMem : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  exact noP_ten_retains_eight_width_le_two hG hNo14 hH hLow hSpokes hAlpha hP
    huMem hIind hI10 hWidth hRetain

#print axioms noP_highs_missing_eight_low_spokes_form_clique

open Classical in
/-- If all ordinary high neighbors of an eight-spoke `u` miss its low bare
spokes, any bare high neighbor is its sole ordinary high neighbor. -/
theorem noP_bare_high_neighbor_is_sole_ordinary_high_neighbor
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) {u z : Fin 67} (hu : u ∈ H)
    (hu8 : spokes G H u = 8) (hz : z ∈ H) (huz : Bare G u z) :
    ∀ y ∈ H, G.Adj u y → y = z := by
  classical
  let C := (lows H).filter (Bare G u)
  let M := H.filter fun v => v ≠ u ∧ ∀ x ∈ C, ¬ G.Adj v x
  have hMiss (y : Fin 67) (hy : y ∈ H) (huy : G.Adj u y) :
      ∀ x ∈ C, ¬ G.Adj y x := by
    intro x hx hyx
    exact (mem_filter.mp hx).2.2 ⟨y, huy.symm, hyx⟩
  have hzM : z ∈ M := by
    apply mem_filter.mpr
    refine ⟨hz, ?_, hMiss z hz huz.1⟩
    exact (G.ne_of_adj huz.1).symm
  have hClique := noP_highs_missing_eight_low_spokes_form_clique
    hG hNo14 hH hLow hSpokes hAlpha hP hu hu8
  intro y hy huy
  by_cases hyz : y = z
  · exact hyz
  have hyM : y ∈ M := by
    apply mem_filter.mpr
    refine ⟨hy, ?_, hMiss y hy huy⟩
    intro hyu
    subst y
    exact (G.ne_of_adj huy).elim rfl
  have hEdge := hClique y hyM z hzM (by
    intro hyz'
    exact hyz hyz')
  exact False.elim (huz.2 ⟨y, huy.symm, hEdge⟩)

#print axioms noP_bare_high_neighbor_is_sole_ordinary_high_neighbor

end Erdos151.Order67.ThirteenHighThirteen
