import Order67ThirteenHighTwelveZeroStar

/-! Purity of high-grade types at rank twelve without eight-spoke highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
/-- A degree-eleven high with at least three low spokes is pure. -/
theorem rank_twelve_grade_eleven_three_spokes_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (hu11 : bareDegree G u = 11) (hu3 : 3 ≤ spokes G H u) :
    ∀ v, G.Adj u v → Bare G u v := by
  classical
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB11 : B.card = 11 := (bare_row_card u).trans hu11
  have hRet : bareContacts G (B \ H) u = spokes G H u := by
    unfold bareContacts spokes ElevenHighThirteen.lows
    congr 1
    ext x
    simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  intro v huv
  by_contra hNot
  have hvB : v ∉ B := fun h => hNot (mem_filter.mp h).2
  have hMiss : ∀ x ∈ B, ¬ G.Adj v x := by
    intro x hx hvx
    exact (mem_filter.mp hx).2.2 ⟨v, huv.symm, hvx⟩
  let I := insert v B
  have hI : G.IsIndepSet I := indep_insert_of_misses hB hMiss
  have hI12 : I.card = 12 := by dsimp [I]; rw [card_insert_of_notMem hvB, hB11]
  have hKeep : 3 ≤ bareContacts G (I \ H) u := by
    have hSub : B \ H ⊆ I \ H := by
      intro x hx
      exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    have h := card_le_card (filter_subset_filter (Bare G u) hSub)
    change bareContacts G (B \ H) u ≤ bareContacts G (I \ H) u at h
    omega
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hCap := thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hI hI12
    (mem_sdiff.mpr ⟨huH, huI⟩)
  omega

open Classical in
/-- An eleven-set with six or fewer highs cannot retain five low and ten total
bare contacts to a high. -/
theorem rank_twelve_no_eleven_six_highs_five_low_ten_total
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (hWidth : (I ∩ H).card ≤ 6)
    (hRet : 5 ≤ bareContacts G (I \ H) u) (hTotal : 10 ≤ bareContacts G I u) : False := by
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal : OrdinaryLocal G I :=
    retained_contacts_local_of_successor_cap huH hI (k := 2) (by omega)
      (fun J hJ hJsize huJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha
        hSpokes hJ (by omega) huJ)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes huH hI hI11 hRet
  have hUpper := rank_twelve_no_eight_raw_deficit_bound (I := I) c hH hAlpha hSpokes
  rw [hI11] at hUpper
  have hEx : 8 ≤ ∑ w ∈ univ \ I, (bareContacts G I w - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun w => bareContacts G I w - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ w ∈ I, bareDegree G w) = effective G I + _ at hRaw
  omega

open Classical in
/-- Degree-ten highs with five or six low spokes are pure. -/
theorem rank_twelve_grade_ten_five_spokes_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (hu10 : bareDegree G u = 10) (hu5 : 5 ≤ spokes G H u) :
    ∀ v, G.Adj u v → Bare G u v := by
  classical
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB10 : B.card = 10 := (bare_row_card u).trans hu10
  have hBWidth : (B ∩ H).card ≤ 5 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hRet : bareContacts G (B \ H) u = spokes G H u := by
    unfold bareContacts spokes ElevenHighThirteen.lows
    congr 1
    ext x
    simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  have hAll : bareContacts G B u = 10 := by
    change (B.filter (Bare G u)).card = 10
    have hEq : B.filter (Bare G u) = B := by
      apply filter_eq_self.mpr
      intro x hx
      exact (mem_filter.mp hx).2
    rw [hEq, hB10]
  intro v huv
  by_contra hNot
  have hvB : v ∉ B := fun h => hNot (mem_filter.mp h).2
  have hMiss : ∀ x ∈ B, ¬ G.Adj v x := by
    intro x hx hvx
    exact (mem_filter.mp hx).2.2 ⟨v, huv.symm, hvx⟩
  let I := insert v B
  have hI : G.IsIndepSet I := indep_insert_of_misses hB hMiss
  have hI11 : I.card = 11 := by dsimp [I]; rw [card_insert_of_notMem hvB, hB10]
  have hWidth : (I ∩ H).card ≤ 6 := by
    have hSub : I ∩ H ⊆ insert v (B ∩ H) := by
      intro x hx
      rcases mem_insert.mp (mem_inter.mp hx).1 with rfl | hxB
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hxB, (mem_inter.mp hx).2⟩)
    have h := card_le_card hSub
    have hc := card_insert_le v (B ∩ H)
    omega
  have hKeep : 5 ≤ bareContacts G (I \ H) u := by
    have hSub : B \ H ⊆ I \ H := by
      intro x hx
      exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    have h := card_le_card (filter_subset_filter (Bare G u) hSub)
    change bareContacts G (B \ H) u ≤ bareContacts G (I \ H) u at h
    omega
  have hTotal : 10 ≤ bareContacts G I u := by
    have h := card_le_card (filter_subset_filter (Bare G u) (subset_insert v B))
    change bareContacts G B u ≤ bareContacts G I u at h
    omega
  exact rank_twelve_no_eleven_six_highs_five_low_ten_total c hH hAlpha hSpokes huH hI hI11
    hWidth hKeep hTotal

open Classical in
/-- Any eleven-set retaining five low and nine total contacts with at most six
highs saturates the marked and raw budgets. -/
theorem rank_twelve_eleven_six_highs_five_low_nine_total_equality
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (hWidth : (I ∩ H).card ≤ 6)
    (hRet : 5 ≤ bareContacts G (I \ H) u) (hTotal : 9 ≤ bareContacts G I u) :
    (I ∩ H).card = 6 ∧ bareContacts G (I \ H) u = 5 ∧ bareContacts G I u = 9 ∧
      (∑ x ∈ I ∩ H, (7 - spokes G H x)) = 2 ∧ effective G I = 74 ∧
      (∑ x ∈ I, bareDegree G x) = 81 := by
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal : OrdinaryLocal G I :=
    retained_contacts_local_of_successor_cap huH hI (k := 2) (by omega)
      (fun J hJ hJsize huJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha
        hSpokes hJ (by omega) huJ)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes huH hI hI11 hRet
  have hUpper := rank_twelve_no_eight_raw_deficit_bound (I := I) c hH hAlpha hSpokes
  rw [hI11] at hUpper
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨huH, huI⟩)
  change effective G I + bareContacts G (I \ H) u + spokeDeficit G H I +
    markedShortage G H I u ≤ 5 * I.card + 2 * H.card + (I ∩ H).card at hBudget
  have hDef : spokeDeficit G H I = (I ∩ H).card + ∑ x ∈ I ∩ H, (7 - spokes G H x) := by
    unfold spokeDeficit
    calc
      _ = ∑ x ∈ I ∩ H, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have h := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hI11, hH, hDef] at hBudget
  have hCenter := single_le_sum (s := univ \ I) (f := fun w => bareContacts G I w - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ w ∈ I, bareDegree G w) = effective G I + _ at hRaw
  omega

open Classical in
/-- The saturated eleven-set has exactly two (10,6) highs and four (9,7)
highs; the statement records both the pointwise classification and the count. -/
theorem rank_twelve_eleven_six_highs_terminal_types
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (hWidth : (I ∩ H).card ≤ 6)
    (hRet : 5 ≤ bareContacts G (I \ H) u) (hTotal : 9 ≤ bareContacts G I u) :
    (∀ x ∈ I ∩ H, (bareDegree G x = 10 ∧ spokes G H x = 6) ∨
      (bareDegree G x = 9 ∧ spokes G H x = 7)) ∧
    ((I ∩ H).filter fun x => spokes G H x = 6).card = 2 := by
  classical
  let S := I ∩ H
  have hEq := rank_twelve_eleven_six_highs_five_low_nine_total_equality
    c hH hAlpha hSpokes huH hI hI11 hWidth hRet hTotal
  have hS6 : S.card = 6 := hEq.1
  have hDelta : (∑ x ∈ S, (7 - spokes G H x)) = 2 := hEq.2.2.2.1
  have hRaw : (∑ x ∈ I, bareDegree G x) = 81 := hEq.2.2.2.2.2
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
  have hEach : ∀ x ∈ S, bareDegree G x ≤ 9 + (7 - spokes G H x) := by
    intro x hx
    exact rank_twelve_no_eight_grade_deficit_bound c hH hAlpha hSpokes (mem_inter.mp hx).2
  have hHigh := sum_le_sum hEach
  have hRhs : (∑ x ∈ S, (9 + (7 - spokes G H x))) = 56 := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, hS6, hDelta]
  have hHighEq : (∑ x ∈ S, bareDegree G x) = 56 := by omega
  have hSumEq : (∑ x ∈ S, bareDegree G x) = ∑ x ∈ S, (9 + (7 - spokes G H x)) := by omega
  have hPoint := (sum_eq_sum_iff_of_le hEach).1 hSumEq
  have hTypes : ∀ x ∈ S, (bareDegree G x = 10 ∧ spokes G H x = 6) ∨
      (bareDegree G x = 9 ∧ spokes G H x = 7) := by
    intro x hx
    have hs := hSpokes x (mem_inter.mp hx).2
    have hb := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes (mem_inter.mp hx).2
    have he := hPoint x hx
    by_cases hb11 : bareDegree G x = 11
    · have h := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes (mem_inter.mp hx).2 hb11
      omega
    · omega
  have hDefEq : (∑ x ∈ S, (7 - spokes G H x)) =
      ∑ x ∈ S, if spokes G H x = 6 then 1 else 0 := by
    apply sum_congr rfl
    intro x hx
    rcases hTypes x hx with ⟨_, h6⟩ | ⟨_, h7⟩
    · simp [h6]
    · simp [h7]
  rw [← sum_filter] at hDefEq
  simp only [sum_const, smul_eq_mul, mul_one] at hDefEq
  change (∀ x ∈ S, (bareDegree G x = 10 ∧ spokes G H x = 6) ∨
    (bareDegree G x = 9 ∧ spokes G H x = 7)) ∧ (S.filter fun x => spokes G H x = 6).card = 2
  exact ⟨hTypes, by omega⟩

open Classical in
/-- A rank-twelve eleven-set cannot retain six low and eight total bare
contacts while using at most five highs. -/
theorem rank_twelve_no_eleven_five_highs_six_low_eight_total
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (hWidth : (I ∩ H).card ≤ 5)
    (hRet : 6 ≤ bareContacts G (I \ H) u) (hTotal : 8 ≤ bareContacts G I u) : False := by
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal : OrdinaryLocal G I := retained_contacts_local_of_successor_cap huH hI (k := 2) (by omega)
    (fun J hJ hJsize huJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha
      hSpokes hJ (by omega) huJ)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨huH, huI⟩)
  change effective G I + bareContacts G (I \ H) u + spokeDeficit G H I +
    markedShortage G H I u ≤ 5 * I.card + 2 * H.card + (I ∩ H).card at hBudget
  have hDef : spokeDeficit G H I = (I ∩ H).card + ∑ x ∈ I ∩ H, (7 - spokes G H x) := by
    unfold spokeDeficit
    calc
      _ = ∑ x ∈ I ∩ H, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have h := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hI11, hH, hDef] at hBudget
  have hDelta : (∑ x ∈ I ∩ H, (7 - spokes G H x)) ≤ 1 := by omega
  have hUpper := rank_twelve_no_eight_raw_deficit_bound (I := I) c hH hAlpha hSpokes
  rw [hI11] at hUpper
  have hEx : 6 ≤ ∑ w ∈ univ \ I, (bareContacts G I w - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun w => bareContacts G I w - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ w ∈ I, bareDegree G w) = effective G I + _ at hRaw
  omega

open Classical in
/-- A local ten-set of width at most three cannot retain seven low and nine
total bare contacts to a high. -/
theorem rank_twelve_no_local_ten_three_highs_seven_low_nine_total
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 3) (hRet : 7 ≤ bareContacts G (I \ H) u)
    (hTotal : 9 ≤ bareContacts G I u) : False := by
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨huH, huI⟩)
  change effective G I + bareContacts G (I \ H) u + spokeDeficit G H I +
    markedShortage G H I u ≤ 5 * I.card + 2 * H.card + (I ∩ H).card at hBudget
  have hDef : spokeDeficit G H I = (I ∩ H).card + ∑ x ∈ I ∩ H, (7 - spokes G H x) := by
    unfold spokeDeficit
    calc
      _ = ∑ x ∈ I ∩ H, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have h := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hI10, hH, hDef] at hBudget
  have hDelta : (∑ x ∈ I ∩ H, (7 - spokes G H x)) ≤ 6 := by omega
  have hUpper := rank_twelve_no_eight_raw_deficit_bound (I := I) c hH hAlpha hSpokes
  rw [hI10] at hUpper
  have hEx : 7 ≤ ∑ w ∈ univ \ I, (bareContacts G I w - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun w => bareContacts G I w - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ w ∈ I, bareDegree G w) = effective G I + _ at hRaw
  omega

open Classical in
/-- Every (9,7) high is pure in the rank-twelve no-eight branch. -/
theorem rank_twelve_nine_seven_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (hu9 : bareDegree G u = 9) (hu7 : spokes G H u = 7) :
    ∀ v, G.Adj u v → Bare G u v := by
  classical
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB9 : B.card = 9 := (bare_row_card u).trans hu9
  have hBWidth : (B ∩ H).card = 2 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hRet : bareContacts G (B \ H) u = 7 := by
    have hEq : bareContacts G (B \ H) u = spokes G H u := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G B u = 9 := by
    change (B.filter (Bare G u)).card = 9
    have hEq : B.filter (Bare G u) = B := by
      apply filter_eq_self.mpr
      intro x hx
      exact (mem_filter.mp hx).2
    rw [hEq, hB9]
  intro v huv
  by_contra hNot
  have hvB : v ∉ B := fun h => hNot (mem_filter.mp h).2
  have hMiss : ∀ x ∈ B, ¬ G.Adj v x := by
    intro x hx hvx
    exact (mem_filter.mp hx).2.2 ⟨v, huv.symm, hvx⟩
  let I := insert v B
  have hI : G.IsIndepSet I := indep_insert_of_misses hB hMiss
  have hI10 : I.card = 10 := by dsimp [I]; rw [card_insert_of_notMem hvB, hB9]
  have hWidth : (I ∩ H).card ≤ 3 := by
    have hSub : I ∩ H ⊆ insert v (B ∩ H) := by
      intro x hx
      rcases mem_insert.mp (mem_inter.mp hx).1 with rfl | hxB
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hxB, (mem_inter.mp hx).2⟩)
    have h := card_le_card hSub
    have hc := card_insert_le v (B ∩ H)
    omega
  have hKeep : 7 ≤ bareContacts G (I \ H) u := by
    have hSub : B \ H ⊆ I \ H := by
      intro x hx
      exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    have h := card_le_card (filter_subset_filter (Bare G u) hSub)
    change bareContacts G (B \ H) u ≤ bareContacts G (I \ H) u at h
    omega
  have hTotal : 9 ≤ bareContacts G I u := by
    have h := card_le_card (filter_subset_filter (Bare G u) (subset_insert v B))
    change bareContacts G B u ≤ bareContacts G I u at h
    omega
  have hLocal : OrdinaryLocal G I := by
    by_contra hNonlocal
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNonlocal
    have hJ11 : J.card = 11 := by rw [hStep.size, hI10]
    have hDrop := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) u hStep
    have hTotalDrop := TwelveHighUpper.low_contacts_drop_at_most_one (H := ∅) u hStep
    simp only [sdiff_empty] at hTotalDrop
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hJWidth := enlargement_chain_high_count (H := H) hChain
    exact rank_twelve_no_eleven_five_highs_six_low_eight_total c hH hAlpha hSpokes huH hJ hJ11
      (by omega) (by omega) (by omega)
  exact rank_twelve_no_local_ten_three_highs_seven_low_nine_total c hH hAlpha hSpokes huH hI hLocal
    hI10 hWidth hKeep hTotal

open Classical in
/-- Every high in the saturated rank-twelve eleven-terminal is pure, and all
outsider excess is concentrated at its omitted center. -/
theorem rank_twelve_eleven_six_highs_terminal_pure_concentrated
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (hWidth : (I ∩ H).card ≤ 6)
    (hRet : 5 ≤ bareContacts G (I \ H) u) (hTotal : 9 ≤ bareContacts G I u) :
    (∀ x ∈ I ∩ H, ∀ y, G.Adj x y → Bare G x y) ∧
    (∑ y ∈ univ \ I, (bareContacts G I y - 2)) = bareContacts G I u - 2 ∧
    (∀ y ∉ I, y ≠ u → bareContacts G I y ≤ 2) := by
  have hTypes := (rank_twelve_eleven_six_highs_terminal_types c hH hAlpha hSpokes huH
    hI hI11 hWidth hRet hTotal).1
  have hEq := rank_twelve_eleven_six_highs_five_low_nine_total_equality c hH hAlpha hSpokes huH
    hI hI11 hWidth hRet hTotal
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hCenter : bareContacts G I u = 9 := hEq.2.2.1
  have hEff : effective G I = 74 := hEq.2.2.2.2.1
  have hSum : (∑ x ∈ I, bareDegree G x) = 81 := hEq.2.2.2.2.2
  have hConc : (∑ y ∈ univ \ I, (bareContacts G I y - 2)) = bareContacts G I u - 2 := by omega
  refine ⟨?_, hConc, ?_⟩
  · intro x hx y hxy
    rcases hTypes x hx with ⟨hx10, hx6⟩ | ⟨hx9, hx7⟩
    · exact rank_twelve_grade_ten_five_spokes_pure c hH hAlpha hSpokes (mem_inter.mp hx).2 hx10 (by omega) y hxy
    · exact rank_twelve_nine_seven_pure c hH hAlpha hSpokes (mem_inter.mp hx).2 hx9 hx7 y hxy
  · intro y hy hyu
    exact bareContacts_le_two_of_concentrated_excess huI hy hyu hConc

#print axioms rank_twelve_eleven_six_highs_terminal_pure_concentrated
#print axioms rank_twelve_nine_seven_pure
#print axioms rank_twelve_no_eleven_five_highs_six_low_eight_total
#print axioms rank_twelve_no_local_ten_three_highs_seven_low_nine_total
#print axioms rank_twelve_eleven_six_highs_terminal_types
#print axioms rank_twelve_eleven_six_highs_five_low_nine_total_equality
#print axioms rank_twelve_no_eleven_six_highs_five_low_ten_total
#print axioms rank_twelve_grade_ten_five_spokes_pure
#print axioms rank_twelve_grade_eleven_three_spokes_pure
end Erdos151.Order67
