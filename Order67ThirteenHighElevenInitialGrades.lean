import Order67ThirteenHighThirteenPQ

/-! Initial bare-grade restrictions at thirteen highs and independence eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one omitted_of_positive_low_contacts)

open Classical in
/-- At independence eleven an eleven-grade high has at most six low spokes. -/
theorem thirteen_high_eleven_grade_eleven_spokes_le_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (huDegree : bareDegree G u = 11) : spokes G H u ≤ 6 := by
  classical
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB11 : B.card = 11 := (bare_row_card u).trans huDegree
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hLocal := ordinary_local_of_maximum_independent hB (hB11.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G B := effective_floor_at_local_eleven c.fourFree c.no14 hB hLocal hB11
  have hCenter : bareContacts G B u = 11 := by
    change (B.filter (Bare G u)).card = 11
    have hEq : B.filter (Bare G u) = B := by
      apply filter_eq_self.mpr
      intro v hv
      exact (mem_filter.mp hv).2
    rw [hEq, hB11]
  have hEx : 9 ≤ ∑ v ∈ univ \ B, (bareContacts G B v - 2) := by
    have h := single_le_sum (s := univ \ B) (f := fun v => bareContacts G B v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huB⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ v ∈ B, bareDegree G v) = effective G B + _ at hRaw
  have hGrade : ∀ v ∈ B ∩ H, bareDegree G v ≤ 11 := by
    intro v hv
    exact (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha)
  have hHigh := sum_le_sum hGrade
  rw [sum_const, smul_eq_mul] at hHigh
  have hLow := sum_le_sum (s := B \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hPart := sum_sdiff (f := fun v => bareDegree G v) (show B ∩ H ⊆ B from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  have hCards := card_sdiff_add_card_inter B H
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
  omega

open Classical in
/-- A maximum eleven-set with at most four highs cannot retain seven low spokes. -/
theorem thirteen_high_eleven_no_maximum_seven_low_spokes
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 4) (hRet : 7 ≤ bareContacts G (I \ H) u) : False := by
  classical
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal := ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨huH, huI⟩)
  change effective G I + bareContacts G (I \ H) u + spokeDeficit G H I +
    markedShortage G H I u ≤ 5 * I.card + 2 * H.card + (I ∩ H).card at hBudget
  rw [hI11, hH] at hBudget
  have hDef : spokeDeficit G H I ≤ (I ∩ H).card := by omega
  have hEach : ∀ v ∈ I ∩ H, 2 * bareDegree G v ≤ 20 + (8 - spokes G H v) := by
    intro v hv
    have hvH := (mem_inter.mp hv).2
    have hb : bareDegree G v ≤ 11 := (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha)
    have hs := c.spokesCap v hvH
    by_cases hv : bareDegree G v = 11
    · have hc := thirteen_high_eleven_grade_eleven_spokes_le_six c hAlpha hvH hv
      omega
    · omega
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hHigh
  change 2 * (∑ v ∈ I ∩ H, bareDegree G v) ≤
    (I ∩ H).card * 20 + spokeDeficit G H I at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hPart := sum_sdiff (f := fun v => bareDegree G v) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  have hCards := card_sdiff_add_card_inter I H
  have hAll : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hEx : 5 ≤ ∑ v ∈ univ \ I, (bareContacts G I v - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  omega

open Classical in
/-- At rank eleven a bare-degree-ten high has at most seven low spokes. -/
theorem thirteen_high_eleven_grade_ten_spokes_le_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (huDegree : bareDegree G u = 10) : spokes G H u ≤ 7 := by
  classical
  by_contra! hToo
  have hu8 : spokes G H u = 8 := by have h := c.spokesCap u huH; omega
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB10 : B.card = 10 := (bare_row_card u).trans huDegree
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hBWidth : (B ∩ H).card = 2 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hRet : bareContacts G (B \ H) u = 8 := by
    have hEq : bareContacts G (B \ H) u = spokes G H u := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hNonlocal : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hFloor : 63 ≤ effective G B := effective_floor_at_local_ten c.fourFree c.no14 hB hLocal hB10
    have hAll : 8 ≤ bareContacts G B u := by
      have h := card_le_card (filter_subset_filter (Bare G u) (sdiff_subset : B \ H ⊆ B))
      change bareContacts G (B \ H) u ≤ bareContacts G B u at h
      omega
    have hEx : 6 ≤ ∑ v ∈ univ \ B, (bareContacts G B v - 2) := by
      have h := single_le_sum (s := univ \ B) (f := fun v => bareContacts G B v - 2)
        (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huB⟩)
      omega
    have hRaw := bareDegree_sum_eq_effective_add_excess hB
    change (∑ v ∈ B, bareDegree G v) = effective G B + _ at hRaw
    have hHigh := sum_le_sum (s := B ∩ H) (fun v hv =>
      (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha))
    rw [sum_const, smul_eq_mul, hBWidth] at hHigh
    have hLow := sum_le_sum (s := B \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
    rw [sum_const, smul_eq_mul] at hLow
    have hCards := card_sdiff_add_card_inter B H
    have hPart := sum_sdiff (f := fun v => bareDegree G v) (show B ∩ H ⊆ B from inter_subset_left)
    rw [sdiff_inter_self_left] at hPart
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hB hNonlocal
  have hJ11 : J.card = 11 := by rw [hStep.size, hB10]
  have hDrop := low_contacts_drop_at_most_one (H := H) u hStep
  have hJRet : 7 ≤ bareContacts G (J \ H) u := by omega
  have hChain : EnlargementChain B J 1 := .step hStep.size hStep.lost (.refl J)
  have hJWidth := enlargement_chain_high_count (H := H) hChain
  exact thirteen_high_eleven_no_maximum_seven_low_spokes c hH hAlpha huH hJ hJ11 (by omega) hJRet

open Classical in
/-- The rank-eleven grade/spoke envelope after excluding (11,7+) and (10,8). -/
theorem thirteen_high_eleven_grade_add_spokes_le_seventeen
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) : bareDegree G u + spokes G H u ≤ 17 := by
  have hb := (bare_degree_le_independence_number G u).trans (le_of_eq hAlpha)
  have hs := c.spokesCap u huH
  by_cases hb11 : bareDegree G u = 11
  · have h := thirteen_high_eleven_grade_eleven_spokes_le_six c hAlpha huH hb11
    omega
  · by_cases hb10 : bareDegree G u = 10
    · have h := thirteen_high_eleven_grade_ten_spokes_le_seven c hH hAlpha huH hb10
      omega
    · omega

open Classical in
/-- At rank eleven, a high of bare degree eleven has at most five low spokes. -/
theorem thirteen_high_eleven_grade_eleven_spokes_le_five
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (huDegree : bareDegree G u = 11) : spokes G H u ≤ 5 := by
  classical
  by_contra! hLarge
  have hu6 : spokes G H u = 6 := by
    have h := thirteen_high_eleven_grade_eleven_spokes_le_six c hAlpha huH huDegree
    omega
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB11 : B.card = 11 := (bare_row_card u).trans huDegree
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hLocal := ordinary_local_of_maximum_independent hB (hB11.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G B := effective_floor_at_local_eleven c.fourFree c.no14 hB hLocal hB11
  have hWidth : (B ∩ H).card = 5 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hRet : bareContacts G (B \ H) u = 6 := by
    have hEq : bareContacts G (B \ H) u = spokes G H u := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hBudget := c.marked_budget hB (mem_sdiff.mpr ⟨huH, huB⟩)
  change effective G B + bareContacts G (B \ H) u + spokeDeficit G H B +
    markedShortage G H B u ≤ 5 * B.card + 2 * H.card + (B ∩ H).card at hBudget
  rw [hB11, hH, hWidth, hRet] at hBudget
  have hDelta : spokeDeficit G H B ≤ 6 := by omega
  have hEach : ∀ v ∈ B ∩ H, bareDegree G v ≤ 9 + (8 - spokes G H v) := by
    intro v hv
    have h := thirteen_high_eleven_grade_add_spokes_le_seventeen c hH hAlpha (mem_inter.mp hv).2
    have hs := c.spokesCap v (mem_inter.mp hv).2
    omega
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, hWidth] at hHigh
  change (∑ v ∈ B ∩ H, bareDegree G v) ≤ 5 * 9 + spokeDeficit G H B at hHigh
  have hLow := sum_le_sum (s := B \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter B H
  have hPart := sum_sdiff (f := fun v => bareDegree G v) (show B ∩ H ⊆ B from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  have hCenter : bareContacts G B u = 11 := by
    change (B.filter (Bare G u)).card = 11
    have hEq : B.filter (Bare G u) = B := by
      apply filter_eq_self.mpr
      intro v hv
      exact (mem_filter.mp hv).2
    rw [hEq, hB11]
  have hEx : 9 ≤ ∑ v ∈ univ \ B, (bareContacts G B v - 2) := by
    have h := single_le_sum (s := univ \ B) (f := fun v => bareContacts G B v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huB⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ v ∈ B, bareDegree G v) = effective G B + _ at hRaw
  omega

#print axioms thirteen_high_eleven_grade_add_spokes_le_seventeen
#print axioms thirteen_high_eleven_grade_eleven_spokes_le_five
#print axioms thirteen_high_eleven_grade_ten_spokes_le_seven
#print axioms thirteen_high_eleven_no_maximum_seven_low_spokes
#print axioms thirteen_high_eleven_grade_eleven_spokes_le_six
end Erdos151.Order67
