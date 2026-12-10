import Order67ThirteenHighThirteenPQ

/-! Initial bare-grade restrictions at thirteen highs and independence eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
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

open Classical in
/-- A maximum eleven-set with at most five highs cannot retain six low spokes. -/
theorem thirteen_high_eleven_no_maximum_six_low_spokes
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 5) (hRet : 6 ≤ bareContacts G (I \ H) u)
    (hTotal : 9 ≤ bareContacts G I u) : False := by
  classical
  let S := I ∩ H
  let Q := S.filter fun v => bareDegree G v = 11
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal := ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨huH, huI⟩)
  change effective G I + bareContacts G (I \ H) u + spokeDeficit G H I +
    markedShortage G H I u ≤ 5 * I.card + 2 * H.card + (I ∩ H).card at hBudget
  rw [hI11, hH] at hBudget
  have hDef : spokeDeficit G H I ≤ (I ∩ H).card + 1 := by omega
  have hEach : ∀ v ∈ S, bareDegree G v + (if v ∈ Q then 1 else 0) ≤ 9 + (8 - spokes G H v) := by
    intro v hv
    have hvH := (mem_inter.mp hv).2
    have hb : bareDegree G v ≤ 11 := (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha)
    have hs := c.spokesCap v hvH
    by_cases hv11 : bareDegree G v = 11
    · have h := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha hvH hv11
      have hvQ : v ∈ Q := mem_filter.mpr ⟨hv, hv11⟩
      simp only [if_pos hvQ]
      omega
    · have hEnv := thirteen_high_eleven_grade_add_spokes_le_seventeen c hH hAlpha hvH
      have hvQ : v ∉ Q := fun h => hv11 (mem_filter.mp h).2
      simp only [if_neg hvQ]
      omega
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hHigh
  have hFilter : S.filter (fun v => v ∈ Q) = Q := by
    ext v
    simp only [Q, mem_filter]
    tauto
  rw [hFilter] at hHigh
  simp only [sum_const, smul_eq_mul, mul_one] at hHigh
  change (∑ v ∈ S, bareDegree G v) + Q.card ≤ S.card * 9 + spokeDeficit G H I at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hPart := sum_sdiff (f := fun v => bareDegree G v) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ v ∈ I \ H, bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hPart
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  have hAll : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hEx : 7 ≤ ∑ v ∈ univ \ I, (bareContacts G I v - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  change effective G I + bareContacts G (I \ H) u + spokeDeficit G H I +
    markedShortage G H I u ≤ 5 * 11 + 2 * 13 + S.card at hBudget
  change S.card ≤ 5 at hWidth
  change spokeDeficit G H I ≤ S.card + 1 at hDef
  rw [hI11] at hCards
  have hQzero : Q.card = 0 := by omega
  have hNo11 : ∀ v ∈ S, bareDegree G v ≤ 10 := by
    intro v hv
    have hb : bareDegree G v ≤ 11 := (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha)
    by_contra! h
    have hv11 : bareDegree G v = 11 := by omega
    have hvQ : v ∈ Q := mem_filter.mpr ⟨hv, hv11⟩
    have hpos := card_pos.mpr ⟨v, hvQ⟩
    omega
  have hHigh10 := sum_le_sum hNo11
  rw [sum_const, smul_eq_mul] at hHigh10
  omega

open Classical in
/-- At rank eleven a bare-degree-ten high has at most six low spokes. -/
theorem thirteen_high_eleven_grade_ten_spokes_le_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (huDegree : bareDegree G u = 10) : spokes G H u ≤ 6 := by
  classical
  by_contra! hToo
  have hu7 : spokes G H u = 7 := by
    have h := thirteen_high_eleven_grade_ten_spokes_le_seven c hH hAlpha huH huDegree
    omega
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB10 : B.card = 10 := (bare_row_card u).trans huDegree
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hBWidth : (B ∩ H).card = 3 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hRet : bareContacts G (B \ H) u = 7 := by
    have hEq : bareContacts G (B \ H) u = spokes G H u := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hCenter : bareContacts G B u = 10 := by
    change (B.filter (Bare G u)).card = 10
    have hEq : B.filter (Bare G u) = B := by
      apply filter_eq_self.mpr
      intro v hv
      exact (mem_filter.mp hv).2
    rw [hEq, hB10]
  have hNonlocal : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hFloor : 63 ≤ effective G B := effective_floor_at_local_ten c.fourFree c.no14 hB hLocal hB10
    have hEx : 8 ≤ ∑ v ∈ univ \ B, (bareContacts G B v - 2) := by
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
  have hTotalDrop := low_contacts_drop_at_most_one (H := ∅) u hStep
  simp only [sdiff_empty] at hTotalDrop
  have hJRet : 6 ≤ bareContacts G (J \ H) u := by omega
  have hJTotal : 9 ≤ bareContacts G J u := by omega
  have hChain : EnlargementChain B J 1 := .step hStep.size hStep.lost (.refl J)
  have hJWidth := enlargement_chain_high_count (H := H) hChain
  exact thirteen_high_eleven_no_maximum_six_low_spokes c hH hAlpha huH hJ hJ11 (by omega) hJRet hJTotal

open Classical in
/-- A ten-set of width at most two retaining eight low spokes is impossible. -/
theorem thirteen_high_eleven_no_ten_eight_low_spokes
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 2) (hRet : 8 ≤ bareContacts G (I \ H) u) : False := by
  classical
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ11 : J.card = 11 := by rw [hStep.size, hI10]
    have hDrop := low_contacts_drop_at_most_one (H := H) u hStep
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hJWidth := enlargement_chain_high_count (H := H) hChain
    exact thirteen_high_eleven_no_maximum_seven_low_spokes c hH hAlpha huH hJ hJ11 (by omega) (by omega)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hAll : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hEx : 6 ≤ ∑ v ∈ univ \ I, (bareContacts G I v - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hHigh := sum_le_sum (s := I ∩ H) (fun v hv =>
    (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha))
  rw [sum_const, smul_eq_mul] at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  have hPart := sum_sdiff (f := fun v => bareDegree G v) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  omega

open Classical in
theorem thirteen_high_eleven_highs_missing_eight_spokes_form_clique
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    {u : Fin 67} (hu : u ∈ H)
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
  exact thirteen_high_eleven_no_ten_eight_low_spokes c hH hAlpha hu hIind hI10 hWidth hRetain

open Classical in
theorem thirteen_high_eleven_bare_high_neighbor_is_sole
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    {u z : Fin 67} (hu : u ∈ H)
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
  have hClique := thirteen_high_eleven_highs_missing_eight_spokes_form_clique c hH hAlpha hu hu8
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

#print axioms thirteen_high_eleven_bare_high_neighbor_is_sole

#print axioms thirteen_high_eleven_highs_missing_eight_spokes_form_clique

#print axioms thirteen_high_eleven_no_ten_eight_low_spokes
#print axioms thirteen_high_eleven_grade_ten_spokes_le_six
#print axioms thirteen_high_eleven_no_maximum_six_low_spokes
#print axioms thirteen_high_eleven_grade_add_spokes_le_seventeen
#print axioms thirteen_high_eleven_grade_eleven_spokes_le_five
#print axioms thirteen_high_eleven_grade_ten_spokes_le_seven
#print axioms thirteen_high_eleven_no_maximum_seven_low_spokes
#print axioms thirteen_high_eleven_grade_eleven_spokes_le_six
end Erdos151.Order67
