import Order67ThirteenHighElevenEightBudget

/-! The isolated-eight packing budget at independence eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage)
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
noncomputable def isolates (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Finset (Fin 67) :=
  H.filter fun v => spokes G H v = 8
noncomputable def sevenDeficit (G : SimpleGraph (Fin 67)) (H I : Finset (Fin 67)) : Nat :=
  ∑ v ∈ I ∩ H, (7 - spokes G H v)
theorem isolates_subset : isolates G H ⊆ H := filter_subset _ _
open Classical in
theorem rank_eleven_isolated_marked_budget (c : ManyHigh.Context G H)
    (hH : H.card = 13)
    (hIso : ∀ v ∈ isolates G H, ∀ w ∈ H, ¬ G.Adj v w) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hu : u ∈ H \ I) :
    effective G I + bareContacts G (I \ H) u + sevenDeficit G H I + 2 * (isolates G H).card ≤
      5 * I.card + 26 + 3 * (I ∩ isolates G H).card +
        (if u ∈ isolates G H then 2 else 0) := by
  let A := isolates G H
  let S := I ∩ H
  let U := (H \ I).erase u
  have hBudget := bare_terminal_remaining_excess_cap hI (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
    (fun v hv => c.spokesCap v (mem_inter.mp hv).2) (floor := effective G I) le_rfl
  change effective G I + bareContacts G (I \ H) u + spokeDeficit G H I + markedShortage G H I u +
    bareRemainingExcess G H I u ≤ 5 * I.card + S.card + 2 * H.card at hBudget
  rw [hH] at hBudget
  have hEach (v : Fin 67) (hv : v ∈ S) :
      (8 - spokes G H v) + (if spokes G H v = 8 then 1 else 0) =
        (7 - spokes G H v) + 1 := by
    have hMax := c.spokesCap v (mem_inter.mp hv).2
    split <;> omega
  have hSelected : S.filter (fun v => spokes G H v = 8) = I ∩ A := by
    ext v
    simp [S, A, isolates, and_assoc]
  have hDeficit := sum_congr rfl hEach
  simp only [sum_add_distrib, ← sum_filter, hSelected, sum_const, smul_eq_mul, mul_one] at hDeficit
  change spokeDeficit G H I + (I ∩ A).card = sevenDeficit G H I + S.card at hDeficit
  have hNone (v : Fin 67) (hv : v ∈ U ∩ A) : bareContacts G S v = 0 := by
    change (S.filter (Bare G v)).card = 0
    rw [card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr fun w hw =>
      hIso v (mem_inter.mp hv).2 w
        (mem_inter.mp (mem_filter.mp hw).1).2 (mem_filter.mp hw).2.1
  have hLoss := sum_le_sum (s := U ∩ A) (f := fun _ => 2)
    (g := fun v => 2 - bareContacts G S v) (fun v hv => by simp [hNone v hv])
  rw [sum_const, smul_eq_mul] at hLoss
  have hCharge := hLoss.trans
    (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => Nat.zero_le _))
  change (U ∩ A).card * 2 ≤ markedShortage G H I u at hCharge
  have hOmitted : U ∩ A = (A \ I).erase u := by
    ext v
    simp only [U, mem_inter, mem_erase, mem_sdiff]
    constructor
    · tauto
    · rintro ⟨hne, hvA, hvI⟩
      exact ⟨⟨hne, isolates_subset hvA, hvI⟩, hvA⟩
  rw [hOmitted] at hCharge
  have hPart := card_sdiff_add_card_inter A I
  rw [inter_comm A I] at hPart
  change effective G I + bareContacts G (I \ H) u + sevenDeficit G H I + 2 * A.card ≤
    5 * I.card + 26 + 3 * (I ∩ A).card + (if u ∈ A then 2 else 0)
  by_cases huA : u ∈ A
  · have hErase := card_erase_add_one (show u ∈ A \ I from mem_sdiff.mpr ⟨huA, (mem_sdiff.mp hu).2⟩)
    rw [if_pos huA]
    omega
  · have hNot : u ∉ A \ I := fun h => huA (mem_sdiff.mp h).1
    rw [erase_eq_of_notMem hNot] at hCharge
    rw [if_neg huA]
    omega

open Classical in
theorem rank_eleven_six_eights_isolated_marked_budget (c : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : 6 ≤ (isolates G H).card) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hu : u ∈ H \ I) :
    effective G I + bareContacts G (I \ H) u + sevenDeficit G H I + 2 * (isolates G H).card ≤
      5 * I.card + 26 + 3 * (I ∩ isolates G H).card +
        (if u ∈ isolates G H then 2 else 0) :=
  rank_eleven_isolated_marked_budget c hH
    (fun v hv w hw => rank_eleven_six_eights_ordinary_high_isolation c hH hAlpha
      (mem_filter.mp hv).1 (mem_filter.mp hv).2 hw hMany) hI hu

open Classical in
/-- Six isolated eight-spoke highs exclude bare degree eleven. -/
theorem rank_eleven_six_eights_no_bare_degree_eleven
    {u : Fin 67} (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : 6 ≤ (isolates G H).card) (huH : u ∈ H) (huDegree : bareDegree G u = 11) : False := by
  classical
  let B := ManyHigh.bareRow G u
  have hB : G.IsIndepSet B := TwelveHighUpper.bare_row_independent u
  have hB11 : B.card = 11 := (TwelveHighUpper.bare_row_card u).trans huDegree
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have huNot : u ∉ isolates G H := by
    intro hu
    have h := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha huH huDegree
    have hu8 := (mem_filter.mp hu).2
    omega
  have hNoSelected : B ∩ isolates G H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hvU := (mem_inter.mp hv).2
    have huv := (mem_filter.mp (mem_inter.mp hv).1).2
    exact rank_eleven_six_eights_ordinary_high_isolation c hH hAlpha
      (mem_filter.mp hvU).1 (mem_filter.mp hvU).2 huH hMany huv.1.symm
  have hLocal := ordinary_local_of_maximum_independent hB (hB11.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G B := effective_floor_at_local_eleven c.fourFree c.no14 hB hLocal hB11
  have hBudget := rank_eleven_six_eights_isolated_marked_budget c hH hAlpha hMany hB
    (mem_sdiff.mpr ⟨huH, huB⟩)
  rw [hB11, hNoSelected, card_empty, if_neg huNot] at hBudget
  omega

open Classical in
/-- Six isolated eight-spoke highs also exclude bare degree ten. -/
theorem rank_eleven_six_eights_no_bare_degree_ten
    {u : Fin 67} (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : 6 ≤ (isolates G H).card) (huH : u ∈ H) (huDegree : bareDegree G u = 10) : False := by
  classical
  let B := ManyHigh.bareRow G u
  let U := isolates G H
  have hB : G.IsIndepSet B := TwelveHighUpper.bare_row_independent u
  have hB10 : B.card = 10 := (TwelveHighUpper.bare_row_card u).trans huDegree
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have huNot : u ∉ U := by
    intro hu
    have h := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha huH huDegree
    have hu8 := (mem_filter.mp hu).2
    omega
  have hNoSelected : B ∩ U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hvU := (mem_inter.mp hv).2
    have huv := (mem_filter.mp (mem_inter.mp hv).1).2
    exact rank_eleven_six_eights_ordinary_high_isolation c hH hAlpha
      (mem_filter.mp hvU).1 (mem_filter.mp hvU).2 huH hMany huv.1.symm
  have hUsub : U ⊆ H := filter_subset _ _
  have huHU : u ∈ H \ U := mem_sdiff.mpr ⟨huH, huNot⟩
  have hSub : B ∩ H ⊆ (H \ U).erase u := by
    intro v hv
    have hvH := (mem_inter.mp hv).2
    have hvB := (mem_inter.mp hv).1
    have hvU : v ∉ U := fun h => by
      have : v ∈ B ∩ U := mem_inter.mpr ⟨hvB, h⟩
      rw [hNoSelected] at this
      simpa using this
    have hvu : v ≠ u := (mem_filter.mp hvB).2.1.ne.symm
    exact mem_erase.mpr ⟨hvu, mem_sdiff.mpr ⟨hvH, hvU⟩⟩
  have hCount := card_le_card hSub
  have hPart := card_sdiff_add_card_inter H U
  rw [inter_eq_right.mpr hUsub, hH] at hPart
  have hErase := card_erase_add_one huHU
  have hWidth : (B ∩ H).card ≤ 6 := by change 6 ≤ U.card at hMany; omega
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
  change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hSpokesU : 4 ≤ spokes G H u := by omega
  have hRet : bareContacts G (B \ H) u = spokes G H u := by
    unfold bareContacts spokes ElevenHighThirteen.lows
    congr 1
    ext x
    simp only [B, ManyHigh.bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  have hNonlocal : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hFloor : 63 ≤ effective G B := effective_floor_at_local_ten c.fourFree c.no14 hB hLocal hB10
    have hBudget := rank_eleven_six_eights_isolated_marked_budget c hH hAlpha hMany hB
      (mem_sdiff.mpr ⟨huH, huB⟩)
    change _ ∩ U = ∅ at hNoSelected
    rw [hB10, hNoSelected, card_empty, if_neg huNot, hRet] at hBudget
    change 6 ≤ (isolates G H).card at hMany
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hB hNonlocal
  have hJ11 : J.card = 11 := by rw [hStep.size, hB10]
  have hDrop := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) u hStep
  have hRetJ : 3 ≤ bareContacts G (J \ H) u := by omega
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hChain : EnlargementChain B J 1 := .step hStep.size hStep.lost (.refl J)
  have hCountJ := enlargement_chain_high_count (H := U) hChain
  rw [hNoSelected, card_empty, empty_sdiff, card_empty, zero_add] at hCountJ
  have hLocalJ := ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)
  have hFloorJ : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocalJ hJ11
  have hBudgetJ := rank_eleven_six_eights_isolated_marked_budget c hH hAlpha hMany hJ
    (mem_sdiff.mpr ⟨huH, huJ⟩)
  rw [hJ11, if_neg huNot] at hBudgetJ
  change (J ∩ isolates G H).card ≤ 2 at hCountJ
  change 6 ≤ (isolates G H).card at hMany
  omega

open Classical in
/-- At least six eight-spoke highs force global bare degree at most nine. -/
theorem rank_eleven_six_eights_bare_degree_le_nine
    {v : Fin 67} (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : 6 ≤ (isolates G H).card) : bareDegree G v ≤ 9 := by
  by_cases hvH : v ∈ H
  · have hb := (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha)
    by_cases h11 : bareDegree G v = 11
    · exact (rank_eleven_six_eights_no_bare_degree_eleven c hH hAlpha hMany hvH h11).elim
    · by_cases h10 : bareDegree G v = 10
      · exact (rank_eleven_six_eights_no_bare_degree_ten c hH hAlpha hMany hvH h10).elim
      · omega
  · have h := c.lowGrade v hvH
    omega

open Classical in
/-- Each isolated eight-spoke high has bare degree exactly eight. -/
theorem rank_eleven_six_eights_grade_eight
    {v : Fin 67} (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : 6 ≤ (isolates G H).card) (hv : v ∈ isolates G H) : bareDegree G v = 8 := by
  have hvH := (mem_filter.mp hv).1
  have hv8 := (mem_filter.mp hv).2
  have hZero : bareContacts G H v = 0 := by
    unfold bareContacts
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact rank_eleven_six_eights_ordinary_high_isolation c hH hAlpha hvH hv8
      (mem_filter.mp hw).1 hMany (mem_filter.mp hw).2.1
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) v).1
  have hCut2 := (ManyHigh.bare_row_cut (G := G) (H := H) v).2
  change (ManyHigh.bareRow G v ∩ H).card + spokes G H v = bareDegree G v at hCut
  change (ManyHigh.bareRow G v ∩ H).card = bareContacts G H v at hCut2
  omega

open Classical in
/-- Raw sum with the exact one-unit discount at each selected isolate. -/
theorem rank_eleven_six_eights_raw_discount
    {I : Finset (Fin 67)} (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : 6 ≤ (isolates G H).card) :
    (∑ v ∈ I, bareDegree G v) + (I ∩ isolates G H).card ≤ 5 * I.card + 4 * (I ∩ H).card := by
  classical
  let S := I ∩ H
  let U := isolates G H
  have hEach : ∀ v ∈ S, bareDegree G v + (if v ∈ U then 1 else 0) ≤ 9 := by
    intro v hv
    by_cases hvU : v ∈ U
    · have h := rank_eleven_six_eights_grade_eight c hH hAlpha hMany hvU
      simp [hvU, h]
    · have h := rank_eleven_six_eights_bare_degree_le_nine (v := v) c hH hAlpha hMany
      simpa [hvU] using h
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hHigh
  have hFilter : S.filter (fun v => v ∈ U) = I ∩ U := by
    ext v
    simp only [S, U, isolates, mem_filter, mem_inter]
    tauto
  rw [hFilter] at hHigh
  simp only [sum_const, smul_eq_mul, mul_one] at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hPart := sum_sdiff (f := fun v => bareDegree G v) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ v ∈ I \ H, bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hPart
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  change (∑ v ∈ I, bareDegree G v) + (I ∩ U).card ≤ 5 * I.card + 4 * S.card
  omega

open Classical in
/-- Six isolates exclude a maximum eleven-set retaining five spokes with at most six highs. -/
theorem rank_eleven_six_eights_no_max_six_highs_five_retained
    {I : Finset (Fin 67)} {u : Fin 67} (c : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 11) (hMany : 6 ≤ (isolates G H).card)
    (huU : u ∈ isolates G H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 6) (hRet : 5 ≤ bareContacts G (I \ H) u) : False := by
  have huH := (mem_filter.mp huU).1
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal := ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hBudget := rank_eleven_six_eights_isolated_marked_budget c hH hAlpha hMany hI (mem_sdiff.mpr ⟨huH, huI⟩)
  rw [hI11, if_pos huU] at hBudget
  have hUpper := rank_eleven_six_eights_raw_discount (I := I) c hH hAlpha hMany
  rw [hI11] at hUpper
  have hAll : bareContacts G (I \ H) u ≤ bareContacts G I u := card_le_card (filter_subset_filter _ sdiff_subset)
  have hEx : 3 ≤ ∑ v ∈ univ \ I, (bareContacts G I v - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  omega

open Classical in
/-- Six isolates exclude a ten-set retaining six spokes with at most four highs. -/
theorem rank_eleven_six_eights_no_ten_four_highs_six_retained
    {I : Finset (Fin 67)} {u : Fin 67} (c : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 11) (hMany : 6 ≤ (isolates G H).card)
    (huU : u ∈ isolates G H) (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (hRet : 6 ≤ bareContacts G (I \ H) u) : False := by
  have huH := (mem_filter.mp huU).1
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ11 : J.card = 11 := by rw [hStep.size, hI10]
    have hDrop := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) u hStep
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hJWidth := enlargement_chain_high_count (H := H) hChain
    exact rank_eleven_six_eights_no_max_six_highs_five_retained c hH hAlpha hMany huU hJ hJ11
      (by omega) (by omega)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hUpper := rank_eleven_six_eights_raw_discount (I := I) c hH hAlpha hMany
  rw [hI10] at hUpper
  have hAll : bareContacts G (I \ H) u ≤ bareContacts G I u := card_le_card (filter_subset_filter _ sdiff_subset)
  have hEx : 4 ≤ ∑ v ∈ univ \ I, (bareContacts G I v - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  omega

open Classical in
/-- Six isolates exclude a nine-set retaining seven spokes with at most two highs. -/
theorem rank_eleven_six_eights_no_nine_two_highs_seven_retained
    {I : Finset (Fin 67)} {u : Fin 67} (c : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 11) (hMany : 6 ≤ (isolates G H).card)
    (huU : u ∈ isolates G H) (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hWidth : (I ∩ H).card ≤ 2) (hRet : 7 ≤ bareContacts G (I \ H) u) : False := by
  have huH := (mem_filter.mp huU).1
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ10 : J.card = 10 := by rw [hStep.size, hI9]
    have hDrop := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) u hStep
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hJWidth := enlargement_chain_high_count (H := H) hChain
    exact rank_eleven_six_eights_no_ten_four_highs_six_retained c hH hAlpha hMany huU hJ hJ10
      (by omega) (by omega)
  have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
  have hUpper := rank_eleven_six_eights_raw_discount (I := I) c hH hAlpha hMany
  rw [hI9] at hUpper
  have hAll : bareContacts G (I \ H) u ≤ bareContacts G I u := card_le_card (filter_subset_filter _ sdiff_subset)
  have hEx : 5 ≤ ∑ v ∈ univ \ I, (bareContacts G I v - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  omega

#print axioms rank_eleven_six_eights_raw_discount
#print axioms rank_eleven_six_eights_no_max_six_highs_five_retained
#print axioms rank_eleven_six_eights_no_ten_four_highs_six_retained
#print axioms rank_eleven_six_eights_no_nine_two_highs_seven_retained
#print axioms rank_eleven_six_eights_bare_degree_le_nine
#print axioms rank_eleven_six_eights_grade_eight
#print axioms rank_eleven_six_eights_no_bare_degree_ten
#print axioms rank_eleven_six_eights_no_bare_degree_eleven
#print axioms rank_eleven_six_eights_isolated_marked_budget
end Erdos151.Order67
