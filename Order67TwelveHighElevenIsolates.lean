import Order67TwelveHighElevenInitial
import Order67ElevenHighTenSixBranch

/-! The eight-spoke highs are pure isolates at independence eleven. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective step_high_bound
  low_bare_contacts_after_enlargement center_omitted_of_positive_low_bare_contacts
  bare_grade_spoke_split)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.no_eleven_width_five_retaining_six (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hu : u ∈ H \ I) (hWidth : (I ∩ H).card ≤ 5)
    (hKeep : 6 ≤ bareContacts G (I \ H) u) : False := by
  let S := I ∩ H
  let P := S.filter fun v => bareDegree G v = 9 ∧ spokes G H v = 8
  have hLocal := ordinary_local_of_maximum_independent hI (hI11.trans c.eleven.symm)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hRaw := centered_excess hI (mem_sdiff.mp hu).2
  have hKeepAll : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  have hOmit := card_sdiff_add_card_inter H I
  rw [inter_comm H I, c.twelve] at hOmit
  change (H \ I).card + S.card = 12 at hOmit
  change S.card ≤ 5 at hWidth
  have hCap := c.raw_cap I
  change _ ≤ 5 * (I \ H).card + 11 * S.card at hCap
  have hUniform := c.combined_marked_budget hI hu (s := 17) (fun v hv => by
    have hBound := c.grade_spoke_bound_except_eight_nine (mem_inter.mp hv).2
    split at hBound <;> omega)
  change 2 * effective G I + bareContacts G (I \ H) u + (bareContacts G I u - 2) ≤
    10 * (I \ H).card + 17 * S.card + 2 * (H \ I).card at hUniform
  have hS5 : S.card = 5 := by omega
  have hLow := sum_le_sum (s := I \ H) (g := fun _ => 5)
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [show I \ S = I \ H from sdiff_inter_self_left I H] at hSplit
  have hEach (v : Fin 67) (_ : v ∈ S) :
      bareDegree G v + (if bareDegree G v = 9 ∧ spokes G H v = 8 then 2 else 0) ≤ 11 := by
    have hMax := (bare_degree_le_independence_number G v).trans_eq c.eleven
    split
    · rename_i hv
      simp [hv.1]
    · omega
  have hB := sum_le_sum (s := S) hEach
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hB
  change (∑ v ∈ S, bareDegree G v) + P.card * 2 ≤ S.card * 11 at hB
  have hP3 : P.card ≤ 3 := by omega
  have hSupply := sum_le_sum (s := S) fun v hv =>
    c.grade_spoke_bound_except_eight_nine (mem_inter.mp hv).2
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hSupply
  have hSupply83 : (∑ v ∈ S, (bareDegree G v + spokes G H v)) ≤ 83 := by
    simp only [sum_add_distrib]
    change _ ≤ S.card * 16 + P.card at hSupply
    omega
  have hBoth := c.combined_marked_budget_of_sum hI hu hSupply83
  omega

open Classical in
private theorem Context.no_ten_width_three_retaining_seven (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hu : u ∈ H) (hWidth : (I ∩ H).card ≤ 3)
    (hKeep : 7 ≤ bareContacts G (I \ H) u) : False := by
  have huI := center_omitted_of_positive_low_bare_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hSize := hStep.size
    have hJWidth := step_high_bound (H := H) hStep
    have hJKeep := low_bare_contacts_after_enlargement (H := H) u hStep
    have huJ := center_omitted_of_positive_low_bare_contacts hJ
      (by omega : 0 < bareContacts G (J \ H) u)
    exact c.no_eleven_width_five_retaining_six hJ (by omega)
      (mem_sdiff.mpr ⟨hu, huJ⟩) (by omega) (by omega)
  let S := I ∩ H
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hRaw := centered_excess hI huI
  have hKeepAll : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  change S.card ≤ 3 at hWidth
  have hRawCap := c.raw_cap I
  change _ ≤ 5 * (I \ H).card + 11 * S.card at hRawCap
  have hS3 : S.card = 3 := by omega
  have hLow := sum_le_sum (s := I \ H) (g := fun _ => 5)
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [show I \ S = I \ H from sdiff_inter_self_left I H] at hSplit
  have hAll11 (v : Fin 67) (hv : v ∈ S) : bareDegree G v = 11 := by
    have hGrade := (bare_degree_le_independence_number G v).trans_eq c.eleven
    by_contra hNot
    have hOther := sum_le_sum (s := S.erase v) (g := fun _ => 11) (fun w _ =>
      (bare_degree_le_independence_number G w).trans_eq c.eleven)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hS3] at hOther
    have hSplit := sum_erase_add S (bareDegree G) hv
    omega
  have hBoth := c.combined_marked_budget hI (mem_sdiff.mpr ⟨hu, huI⟩) (s := 16)
    (fun v hv => by
      have hb := hAll11 v hv
      have hc := c.grade_eleven_spokes_le_five (mem_inter.mp hv).2 hb
      omega)
  change 2 * effective G I + bareContacts G (I \ H) u + (bareContacts G I u - 2) ≤
    10 * (I \ H).card + 16 * S.card + 2 * (H \ I).card at hBoth
  have hOmit := card_sdiff_add_card_inter H I
  rw [inter_comm H I, c.twelve] at hOmit
  change (H \ I).card + S.card = 12 at hOmit
  omega

open Classical in
private theorem Context.no_nine_width_one_retaining_eight (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hu : u ∈ H) (hWidth : (I ∩ H).card ≤ 1)
    (hKeep : 8 ≤ bareContacts G (I \ H) u) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hSize := hStep.size
    have hJWidth := step_high_bound (H := H) hStep
    have hJKeep := low_bare_contacts_after_enlargement (H := H) u hStep
    exact c.no_ten_width_three_retaining_seven hJ (by omega) hu (by omega) (by omega)
  have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCap := c.raw_cap I
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
/-- Every ordinary neighbor of an eight-spoke high is one of its bare lows. -/
theorem Context.eight_spoke_neighbors_are_bare_lows (c : Context G H)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    {x : Fin 67} (hx : G.Adj u x) : x ∉ H ∧ Bare G u x := by
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := hu8
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  have hCL : C ⊆ lows H := filter_subset _ _
  have hxC : x ∈ C := by
    by_contra hNot
    let I := insert x C
    have hI : G.IsIndepSet I := indep_insert_of_misses hC (fun v hv hEdge =>
      (hOld v hv).2 ⟨x, hx.symm, hEdge⟩)
    have hI9 : I.card = 9 := by change (insert x C).card = 9; rw [card_insert_of_notMem hNot, hC8]
    have hSub : I ∩ H ⊆ {x} := by
      intro v hv
      obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
      exact mem_singleton.mpr ((mem_insert.mp hvI).resolve_right
        (fun hvC => (mem_sdiff.mp (hCL hvC)).2 hvH))
    have hWidth : (I ∩ H).card ≤ 1 := by simpa using card_le_card hSub
    have hKeep : 8 ≤ bareContacts G (I \ H) u := by
      rw [← hC8]
      exact card_le_card (show C ⊆ (I \ H).filter (Bare G u) from fun v hv =>
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hv, (mem_sdiff.mp (hCL hv)).2⟩, hOld v hv⟩)
    exact c.no_nine_width_one_retaining_eight hI hI9 hu hWidth hKeep
  exact ⟨(mem_sdiff.mp (hCL hxC)).2, hOld x hxC⟩

#print axioms Context.no_eleven_width_five_retaining_six
#print axioms Context.eight_spoke_neighbors_are_bare_lows

end Erdos151.Order67.TwelveHighEleven
