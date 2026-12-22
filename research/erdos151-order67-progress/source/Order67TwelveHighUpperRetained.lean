import Order67TwelveHighUpperRefinedBudget

/-! Retained twelve-rows in the branch with at least six eight-spoke highs. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective step_high_bound)
open ManyHigh (bareRow spokeDeficit markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

structure RetainedTwelve (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67))
    (u v : Fin 67) (I : Finset (Fin 67)) : Prop where
  independent : G.IsIndepSet I
  localRow : OrdinaryLocal G I
  size : I.card = 12
  width : (I ∩ H).card = 7
  retain : bareContacts G (I \ H) u = 5
  deficit : spokeDeficit G H I ≤ 2
  includes : v ∈ I

open Classical in
theorem Context.twelve_width_seven_retaining_five (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H) (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card ≤ 7) (hQ : 5 ≤ bareContacts G (I \ H) u) :
    OrdinaryLocal G I ∧ (I ∩ H).card = 7 ∧ spokeDeficit G H I + markedShortage G H I u ≤ 2 := by
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨M, hM, hIM⟩ := exists_ordinary_enlargement_step hI hNot
    have hM13 : M.card = 13 := hIM.size.trans (by rw [hI12])
    have hMWidth := step_high_bound (H := H) hIM
    have hMKeep := low_contacts_drop_at_most_one (H := H) u hIM
    have huM := omitted_of_positive_low_contacts hM (by omega : 0 < bareContacts G (M \ H) u)
    have hFloor : 95 ≤ effective G M := effective_floor_at_independent_thirteen c.many.no14 hM hM13
    have hMark := c.marked_budget hM (mem_sdiff.mpr ⟨hu, huM⟩)
    omega
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI hLocal hI12
  have hMark := c.marked_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
  have hRaw := effective_add_center_excess_le_raw (H := H) hI huI
  have hCap := c.raw_improved_deficit_budget I
  exact ⟨hLocal, by omega, by omega⟩

open Classical in
theorem Context.retained_twelve_from_missing_high (c : Context G H)
    (hSix : 6 ≤ (eightSpokeHighs G H).card) {u v : Fin 67} (hu : u ∈ H) (hv : v ∈ H)
    (hu8 : spokes G H u = 8) (hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x) :
    ∃ I, RetainedTwelve G H u v I := by
  let C := (lows H).filter (Bare G u)
  let A := insert v C
  have hC8 : C.card = 8 := hu8
  have hCL : C ⊆ lows H := filter_subset _ _
  have hvC : v ∉ C := fun hx => (mem_sdiff.mp (hCL hx)).2 hv
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hA : G.IsIndepSet A := indep_insert_of_misses hC hMiss
  have hA9 : A.card = 9 := by rw [show A = insert v C from rfl, card_insert_of_notMem hvC, hC8]
  have hAHigh : A ∩ H = {v} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxA, hxH⟩ := mem_inter.mp hx
      exact mem_singleton.mpr ((mem_insert.mp hxA).resolve_right (fun h => (mem_sdiff.mp (hCL h)).2 hxH))
    · intro hx
      obtain rfl := mem_singleton.mp hx
      exact mem_inter.mpr ⟨mem_insert_self _ _, hv⟩
  have hAWidth : (A ∩ H).card = 1 := by simp [hAHigh]
  have hAKeep : 8 ≤ bareContacts G (A \ H) u := by
    rw [← hC8]
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hx, (mem_sdiff.mp (hCL hx)).2⟩,
      (mem_filter.mp hx).2⟩
  have hANo : ¬ OrdinaryLocal G A := by
    intro hLocal
    have huA := omitted_of_positive_low_contacts hA (by omega : 0 < bareContacts G (A \ H) u)
    have hFloor : 52 ≤ effective G A :=
      effective_floor_at_local_nine c.many.fourFree c.many.no14 hA hLocal hA9
    have hRaw := effective_add_center_excess_le_raw (H := H) hA huA
    have hCap := independent_bare_sum_high_low_cap c.many.lowGrade (I := A) (r := 13)
      (fun w _ => (bare_degree_le_independence_number G w).trans c.alpha)
    have hPart := card_sdiff_add_card_inter A H
    omega
  obtain ⟨J, hJ, hAJ⟩ := exists_ordinary_enlargement_step hA hANo
  have hJ10 : J.card = 10 := hAJ.size.trans (by rw [hA9])
  have hJWidth := step_high_bound (H := H) hAJ
  have hJKeep := low_contacts_drop_at_most_one (H := H) u hAJ
  have hJNo : ¬ OrdinaryLocal G J := fun hLocal =>
    c.no_local_ten_width_three_retaining_seven hSix hu hJ hJ10 hLocal (by omega) (by omega)
  obtain ⟨K, hK, hJK⟩ := exists_ordinary_enlargement_step hJ hJNo
  have hK11 : K.card = 11 := hJK.size.trans (by rw [hJ10])
  have hKWidth := step_high_bound (H := H) hJK
  have hKKeep := low_contacts_drop_at_most_one (H := H) u hJK
  have hKNo : ¬ OrdinaryLocal G K := fun hLocal =>
    c.no_local_eleven_width_five_retaining_six hSix hu hK hK11 hLocal (by omega) (by omega)
  obtain ⟨I, hI, hKI⟩ := exists_ordinary_enlargement_step hK hKNo
  have hI12 : I.card = 12 := hKI.size.trans (by rw [hK11])
  have hIWidth := step_high_bound (H := H) hKI
  have hIKeep := low_contacts_drop_at_most_one (H := H) u hKI
  have hQ : 5 ≤ bareContacts G (I \ H) u := by omega
  obtain ⟨hLocal, hWidth, hBudget⟩ := c.twelve_width_seven_retaining_five hu hI hI12 (by omega) hQ
  have hDeficit : spokeDeficit G H I ≤ 2 := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hQCap : bareContacts G (I \ H) u ≤ (I \ H).card := card_le_card (filter_subset _ _)
  have hExact : bareContacts G (I \ H) u = 5 := by omega
  have hChain : EnlargementChain A I 3 :=
    .step hAJ.size hAJ.lost (.step hJK.size hJK.lost (.step hKI.size hKI.lost (.refl I)))
  have hGain := enlargement_chain_high_count (H := H) hChain
  have hLost : ((A ∩ H) \ I).card = 0 := by omega
  have hKeep := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
  have hvI : v ∈ I := hKeep (mem_inter.mpr ⟨mem_insert_self _ _, hv⟩)
  exact ⟨I, hI, hLocal, hI12, hWidth, hExact, hDeficit, hvI⟩

open Classical in
theorem Context.eight_spoke_neighbor_has_six_spokes (c : Context G H)
    (hSix : 6 ≤ (eightSpokeHighs G H).card) {u v : Fin 67} (hu : u ∈ H) (hv : v ∈ H)
    (hu8 : spokes G H u = 8) (huv : G.Adj u v) : 6 ≤ spokes G H v := by
  have hMiss (x : Fin 67) (hx : x ∈ (lows H).filter (Bare G u)) : ¬ G.Adj v x := fun hvx =>
    (mem_filter.mp hx).2.2 ⟨v, huv.symm, hvx⟩
  obtain ⟨I, hI⟩ := c.retained_twelve_from_missing_high hSix hu hv hu8 hMiss
  have hCap := hI.deficit
  have hOne : 8 - spokes G H v ≤ spokeDeficit G H I :=
    single_le_sum (s := I ∩ H) (f := fun w => 8 - spokes G H w) (fun _ _ => Nat.zero_le _)
      (mem_inter.mpr ⟨hI.includes, hv⟩)
  omega

open Classical in
theorem Context.no_low_nine_retaining_eight (c : Context G H)
    (hSix : 6 ≤ (eightSpokeHighs G H).card) {I : Finset (Fin 67)} {u : Fin 67}
    (hu : u ∈ H) (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hWidth : (I ∩ H).card = 0)
    (hRetain : 8 ≤ bareContacts G (I \ H) u) : False := by
  have hINo : ¬ OrdinaryLocal G I := by
    intro hLocal
    have hFloor : 52 ≤ effective G I :=
      effective_floor_at_local_nine c.many.fourFree c.many.no14 hI hLocal hI9
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
    have hCap := independent_bare_sum_high_low_cap c.many.lowGrade (I := I) (r := 13)
      (fun v _ => (bare_degree_le_independence_number G v).trans c.alpha)
    have hPart := card_sdiff_add_card_inter I H
    omega
  obtain ⟨J, hJ, hIJ⟩ := exists_ordinary_enlargement_step hI hINo
  have hJ10 : J.card = 10 := hIJ.size.trans (by rw [hI9])
  have hJWidth := step_high_bound (H := H) hIJ
  have hJKeep := low_contacts_drop_at_most_one (H := H) u hIJ
  have hJNo : ¬ OrdinaryLocal G J := fun hLocal =>
    c.no_local_ten_width_three_retaining_seven hSix hu hJ hJ10 hLocal (by omega) (by omega)
  obtain ⟨K, hK, hJK⟩ := exists_ordinary_enlargement_step hJ hJNo
  have hK11 : K.card = 11 := hJK.size.trans (by rw [hJ10])
  have hKWidth := step_high_bound (H := H) hJK
  have hKKeep := low_contacts_drop_at_most_one (H := H) u hJK
  have hKNo : ¬ OrdinaryLocal G K := fun hLocal =>
    c.no_local_eleven_width_five_retaining_six hSix hu hK hK11 hLocal (by omega) (by omega)
  obtain ⟨L, hL, hKL⟩ := exists_ordinary_enlargement_step hK hKNo
  have hL12 : L.card = 12 := hKL.size.trans (by rw [hK11])
  have hLWidth := step_high_bound (H := H) hKL
  have hLKeep := low_contacts_drop_at_most_one (H := H) u hKL
  have hTerminal := c.twelve_width_seven_retaining_five hu hL hL12 (by omega) (by omega)
  omega

open Classical in
theorem Context.eight_spoke_low_neighbors_bare (c : Context G H)
    (hSix : 6 ≤ (eightSpokeHighs G H).card) {u x : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hx : x ∈ lows H) (hux : G.Adj u x) : Bare G u x := by
  by_contra hNot
  let C := (lows H).filter (Bare G u)
  let I := insert x C
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hI : G.IsIndepSet I := indep_insert_of_misses hC (fun y hy hxy =>
    (mem_filter.mp hy).2.2 ⟨x, hux.symm, hxy⟩)
  have hC8 : C.card = 8 := hu8
  have hI9 : I.card = 9 := by
    rw [show I = insert x C from rfl, card_insert_of_notMem (fun h => hNot (mem_filter.mp h).2), hC8]
  have hIL : I ⊆ lows H := insert_subset hx (filter_subset _ _)
  have hWidth : (I ∩ H).card = 0 := by rw [ElevenHighThirteen.low_inter_empty hIL, card_empty]
  have hSub : C ⊆ (I \ H).filter (Bare G u) := fun y hy =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hy, (mem_sdiff.mp (mem_filter.mp hy).1).2⟩,
      (mem_filter.mp hy).2⟩
  exact c.no_low_nine_retaining_eight hSix hu hI hI9 hWidth
    (show 8 ≤ bareContacts G (I \ H) u from hC8.symm.le.trans (card_le_card hSub))

open Classical in
private theorem Context.no_eights_in_bare_neighborhood_of_five_spokes (c : Context G H)
    (hSix : 6 ≤ (eightSpokeHighs G H).card) {u : Fin 67} (hu : u ∈ H) (hu5 : spokes G H u ≤ 5) :
    bareRow G u ∩ eightSpokeHighs G H = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hvRow, hvEight⟩ := mem_inter.mp hv
  obtain ⟨hvH, hv8⟩ := mem_filter.mp hvEight
  have hvAdj := (mem_filter.mp hvRow).2.1.symm
  have := c.eight_spoke_neighbor_has_six_spokes hSix hvH hu hv8 hvAdj
  omega

open Classical in
theorem Context.grade_le_eleven_of_six_eights (c : Context G H)
    (hSix : 6 ≤ (eightSpokeHighs G H).card) {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≤ 11 := by
  by_contra! hBig
  have hUpper := (bare_degree_le_independence_number G u).trans c.alpha
  have hCases : bareDegree G u = 12 ∨ bareDegree G u = 13 := by omega
  let I := bareRow G u
  let A := eightSpokeHighs G H
  have hI : G.IsIndepSet I := bare_row_independent u
  have hu5 : spokes G H u ≤ 5 := hCases.elim (c.grade_twelve_spokes_le_five hu)
    (fun h => (c.grade_thirteen_spokes_le_three hu h).trans (by decide))
  have hEmpty : I ∩ A = ∅ := c.no_eights_in_bare_neighborhood_of_five_spokes hSix hu hu5
  have hZero : (I ∩ A).card = 0 := by simp [hEmpty]
  rcases hCases with h12 | h13
  · have hI12 : I.card = 12 := (bare_row_card u).trans h12
    have hLocal : OrdinaryLocal G I := by
      by_contra hNot
      obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
      have hJ13 : J.card = 13 := hStep.size.trans (by rw [hI12])
      have hJWidth := step_high_bound (H := A) hStep
      have hNeed := c.thirteen_has_six_eight_spokes hJ hJ13
      rw [selected_eight_spoke_highs] at hNeed
      change 6 ≤ (J ∩ A).card at hNeed
      omega
    have hFloor : 84 ≤ effective G I :=
      effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI hLocal hI12
    have hMark := c.refined_unmarked_budget hI
    change 6 ≤ A.card at hSix
    change effective G I + A.card + spokeDeficitSeven G H I ≤ 5 * I.card + 24 + 2 * (I ∩ A).card at hMark
    omega
  · have hI13 : I.card = 13 := (bare_row_card u).trans h13
    have hNeed := c.thirteen_has_six_eight_spokes hI hI13
    rw [selected_eight_spoke_highs] at hNeed
    change 6 ≤ (I ∩ A).card at hNeed
    omega

#print axioms Context.retained_twelve_from_missing_high
#print axioms Context.grade_le_eleven_of_six_eights

end Erdos151.Order67.TwelveHighUpper
