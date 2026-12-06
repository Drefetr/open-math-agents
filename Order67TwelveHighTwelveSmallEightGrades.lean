import Order67TwelveHighTwelveSmallEightInitial
import Order67TwelveHighUpperIsolation

/-! Grade restrictions at independence twelve with one to five isolated eight-spoke highs. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective bare_grade_spoke_split bare_chain_retained_spoke_count
  retained_center_contact)
open ManyHigh (bareRow bare_row_cut markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.small_eights_isolated (c : Context G H)
    (hAlpha : G.indepNum = 12) (hFive : (eightSpokeHighs G H).card ≤ 5) :
    EightSpokesIsolated G H := fun _ hv _ hw hEdge =>
  (c.twelve_small_eight_neighbors_are_bare_lows hAlpha hFive hv hEdge).1 hw

open Classical in
theorem isolated_eight_bare_grade {v : Fin 67} (hIso : EightSpokesIsolated G H)
    (hv : v ∈ eightSpokeHighs G H) : bareDegree G v = 8 := by
  have hEmpty : H.filter (Bare G v) = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw =>
    hIso v hv w (mem_filter.mp hw).1 (mem_filter.mp hw).2.1
  have hZero : bareContacts G H v = 0 := by simp [bareContacts, hEmpty]
  have hCut := bare_grade_spoke_split (G := G) (H := H) v
  have hSpoke := (mem_filter.mp hv).2
  omega

open Classical in
theorem Context.isolated_nonmark_budget (c : Context G H) (hIso : EightSpokesIsolated G H)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I)
    (hu : u ∈ H \ I) (huA : u ∉ eightSpokeHighs G H) :
    effective G I + bareContacts G (I \ H) u + spokeDeficitSeven G H I + 2 * (eightSpokeHighs G H).card ≤
      5 * I.card + 24 + 3 * (I ∩ eightSpokeHighs G H).card := by
  let A := eightSpokeHighs G H
  let U := (H \ I).erase u
  let S := I ∩ H
  have hBudget := c.refined_marked_budget_with_shortage hI hu
  have hSub : A \ I ⊆ U := fun w hw =>
    mem_erase.mpr ⟨fun h => huA (h ▸ (mem_sdiff.mp hw).1),
      mem_sdiff.mpr ⟨eight_spoke_highs_subset (mem_sdiff.mp hw).1, (mem_sdiff.mp hw).2⟩⟩
  have hZero (w : Fin 67) (hw : w ∈ A \ I) : bareContacts G S w = 0 := by
    change (S.filter (Bare G w)).card = 0
    rw [card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr fun v hv =>
      hIso w (mem_sdiff.mp hw).1 v (mem_inter.mp (mem_filter.mp hv).1).2 (mem_filter.mp hv).2.1
  have hEach (w : Fin 67) (hw : w ∈ A \ I) : 2 ≤ 2 - bareContacts G S w := by
    rw [hZero w hw]
  have hBound := sum_le_sum hEach
  rw [sum_const, smul_eq_mul] at hBound
  have hBound' := hBound.trans
    (sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _))
  change (A \ I).card * 2 ≤ markedShortage G H I u at hBound'
  have hPart := card_sdiff_add_card_inter A I
  rw [inter_comm A I] at hPart
  change effective G I + bareContacts G (I \ H) u + spokeDeficitSeven G H I + 2 * A.card ≤
    5 * I.card + 24 + 3 * (I ∩ A).card
  change effective G I + bareContacts G (I \ H) u + spokeDeficitSeven G H I + markedShortage G H I u +
    bareRemainingExcess G H I u ≤ 5 * I.card + 24 + (I ∩ A).card at hBudget
  omega

open Classical in
private theorem Context.isolated_bare_terminal_at_twelve (_c : Context G H) (hIso : EightSpokesIsolated G H)
    (hAlpha : G.indepNum = 12) {u : Fin 67} (hu : u ∈ H) (hb : 9 ≤ bareDegree G u) :
    ∃ I : Finset (Fin 67), ∃ m : Nat, G.IsIndepSet I ∧ OrdinaryLocal G I ∧
      u ∈ H \ I ∧ I.card = bareDegree G u + m ∧
      (I ∩ H).card + spokes G H u ≤ bareDegree G u + 2 * m ∧
      (I ∩ eightSpokeHighs G H).card ≤ 2 * m ∧
      spokes G H u - m ≤ bareContacts G (I \ H) u ∧
      bareDegree G u - m ≤ bareContacts G I u := by
  let B := bareRow G u
  have hB : B.card = bareDegree G u := rfl
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements (bare_row_independent u)
  have hChain' : EnlargementChain B I m := hChain
  have hBounds := enlargement_chain_bounds hChain'
  have hTop := hI.card_le_indepNum.trans_eq hAlpha
  have hm : m < bareDegree G u := by omega
  obtain ⟨huI, hKeep⟩ := bare_chain_retained_spoke_count (H := H) hI hChain' hm
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have hTotal := (retained_center_contact hOld hI hChain' (show m < B.card by omega)).2
  change bareDegree G u - m ≤ bareContacts G I u at hTotal
  have hWidth := enlargement_chain_high_count (H := H) hChain'
  have hSplit := (bare_row_cut (G := G) (H := H) u).1
  change (B ∩ H).card + spokes G H u = _ at hSplit
  have hNew : I ∩ eightSpokeHighs G H ⊆ I \ B := fun v hv => mem_sdiff.mpr
    ⟨(mem_inter.mp hv).1, fun hvB => hIso v (mem_inter.mp hv).2 u hu (hOld v hvB).1.symm⟩
  exact ⟨I, m, hI, hLocal, mem_sdiff.mpr ⟨hu, huI⟩, by omega, by omega,
    (card_le_card hNew).trans hBounds.2.2, hKeep, hTotal⟩

open Classical in
theorem Context.twelve_grade_le_eleven_of_isolate (c : Context G H) (hIso : EightSpokesIsolated G H)
    (hAlpha : G.indepNum = 12) (ha : 1 ≤ (eightSpokeHighs G H).card) {u : Fin 67} (hu : u ∈ H) :
    bareDegree G u ≤ 11 := by
  by_contra! hMore
  have hTop := (bare_degree_le_independence_number G u).trans_eq hAlpha
  have huA : u ∉ eightSpokeHighs G H := fun h => by have := isolated_eight_bare_grade hIso h; omega
  obtain ⟨I, m, hI, hLocal, huI, hSize, _, hK, _, _⟩ :=
    c.isolated_bare_terminal_at_twelve hIso hAlpha hu (by omega)
  have hMax := hI.card_le_indepNum.trans_eq hAlpha
  have hI12 : I.card = 12 := by omega
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI hLocal hI12
  have hMark := c.isolated_nonmark_budget hIso hI huI huA
  omega

open Classical in
theorem Context.twelve_grade_eleven_shape_of_isolate (c : Context G H) (hIso : EightSpokesIsolated G H)
    (hAlpha : G.indepNum = 12) (ha : 1 ≤ (eightSpokeHighs G H).card)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 11) :
    (eightSpokeHighs G H).card ≤ 2 ∧ spokes G H u ≤ 3 := by
  let A := eightSpokeHighs G H
  have huA : u ∉ A := fun h => by have := isolated_eight_bare_grade hIso h; omega
  have hSupport : H.filter (Bare G u) ⊆ (H \ A).erase u := fun v hv =>
    mem_erase.mpr ⟨(mem_filter.mp hv).2.1.ne.symm,
      mem_sdiff.mpr ⟨(mem_filter.mp hv).1, fun hvA => hIso v hvA u hu (mem_filter.mp hv).2.1.symm⟩⟩
  have hCount := card_le_card hSupport
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨hu, huA⟩), card_sdiff_of_subset eight_spoke_highs_subset, c.twelve] at hCount
  change bareContacts G H u ≤ 12 - A.card - 1 at hCount
  have hPos := card_pos.mpr ⟨u, show u ∈ H \ A from mem_sdiff.mpr ⟨hu, huA⟩⟩
  rw [card_sdiff_of_subset eight_spoke_highs_subset, c.twelve] at hPos
  change 0 < 12 - A.card at hPos
  have hCut := bare_grade_spoke_split (G := G) (H := H) u
  have hSpoke : A.card ≤ spokes G H u := by omega
  obtain ⟨I, m, hI, hLocal, huI, hSize, _, hK, hKeep, _⟩ :=
    c.isolated_bare_terminal_at_twelve hIso hAlpha hu (by omega)
  have hMax := hI.card_le_indepNum.trans_eq hAlpha
  have hCountK : (I ∩ A).card ≤ A.card := card_le_card inter_subset_right
  have hMark := c.isolated_nonmark_budget hIso hI huI huA
  change (I ∩ A).card ≤ 2 * m at hK
  change effective G I + bareContacts G (I \ H) u + spokeDeficitSeven G H I + 2 * A.card ≤
    5 * I.card + 24 + 3 * (I ∩ A).card at hMark
  change 1 ≤ A.card at ha
  change A.card ≤ 2 ∧ spokes G H u ≤ 3
  have hRank : I.card = 11 ∨ I.card = 12 := by omega
  rcases hRank with h | h
  · have : 74 ≤ effective G I := effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal h
    omega
  · have : 84 ≤ effective G I := effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI hLocal h
    omega

open Classical in
private theorem Context.twelve_isolated_raw_with_credit (c : Context G H) (hIso : EightSpokesIsolated G H)
    (hAlpha : G.indepNum = 12) (ha : 1 ≤ (eightSpokeHighs G H).card)
    (hFour : (eightSpokeHighs G H).card ≤ 4) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) + (I ∩ eightSpokeHighs G H).card ≤
      5 * I.card + 4 * (I ∩ H).card + spokeDeficitSeven G H I := by
  have hEach (v : Fin 67) (hv : v ∈ I ∩ H) :
      bareDegree G v + (if spokes G H v = 8 then 1 else 0) ≤ 9 + (7 - spokes G H v) := by
    have hvH := (mem_inter.mp hv).2
    have hCap := c.many.spokesCap v hvH
    have hTop := c.twelve_grade_le_eleven_of_isolate hIso hAlpha ha hvH
    by_cases hs : spokes G H v = 8
    · rw [if_pos hs, isolated_eight_bare_grade hIso (mem_filter.mpr ⟨hvH, hs⟩)]
      omega
    · rw [if_neg hs]
      by_cases h7 : spokes G H v = 7
      · have := c.twelve_seven_spoke_grade_le_nine_with_four_eights hAlpha hFour hvH h7
        omega
      · by_cases hb : bareDegree G v = 11
        · have := (c.twelve_grade_eleven_shape_of_isolate hIso hAlpha ha hvH hb).2
          omega
        · omega
  have hHigh := sum_le_sum hEach
  simp only [sum_add_distrib, ← sum_filter, selected_eight_spoke_highs, sum_const, smul_eq_mul, mul_one] at hHigh
  change (∑ v ∈ I ∩ H, bareDegree G v) + (I ∩ eightSpokeHighs G H).card ≤
    (I ∩ H).card * 9 + spokeDeficitSeven G H I at hHigh
  have hRaw := c.many.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem Context.twelve_grade_ten_spokes_bound_of_small_eights (c : Context G H)
    (hIso : EightSpokesIsolated G H) (hAlpha : G.indepNum = 12)
    (ha : 1 ≤ (eightSpokeHighs G H).card) (hFive : (eightSpokeHighs G H).card ≤ 5)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 10) :
    spokes G H u ≤ (if (eightSpokeHighs G H).card = 5 then 4 else 5) := by
  by_contra! hMore
  have huA : u ∉ eightSpokeHighs G H := fun h => by have := isolated_eight_bare_grade hIso h; omega
  obtain ⟨I, m, hI, hLocal, huI, hSize, hWidth, hK, hKeep, hTotal⟩ :=
    c.isolated_bare_terminal_at_twelve hIso hAlpha hu (by omega)
  have hTop := hI.card_le_indepNum.trans_eq hAlpha
  have hMark := c.isolated_nonmark_budget hIso hI huI huA
  have hKUpper : (I ∩ eightSpokeHighs G H).card ≤ (eightSpokeHighs G H).card := card_le_card inter_subset_right
  have hCenter := centered_raw_bound hI (mem_sdiff.mp huI).2
  have hRank : I.card = 10 ∨ I.card = 11 ∨ I.card = 12 := by omega
  by_cases hA5 : (eightSpokeHighs G H).card = 5
  · rw [if_pos hA5] at hMore
    rcases hRank with h | h | h
    · have : 63 ≤ effective G I := effective_floor_at_local_ten c.many.fourFree c.many.no14 hI hLocal h
      omega
    · have : 74 ≤ effective G I := effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal h
      omega
    · have : 84 ≤ effective G I := effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI hLocal h
      omega
  · rw [if_neg hA5] at hMore
    have hFour : (eightSpokeHighs G H).card ≤ 4 := by omega
    have hC := c.grade_add_spokes_le_seventeen hu
    have hs : spokes G H u = 6 := by
      by_contra h
      have := c.twelve_seven_spoke_grade_le_nine_with_four_eights hAlpha hFour hu (by omega)
      omega
    have hRaw := c.twelve_isolated_raw_with_credit hIso hAlpha ha hFour I
    rcases hRank with h | h | h
    · have : 63 ≤ effective G I := effective_floor_at_local_ten c.many.fourFree c.many.no14 hI hLocal h
      omega
    · have : 74 ≤ effective G I := effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal h
      omega
    · have : 84 ≤ effective G I := effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI hLocal h
      omega

#print axioms Context.twelve_grade_ten_spokes_bound_of_small_eights

end Erdos151.Order67.TwelveHighUpper
