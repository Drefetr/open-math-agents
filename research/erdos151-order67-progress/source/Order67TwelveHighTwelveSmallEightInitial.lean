import Order67TwelveHighTwelveNoEight
import Order67TwelveHighUpperRefinedBudget

/-! Purity and isolation when independence is twelve and there are one to five eight-spoke highs. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective step_high_bound)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem selected_eights_lt_total {I : Finset (Fin 67)} {u : Fin 67}
    (huA : u ∈ eightSpokeHighs G H) (huI : u ∉ I) :
    (I ∩ eightSpokeHighs G H).card < (eightSpokeHighs G H).card := by
  have hSub : I ∩ eightSpokeHighs G H ⊆ (eightSpokeHighs G H).erase u := fun v hv =>
    mem_erase.mpr ⟨fun h => huI (h ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩
  have hBound := card_le_card hSub
  have hErase := card_erase_add_one huA
  omega

open Classical in
private theorem Context.no_twelve_retaining_five_with_four_eights (c : Context G H)
    (hAlpha : G.indepNum = 12) (hFour : (eightSpokeHighs G H).card ≤ 4)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hu : u ∈ H \ I) (hKeep : 5 ≤ bareContacts G (I \ H) u) : False := by
  have hLocal := ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI hLocal hI12
  have hBudget := c.refined_marked_budget hI hu
  have hWidth : (I ∩ eightSpokeHighs G H).card ≤ (eightSpokeHighs G H).card := card_le_card inter_subset_right
  by_cases huA : u ∈ eightSpokeHighs G H
  · rw [if_pos huA] at hBudget
    have := selected_eights_lt_total huA (mem_sdiff.mp hu).2
    omega
  · rw [if_neg huA] at hBudget
    omega

open Classical in
theorem Context.twelve_seven_spoke_grade_le_nine_with_four_eights (c : Context G H)
    (hAlpha : G.indepNum = 12) (hFour : (eightSpokeHighs G H).card ≤ 4)
    {u : Fin 67} (hu : u ∈ H) (hs : spokes G H u = 7) : bareDegree G u ≤ 9 := by
  by_contra! hMore
  have hb := c.seven_spoke_grade_le_ten hu hs
  have huA : u ∉ eightSpokeHighs G H := fun h => by have := (mem_filter.mp h).2; omega
  obtain ⟨I, m, hI, hLocal, huI, hSize, hWidth, hKeep, hAll⟩ :=
    c.local_bare_terminal_at_twelve hAlpha hu hMore
  have hMax := hI.card_le_indepNum
  rw [hAlpha] at hMax
  have hMark := c.refined_marked_budget hI huI
  rw [if_neg huA] at hMark
  have hK : (I ∩ eightSpokeHighs G H).card ≤ (eightSpokeHighs G H).card := card_le_card inter_subset_right
  have hRaw := c.raw_budget_with_eight_credit I
  have hCenter := centered_raw_bound hI (mem_sdiff.mp huI).2
  have hRank : I.card = 10 ∨ I.card = 11 ∨ I.card = 12 := by omega
  rcases hRank with h | h | h
  · have : 63 ≤ effective G I := effective_floor_at_local_ten c.many.fourFree c.many.no14 hI hLocal h
    omega
  · have : 74 ≤ effective G I := effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal h
    omega
  · exact c.no_twelve_retaining_five_with_four_eights hAlpha hFour hI h huI (by omega)

open Classical in
theorem Context.twelve_eleven_spokes_le_five_with_five_eights (c : Context G H)
    (hAlpha : G.indepNum = 12) (hFive : (eightSpokeHighs G H).card ≤ 5)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 11) : spokes G H u ≤ 5 := by
  by_contra! hMore
  have hCap := c.grade_add_spokes_le_seventeen hu
  have huA : u ∉ eightSpokeHighs G H := fun h => by have := (mem_filter.mp h).2; omega
  obtain ⟨I, m, hI, hLocal, huI, hSize, hWidth, hKeep, hAll⟩ :=
    c.local_bare_terminal_at_twelve hAlpha hu (by omega)
  have hMax := hI.card_le_indepNum
  rw [hAlpha] at hMax
  have hMark := c.refined_marked_budget hI huI
  rw [if_neg huA] at hMark
  have hK : (I ∩ eightSpokeHighs G H).card ≤ (eightSpokeHighs G H).card := card_le_card inter_subset_right
  have hRaw := c.raw_budget_with_eight_credit I
  have hCenter := centered_raw_bound hI (mem_sdiff.mp huI).2
  have hRank : I.card = 11 ∨ I.card = 12 := by omega
  rcases hRank with h | h
  · have : 74 ≤ effective G I := effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal h
    omega
  · have : 84 ≤ effective G I := effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI hLocal h
    omega

open Classical in
private theorem Context.twelve_raw_with_four_eights (c : Context G H)
    (hAlpha : G.indepNum = 12) (hFour : (eightSpokeHighs G H).card ≤ 4) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * I.card + 4 * (I ∩ H).card + spokeDeficitSeven G H I := by
  have hFive : (eightSpokeHighs G H).card ≤ 5 := by omega
  have hEach (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 9 + (7 - spokes G H v) := by
    have hvH := (mem_inter.mp hv).2
    have hGrade := c.grade_add_spokes_le_seventeen hvH
    by_cases hs : spokes G H v = 8
    · have := c.eight_spoke_grade_le_nine hvH hs
      omega
    · by_cases h7 : spokes G H v = 7
      · have := c.twelve_seven_spoke_grade_le_nine_with_four_eights hAlpha hFour hvH h7
        omega
      · by_cases hb : bareDegree G v = 11
        · have := c.twelve_eleven_spokes_le_five_with_five_eights hAlpha hFive hvH hb
          omega
        · by_cases h12 : bareDegree G v = 12
          · have := c.grade_twelve_spokes_le_four hvH h12
            omega
          · have hTop := (bare_degree_le_independence_number G v).trans_eq hAlpha
            have hCap := c.many.spokesCap v hvH
            omega
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hHigh
  change _ ≤ (I ∩ H).card * 9 + spokeDeficitSeven G H I at hHigh
  have hRaw := c.many.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
private theorem Context.raw_cap_with_eight_discount (c : Context G H) (I : Finset (Fin 67))
    {s : Nat} (hs : 9 ≤ s) (hNonmark : ∀ v ∈ I ∩ H, spokes G H v ≠ 8 → bareDegree G v ≤ s) :
    (∑ v ∈ I, bareDegree G v) + (s - 9) * (I ∩ eightSpokeHighs G H).card ≤
      5 * (I \ H).card + s * (I ∩ H).card := by
  have hEach (v : Fin 67) (hv : v ∈ I ∩ H) :
      bareDegree G v + (if spokes G H v = 8 then s - 9 else 0) ≤ s := by
    by_cases hv8 : spokes G H v = 8
    · have := c.eight_spoke_grade_le_nine (mem_inter.mp hv).2 hv8
      rw [if_pos hv8]
      omega
    · simpa only [if_neg hv8, add_zero] using hNonmark v hv hv8
  have hHigh := sum_le_sum hEach
  simp only [sum_add_distrib, ← sum_filter, selected_eight_spoke_highs, sum_const, smul_eq_mul] at hHigh
  rw [Nat.mul_comm ((I ∩ eightSpokeHighs G H).card) (s - 9), Nat.mul_comm ((I ∩ H).card) s] at hHigh
  have hRaw := c.many.raw_partition_bound I
  omega

open Classical in
private theorem Context.no_twelve_retaining_five_about_small_eights (c : Context G H)
    (hAlpha : G.indepNum = 12) (hFive : (eightSpokeHighs G H).card ≤ 5)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (huA : u ∈ eightSpokeHighs G H) (huI : u ∉ I) (hKeep : 5 ≤ bareContacts G (I \ H) u) : False := by
  have hLocal := ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI hLocal hI12
  have hMark := c.refined_marked_budget hI (mem_sdiff.mpr ⟨eight_spoke_highs_subset huA, huI⟩)
  rw [if_pos huA] at hMark
  have hLess := selected_eights_lt_total huA huI
  omega

open Classical in
private theorem Context.no_twelve_small_eight_near_eleven (c : Context G H)
    (hAlpha : G.indepNum = 12) (hFive : (eightSpokeHighs G H).card ≤ 5)
    {I : Finset (Fin 67)} {u : Fin 67} (huA : u ∈ eightSpokeHighs G H)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 5) (hKeep : 6 ≤ bareContacts G (I \ H) u) : False := by
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hSize := hStep.size
    have hRetain := low_contacts_drop_at_most_one (H := H) u hStep
    have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
    exact c.no_twelve_retaining_five_about_small_eights hAlpha hFive hJ (by omega) huA huJ (by omega)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal hI11
  have hMark := c.refined_marked_budget hI (mem_sdiff.mpr ⟨eight_spoke_highs_subset huA, huI⟩)
  rw [if_pos huA] at hMark
  have hCenter := effective_add_center_excess_le_raw (H := H) hI huI
  have hLess := selected_eights_lt_total huA huI
  by_cases hFour : (eightSpokeHighs G H).card ≤ 4
  · have hRaw := c.twelve_raw_with_four_eights hAlpha hFour I
    omega
  · have hA5 : (eightSpokeHighs G H).card = 5 := by omega
    have hPart := card_sdiff_add_card_inter I H
    by_cases hK : (I ∩ eightSpokeHighs G H).card ≤ 3
    · have hRaw := c.raw_cap_with_eight_discount I (s := 10) (by decide) (fun v hv _ => by
        have hvH := (mem_inter.mp hv).2
        have hLoss := single_le_sum (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _) hv
        change 7 - spokes G H v ≤ spokeDeficitSeven G H I at hLoss
        have hTop := (bare_degree_le_independence_number G v).trans_eq hAlpha
        by_cases hb11 : bareDegree G v = 11
        · have := c.twelve_eleven_spokes_le_five_with_five_eights hAlpha hFive hvH hb11
          omega
        · by_cases hb12 : bareDegree G v = 12
          · have := c.grade_twelve_spokes_le_four hvH hb12
            omega
          · omega)
      omega
    · have hRaw := c.raw_cap_with_eight_discount I (s := 11) (by decide) (fun v hv hv8 => by
        have hvH := (mem_inter.mp hv).2
        have hTop := (bare_degree_le_independence_number G v).trans_eq hAlpha
        by_contra! hMore
        have hb12 : bareDegree G v = 12 := by omega
        have hCap := c.grade_twelve_spokes_le_four hvH hb12
        let B := bareRow G v
        have hB : G.IsIndepSet B := bare_row_independent v
        have hB12 : B.card = 12 := hb12
        have hvB : v ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
        have hLocal := ordinary_local_of_maximum_independent hB (hB12.trans hAlpha.symm)
        have hF : 84 ≤ effective G B := effective_floor_at_local_twelve c.many.fourFree c.many.no14 hB hLocal hB12
        have hChoose := c.refined_marked_budget hB (mem_sdiff.mpr ⟨hvH, hvB⟩)
        have hvA : v ∉ eightSpokeHighs G H := fun h => hv8 (mem_filter.mp h).2
        rw [if_neg hvA] at hChoose
        have hLoss := single_le_sum (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _) hv
        change 7 - spokes G H v ≤ spokeDeficitSeven G H I at hLoss
        have hs4 : spokes G H v = 4 := by omega
        have hBKeep := bare_row_low_contacts (G := G) (H := H) (u := v)
        change spokes G H v ≤ bareContacts G (B \ H) v at hBKeep
        have hWidthB : (B ∩ eightSpokeHighs G H).card ≤ (eightSpokeHighs G H).card :=
          card_le_card inter_subset_right
        have hBAll : B ∩ eightSpokeHighs G H = eightSpokeHighs G H :=
          eq_of_subset_of_card_le inter_subset_right (by omega)
        have hNot : (I ∩ eightSpokeHighs G H).card = 0 := by
          apply card_eq_zero.mpr
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          have hxBA : x ∈ B ∩ eightSpokeHighs G H := by rw [hBAll]; exact (mem_inter.mp hx).2
          have hxB : x ∈ B := (mem_inter.mp hxBA).1
          have hEdge := (mem_filter.mp hxB).2.1
          exact hI (mem_inter.mp hv).1 (mem_inter.mp hx).1 hEdge.ne hEdge
        omega)
      omega

open Classical in
private theorem Context.no_twelve_small_eight_near_ten (c : Context G H)
    (hAlpha : G.indepNum = 12) (hFive : (eightSpokeHighs G H).card ≤ 5)
    {I : Finset (Fin 67)} {u : Fin 67} (huA : u ∈ eightSpokeHighs G H)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 3) (hKeep : 7 ≤ bareContacts G (I \ H) u) : False := by
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hSize := hStep.size
    have hW := step_high_bound (H := H) hStep
    have hRetain := low_contacts_drop_at_most_one (H := H) u hStep
    exact c.no_twelve_small_eight_near_eleven hAlpha hFive huA hJ (by omega) (by omega) (by omega)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.many.fourFree c.many.no14 hI hLocal hI10
  have hMark := c.refined_marked_budget hI (mem_sdiff.mpr ⟨eight_spoke_highs_subset huA, huI⟩)
  rw [if_pos huA] at hMark
  have hCenter := effective_add_center_excess_le_raw (H := H) hI huI
  have hLess := selected_eights_lt_total huA huI
  have hRaw := c.raw_cap_with_eight_discount I (s := 12) (by decide) (fun v _ _ =>
    (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hPart := card_sdiff_add_card_inter I H
  have hK : (I ∩ eightSpokeHighs G H).card ≤ 1 := by omega
  by_cases hFour : (eightSpokeHighs G H).card ≤ 4
  · have hRaw := c.twelve_raw_with_four_eights hAlpha hFour I
    omega
  · have hRaw := c.raw_budget_with_eight_credit I
    omega

open Classical in
theorem Context.twelve_small_eight_neighbors_are_bare_lows (c : Context G H)
    (hAlpha : G.indepNum = 12) (hFive : (eightSpokeHighs G H).card ≤ 5)
    {u x : Fin 67} (huA : u ∈ eightSpokeHighs G H) (hx : G.Adj u x) :
    x ∉ H ∧ Bare G u x := by
  let L := (lows H).filter (Bare G u)
  have hL8 : L.card = 8 := (mem_filter.mp huA).2
  have hL : G.IsIndepSet L := bareNeighbors_independent G (lows H) u
  have hLow (v : Fin 67) (hv : v ∈ L) : v ∉ H := (mem_sdiff.mp (mem_filter.mp hv).1).2
  have hBare (v : Fin 67) (hv : v ∈ L) : Bare G u v := (mem_filter.mp hv).2
  have hxL : x ∈ L := by
    by_contra hNot
    let J := insert x L
    have hJ : G.IsIndepSet J := indep_insert_of_misses hL (fun v hv hEdge =>
      (hBare v hv).2 ⟨x, hx.symm, hEdge⟩)
    have hJ9 : J.card = 9 := by change (insert x L).card = 9; rw [card_insert_of_notMem hNot, hL8]
    have hSub : J ∩ H ⊆ {x} := fun v hv => mem_singleton.mpr
      ((mem_insert.mp (mem_inter.mp hv).1).resolve_right (fun h => hLow v h (mem_inter.mp hv).2))
    have hWidth : (J ∩ H).card ≤ 1 := by simpa using card_le_card hSub
    have hKeep : 8 ≤ bareContacts G (J \ H) u := by
      rw [← hL8]
      exact card_le_card (show L ⊆ (J \ H).filter (Bare G u) from fun v hv =>
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hv, hLow v hv⟩, hBare v hv⟩)
    have hLocal : OrdinaryLocal G J := by
      by_contra hNot
      obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hJ hNot
      have hSize := hStep.size
      have hW := step_high_bound (H := H) hStep
      have hRetain := low_contacts_drop_at_most_one (H := H) u hStep
      exact c.no_twelve_small_eight_near_ten hAlpha hFive huA hK (by omega) (by omega) (by omega)
    have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
    have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine c.many.fourFree c.many.no14 hJ hLocal hJ9
    have hCenter := effective_add_center_excess_le_raw (H := H) hJ huJ
    have hRaw := independent_bare_sum_high_low_cap (I := J) c.many.lowGrade (fun v _ =>
      (bare_degree_le_independence_number G v).trans_eq hAlpha)
    have hPart := card_sdiff_add_card_inter J H
    omega
  exact ⟨hLow x hxL, hBare x hxL⟩

#print axioms Context.twelve_small_eight_neighbors_are_bare_lows

end Erdos151.Order67.TwelveHighUpper
