import Order67TwelveHighTwelveNoEight
import Order67TwelveHighUpperRefinedBudget

/-! The maximum high support at independence twelve without eight-spoke highs. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective step_high_bound bare_grade_spoke_split)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem selected_seven_of_zero_deficit (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {I : Finset (Fin 67)} (hZero : sevenSpokeLoss G H I = 0) {v : Fin 67} (hv : v ∈ I ∩ H) :
    spokes G H v = 7 := by
  have hOne := single_le_sum (f := fun w => 7 - spokes G H w) (fun _ _ => Nat.zero_le _) hv
  change 7 - spokes G H v ≤ sevenSpokeLoss G H I at hOne
  have := hSpokes v (mem_inter.mp hv).2
  omega

open Classical in
theorem Context.no_eight_raw_seven_deficit (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    (hEleven : ∀ v ∈ H, bareDegree G v = 11 → spokes G H v ≤ 3) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * I.card + 3 * (I ∩ H).card + sevenSpokeLoss G H I := by
  have hGrade (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 8 + (7 - spokes G H v) := by
    have hvH := (mem_inter.mp hv).2
    have hTop := c.no_eight_grade_le_eleven hSpokes hAlpha hvH
    by_cases h11 : bareDegree G v = 11
    · have := hEleven v hvH h11
      omega
    · by_cases h10 : bareDegree G v = 10
      · have := c.no_eight_ten_spokes_le_five hSpokes hAlpha hvH h10
        omega
      · by_cases h7 : spokes G H v = 7
        · have := hSeven v hvH h7
          omega
        · have := hSpokes v hvH
          omega
  have hHigh := sum_le_sum hGrade
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hHigh
  change _ ≤ (I ∩ H).card * 8 + sevenSpokeLoss G H I at hHigh
  have hLow := c.many.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
private theorem Context.retained_eleven_is_local_when_no_eights (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H) (hI : G.IsIndepSet I)
    (hI11 : I.card = 11) (hKeep : 2 ≤ bareContacts G (I \ H) u) : OrdinaryLocal G I := by
  by_contra hNot
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
  have hSize := hStep.size
  have hJKeep := low_contacts_drop_at_most_one (H := H) u hStep
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hNone := (c.no_eight_twelve_selected_spokes hSpokes hAlpha hJ (by omega)).2 u
    (mem_sdiff.mpr ⟨hu, huJ⟩)
  omega

open Classical in
private theorem Context.no_eight_no_eleven_width_six_retaining_five (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 6) (hKeep : 5 ≤ bareContacts G (I \ H) u) : False := by
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal := c.retained_eleven_is_local_when_no_eights hAlpha hSpokes hu hI hI11 (by omega)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal hI11
  have hMark := c.no_eight_marked_budget hSpokes hI (mem_sdiff.mpr ⟨hu, huI⟩)
  have hLoss : sevenSpokeLoss G H I = 0 := by omega
  have hRaw := independent_bare_sum_high_low_cap (I := I) c.many.lowGrade (fun v hv =>
    hSeven v (mem_inter.mp hv).2 (selected_seven_of_zero_deficit hSpokes hLoss hv))
  have hSums := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hSums
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem Context.no_eight_seven_spoke_grade_eight_pure (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    (hEleven : ∀ v ∈ H, bareDegree G v = 11 → spokes G H v ≤ 3)
    {u x : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 8) (hs : spokes G H u = 7)
    (hx : G.Adj u x) : Bare G u x := by
  by_contra hNot
  let B := bareRow G u
  let J := insert x B
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB8 : B.card = 8 := hb
  have hxB : x ∉ B := fun h => hNot (mem_filter.mp h).2
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have hJ : G.IsIndepSet J := indep_insert_of_misses hB fun v hv hEdge => (hOld v hv).2 ⟨x, hx.symm, hEdge⟩
  have hJ9 : J.card = 9 := by change (insert x B).card = 9; rw [card_insert_of_notMem hxB, hB8]
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hB1 : (B ∩ H).card = 1 := by omega
  have hW : J ∩ H ⊆ insert x (B ∩ H) := by
    intro v hv
    obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
    rcases mem_insert.mp hvJ with h | h
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert_of_mem (mem_inter.mpr ⟨h, hvH⟩)
  have hWidth : (J ∩ H).card ≤ 2 :=
    (card_le_card hW).trans ((card_insert_le _ _).trans (by omega))
  have hLowSub : B \ H ⊆ J \ H := fun v hv =>
    mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩
  have hKeep : 7 ≤ bareContacts G (J \ H) u :=
    calc
      7 = spokes G H u := hs.symm
      _ ≤ bareContacts G (B \ H) u := bare_row_low_contacts
      _ ≤ _ := card_le_card (filter_subset_filter _ hLowSub)
  have hAll : B.card ≤ bareContacts G J u := card_le_card (show B ⊆ J.filter (Bare G u) from
    fun v hv => mem_filter.mpr ⟨mem_insert_of_mem hv, hOld v hv⟩)
  have hLocal : OrdinaryLocal G J := by
    by_contra hNonlocal
    obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hJ hNonlocal
    have hSize := hStep.size
    have hK10 : K.card = 10 := by omega
    have hKKeep := low_contacts_drop_at_most_one (H := H) u hStep
    have hChain : EnlargementChain J K 1 := .step hStep.size hStep.lost (.refl K)
    have hKWidth := enlargement_chain_high_count (H := H) hChain
    have huK := omitted_of_positive_low_contacts hK (by omega : 0 < bareContacts G (K \ H) u)
    have hKLocal : OrdinaryLocal G K := by
      by_contra hNo
      obtain ⟨T, hT, hNext⟩ := exists_ordinary_enlargement_step hK hNo
      have hTSize := hNext.size
      have hTKeep := low_contacts_drop_at_most_one (H := H) u hNext
      have hTWidth := step_high_bound (H := H) hNext
      exact c.no_eight_no_eleven_width_six_retaining_five hAlpha hSpokes hSeven hu hT
        (by omega) (by omega) (by omega)
    have hFloor : 63 ≤ effective G K := effective_floor_at_local_ten c.many.fourFree c.many.no14 hK hKLocal hK10
    have hMark := c.no_eight_marked_budget hSpokes hK (mem_sdiff.mpr ⟨hu, huK⟩)
    have hRaw := c.no_eight_raw_seven_deficit hAlpha hSpokes hSeven hEleven K
    have hCenter := effective_add_center_excess_le_raw (H := H) hK huK
    by_cases hKThree : (K ∩ H).card ≤ 3
    · omega
    · have hKFour : (K ∩ H).card = 4 := by omega
      obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (B ∩ H).card by omega)
      have hvH := (mem_inter.mp hv).2
      have hvJ : v ∈ J := mem_insert_of_mem (mem_inter.mp hv).1
      have hvK : v ∈ K := by
        by_contra hNo
        have hLost := card_pos.mpr ⟨v, show v ∈ (J ∩ H) \ K from
          mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvJ, hvH⟩, hNo⟩⟩
        omega
      have hHigh : 0 < bareContacts G (K ∩ H) u := card_pos.mpr
        ⟨v, mem_filter.mpr ⟨mem_inter.mpr ⟨hvK, hvH⟩, hOld v (mem_inter.mp hv).1⟩⟩
      have hFull := bareContacts_partition (G := G) (I := K) (H := H) u
      have hTotal := centered_raw_bound hK huK
      omega
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine c.many.fourFree c.many.no14 hJ hLocal hJ9
  have hRaw := independent_bare_sum_high_low_cap (I := J) c.many.lowGrade (fun v hv =>
    c.no_eight_grade_le_eleven hSpokes hAlpha (mem_inter.mp hv).2)
  have hCenter := centered_raw_bound hJ huJ
  have hPart := card_sdiff_add_card_inter J H
  omega

open Classical in
theorem Context.no_eight_maximum_high_support (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI12 : I.card = 12) :
    I ∩ H = H.filter (fun v => spokes G H v = 7) ∧ 8 ≤ (I ∩ H).card := by
  have hLose := (c.no_eight_twelve_selected_spokes hSpokes hAlpha hI hI12).1
  have hGrade (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 8 :=
    hSeven v (mem_inter.mp hv).2 (selected_seven_of_zero_deficit hSpokes hLose hv)
  have hLocal := ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI hLocal hI12
  have hSum := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hSum
  have hB := independent_bare_sum_high_low_cap (I := I) c.many.lowGrade hGrade
  have hPart := card_sdiff_add_card_inter I H
  refine ⟨Subset.antisymm ?_ ?_, by omega⟩
  · exact fun v hv => mem_filter.mpr ⟨(mem_inter.mp hv).2, selected_seven_of_zero_deficit hSpokes hLose hv⟩
  · intro v hv
    obtain ⟨hvH, hv7⟩ := mem_filter.mp hv
    have hvI : v ∈ I := by
      by_contra hOut
      have hCross := c.no_eight_twelve_cut_saturated hSpokes hAlpha hI hI12 (mem_sdiff.mpr ⟨hvH, hOut⟩)
      have hGrade := hSeven v hvH hv7
      have hCut := bare_grade_spoke_split (G := G) (H := H) v
      have hUpper : bareContacts G (I ∩ H) v ≤ bareContacts G H v :=
        card_le_card (filter_subset_filter _ inter_subset_right)
      omega
    exact mem_inter.mpr ⟨hvI, hvH⟩

open Classical in
theorem Context.no_eight_grade_eleven_spokes_le_two (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    (hEleven : ∀ v ∈ H, bareDegree G v = 11 → spokes G H v ≤ 3)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 11) : spokes G H u ≤ 2 := by
  by_contra! hMany
  let B := bareRow G u
  have hB11 : B.card = 11 := hb
  have hB : G.IsIndepSet B := bare_row_independent u
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hKeep := bare_row_low_contacts (G := G) (H := H) (u := u)
  change spokes G H u ≤ bareContacts G (B \ H) u at hKeep
  have hLocal := c.retained_eleven_is_local_when_no_eights hAlpha hSpokes hu hB hB11 (by omega)
  have hFloor : 74 ≤ effective G B := effective_floor_at_local_eleven c.many.fourFree c.many.no14 hB hLocal hB11
  have hMark := c.no_eight_marked_budget hSpokes hB (mem_sdiff.mpr ⟨hu, huB⟩)
  have hRaw := c.no_eight_raw_seven_deficit hAlpha hSpokes hSeven hEleven B
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (B ∩ H).card + spokes G H u = _ at hCut
  have hAll : bareContacts G B u = 11 := by
    change (B.filter (Bare G u)).card = 11
    have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
    rw [filter_eq_self.mpr hOld, hB11]
  have hCenter := centered_raw_bound hB huB
  omega

#print axioms Context.no_eight_seven_spoke_grade_eight_pure
#print axioms Context.no_eight_maximum_high_support
#print axioms Context.no_eight_grade_eleven_spokes_le_two

end Erdos151.Order67.TwelveHighUpper
