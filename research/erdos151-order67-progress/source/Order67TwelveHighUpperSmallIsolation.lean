import Order67TwelveHighUpperIsolation

/-! At independence thirteen the six- and seven-member eight-spoke classes isolate. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective)
open ManyHigh (markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.retained_twelve_refined_counts (c : Context G H) {I : Finset (Fin 67)}
    {u v : Fin 67} (hu : u ∈ eightSpokeHighs G H) (hI : RetainedTwelve G H u v I) :
    (eightSpokeHighs G H).card + spokeDeficitSeven G H I + bareRemainingExcess G H I u + 4 ≤
      2 * (I ∩ eightSpokeHighs G H).card ∧
    spokeDeficitSeven G H I + markedShortage G H I u + bareRemainingExcess G H I u + 5 ≤
      (I ∩ eightSpokeHighs G H).card := by
  have hRetain := hI.retain
  have huI := omitted_of_positive_low_contacts hI.independent (by omega : 0 < bareContacts G (I \ H) u)
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨eight_spoke_highs_subset hu, huI⟩
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI.independent hI.localRow hI.size
  have hSize := hI.size
  have hRef := c.refined_marked_budget hI.independent huOut
  rw [if_pos hu] at hRef
  have hShort := c.refined_marked_budget_with_shortage hI.independent huOut
  exact ⟨by omega, by omega⟩

open Classical in
theorem Context.thirteen_eights_independent_of_six_or_seven (c : Context G H) (hAlpha : G.indepNum = 13)
    (hSmall : (eightSpokeHighs G H).card ≤ 7) : G.IsIndepSet (eightSpokeHighs G H) := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hI13 := hI.card_eq.trans hAlpha
  have hFloor : 95 ≤ effective G I := effective_floor_at_independent_thirteen c.many.no14 hI.isIndepSet hI13
  have hMark := c.refined_unmarked_budget hI.isIndepSet
  have hOne := card_le_card (inter_subset_right : I ∩ eightSpokeHighs G H ⊆ eightSpokeHighs G H)
  have hAll : I ∩ eightSpokeHighs G H = eightSpokeHighs G H :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  exact hI.isIndepSet.mono (coe_subset.mpr fun v hv => (mem_inter.mp (hAll.symm ▸ hv)).1)

open Classical in
theorem Context.retained_twelve_uses_other_eights_of_six_or_seven (c : Context G H)
    (hSix : 6 ≤ (eightSpokeHighs G H).card) (hSeven : (eightSpokeHighs G H).card ≤ 7)
    {I : Finset (Fin 67)} {u v : Fin 67} (hu : u ∈ eightSpokeHighs G H)
    (hI : RetainedTwelve G H u v I) : I ∩ eightSpokeHighs G H = (eightSpokeHighs G H).erase u := by
  have hRetain := hI.retain
  have huI := omitted_of_positive_low_contacts hI.independent (by omega : 0 < bareContacts G (I \ H) u)
  have hRef := (c.retained_twelve_refined_counts hu hI).1
  have hSub : I ∩ eightSpokeHighs G H ⊆ (eightSpokeHighs G H).erase u := fun w hw =>
    mem_erase.mpr ⟨fun h => huI (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
  have hCap := card_le_card hSub
  rw [card_erase_of_mem hu] at hCap
  apply eq_of_subset_of_card_le hSub
  rw [card_erase_of_mem hu]
  omega

open Classical in
theorem Context.non_eight_unique_eight_neighbor_of_six_or_seven (c : Context G H)
    (hSix : 6 ≤ (eightSpokeHighs G H).card) (hSeven : (eightSpokeHighs G H).card ≤ 7)
    {u v w : Fin 67} (hu : u ∈ eightSpokeHighs G H) (hv : v ∈ H) (hw : w ∈ eightSpokeHighs G H)
    (huv : G.Adj u v) (hwv : G.Adj w v) : w = u := by
  by_contra hne
  obtain ⟨I, hI⟩ := c.retained_twelve_from_high_edge hSix hu hv huv
  have hEq := c.retained_twelve_uses_other_eights_of_six_or_seven hSix hSeven hu hI
  have hwI : w ∈ I := (mem_inter.mp (hEq.symm ▸ mem_erase.mpr ⟨hne, hw⟩)).1
  exact hI.independent hwI hI.includes hwv.ne hwv

open Classical in
theorem Context.non_eight_bare_high_cap (c : Context G H) (hSix : 6 ≤ (eightSpokeHighs G H).card)
    {x : Fin 67} (hx : x ∈ H \ eightSpokeHighs G H) :
    bareContacts G H x ≤ 2 + 2 * (7 - spokes G H x) := by
  obtain ⟨hxH, hxA⟩ := mem_sdiff.mp hx
  have hx8 : spokes G H x ≠ 8 := fun h => hxA (mem_filter.mpr ⟨hxH, h⟩)
  have hSpoke := c.many.spokesCap x hxH
  have hCut := bareContacts_partition (G := G) (I := univ) (H := H) x
  rw [univ_inter] at hCut
  change spokes G H x + bareContacts G H x = bareDegree G x at hCut
  have hGrade := c.grade_le_ten_of_six_eights hSix hxH
  by_cases hx7 : spokes G H x = 7
  · have := c.seven_spoke_grade_le_nine_of_six_eights hSix hxH hx7
    omega
  · omega

open Classical in
theorem Context.six_or_seven_eights_no_cross (c : Context G H)
    (hSix : 6 ≤ (eightSpokeHighs G H).card) (hSeven : (eightSpokeHighs G H).card ≤ 7)
    {u v : Fin 67} (hu : u ∈ eightSpokeHighs G H) (hv : v ∈ H \ eightSpokeHighs G H) :
    ¬ G.Adj u v := by
  let A := eightSpokeHighs G H
  change 6 ≤ A.card at hSix
  change A.card ≤ 7 at hSeven
  intro huv
  obtain ⟨hv, hvA⟩ := mem_sdiff.mp hv
  obtain ⟨I, hI⟩ := c.retained_twelve_from_high_edge hSix hu hv huv
  let K := I ∩ A
  let D := I ∩ (H \ A)
  let S := I ∩ H
  let W := (H \ I).erase u
  have hK : K = A.erase u := c.retained_twelve_uses_other_eights_of_six_or_seven hSix hSeven hu hI
  have hKCount : K.card + 1 = A.card := by rw [hK, card_erase_add_one hu]
  have hKS : K ⊆ S := inter_subset_inter Subset.rfl eight_spoke_highs_subset
  have hSD : S \ K = D := by
    ext x
    simp only [S, K, D, mem_sdiff, mem_inter]
    tauto
  have hPart := card_sdiff_add_card_eq_card hKS
  rw [hSD] at hPart
  have hWidth : S.card = 7 := hI.width
  have hvD : v ∈ D := mem_inter.mpr ⟨hI.includes, mem_sdiff.mpr ⟨hv, hvA⟩⟩
  have huOut : u ∈ H \ I := by
    have hQ := hI.retain
    exact mem_sdiff.mpr ⟨eight_spoke_highs_subset hu,
      omitted_of_positive_low_contacts hI.independent (by omega : 0 < bareContacts G (I \ H) u)⟩
  have hW4 : W.card = 4 := by
    have hCut := card_sdiff_add_card_inter H I
    rw [inter_comm H I, c.twelve, hI.width] at hCut
    change ((H \ I).erase u).card = 4
    rw [card_erase_of_mem huOut]
    omega
  have hReach (w : Fin 67) (hw : w ∈ W) : bareContacts G K w ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxK, hwx⟩ := mem_filter.mp hx
    obtain ⟨hyK, hwy⟩ := mem_filter.mp hy
    exact c.non_eight_unique_eight_neighbor_of_six_or_seven hSix hSeven
      (mem_inter.mp hyK).2 (mem_sdiff.mp (mem_of_mem_erase hw)).1 (mem_inter.mp hxK).2 hwy.1.symm hwx.1.symm
  have hNonEightReach (x : Fin 67) (hx : x ∈ D) :
      bareContacts G W x ≤ 2 + 2 * (7 - spokes G H x) := by
    have hSub : bareContacts G W x ≤ bareContacts G H x :=
      card_le_card (filter_subset_filter _ ((erase_subset _ _).trans sdiff_subset))
    exact hSub.trans (c.non_eight_bare_high_cap hSix (mem_inter.mp hx).2)
  have hDSpokes : (∑ x ∈ D, (7 - spokes G H x)) = spokeDeficitSeven G H I := by
    unfold spokeDeficitSeven
    apply sum_subset (inter_subset_inter Subset.rfl sdiff_subset)
    intro x hx hOut
    have hxA : x ∈ A := by
      by_contra hNot
      exact hOut (mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hNot⟩⟩)
    have h8 := (mem_filter.mp hxA).2
    omega
  have hEights := sum_le_sum hReach
  rw [sum_const, smul_eq_mul, hW4] at hEights
  have hOthers := sum_le_sum hNonEightReach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, hDSpokes] at hOthers
  have hCross := sum_sdiff (f := fun x => bareContacts G W x) hKS
  rw [hSD, sum_bareContacts_comm K W] at hCross
  have hDemand := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S W
  rw [sum_bareContacts_comm W S, hW4] at hDemand
  change (∑ x ∈ S, bareContacts G W x) + markedShortage G H I u = _ at hDemand
  have hBudget := (c.retained_twelve_refined_counts hu hI).2
  change spokeDeficitSeven G H I + markedShortage G H I u + bareRemainingExcess G H I u + 5 ≤ K.card at hBudget
  have hShort : markedShortage G H I u = 0 := by omega
  have hCap : D.card * 2 + 2 * spokeDeficitSeven G H I = 4 := by omega
  have hNotBare : ¬ Bare G u v := by
    intro hBare
    have hvu : Bare G v u :=
      ⟨hBare.1.symm, fun ⟨x, hxv, hxu⟩ => hBare.2 ⟨x, hxu, hxv⟩⟩
    have hSub : insert u (W.filter (Bare G v)) ⊆ H.filter (Bare G v) :=
      insert_subset (mem_filter.mpr ⟨eight_spoke_highs_subset hu, hvu⟩)
        (filter_subset_filter _ ((erase_subset _ _).trans sdiff_subset))
    have hLess := card_le_card hSub
    rw [card_insert_of_notMem (fun h => (ne_of_mem_erase (mem_filter.mp h).1) rfl)] at hLess
    change bareContacts G W v + 1 ≤ bareContacts G H v at hLess
    have hStrictV := c.non_eight_bare_high_cap hSix (mem_inter.mp hvD).2
    have hStrict := sum_lt_sum hNonEightReach ⟨v, hvD, by omega⟩
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, hDSpokes] at hStrict
    omega
  have hTri : ∃ w, G.Adj w u ∧ G.Adj w v := by
    by_contra hNo
    exact hNotBare ⟨huv, hNo⟩
  obtain ⟨w, hwu, hwv⟩ := hTri
  have hwH : w ∈ H := by
    by_contra hwOut
    have hwL : w ∈ lows H := mem_sdiff.mpr ⟨mem_univ _, hwOut⟩
    have huw := c.eight_spoke_low_neighbors_bare hSix (eight_spoke_highs_subset hu)
      (mem_filter.mp hu).2 hwL hwu.symm
    exact huw.2 ⟨v, huv.symm, hwv.symm⟩
  have hwI : w ∉ I := fun hwI => hI.independent hwI hI.includes hwv.ne hwv
  have hwW : w ∈ W := mem_erase.mpr ⟨hwu.ne, mem_sdiff.mpr ⟨hwH, hwI⟩⟩
  have hZero : bareContacts G K w = 0 := by
    change (K.filter (Bare G w)).card = 0
    rw [card_eq_zero, filter_eq_empty_iff]
    intro x hx hwx
    have he := c.non_eight_unique_eight_neighbor_of_six_or_seven hSix hSeven hu hwH
      (mem_inter.mp hx).2 hwu.symm hwx.1.symm
    exact (mem_sdiff.mp huOut).2 (he ▸ (mem_inter.mp hx).1)
  have hStrict := sum_lt_sum hReach ⟨w, hwW, by omega⟩
  rw [sum_const, smul_eq_mul, hW4] at hStrict
  omega

open Classical in
theorem Context.six_or_seven_eights_isolated (c : Context G H)
    (hSix : 6 ≤ (eightSpokeHighs G H).card) (hSeven : (eightSpokeHighs G H).card ≤ 7) :
    EightSpokesIsolated G H := by
  let A := eightSpokeHighs G H
  change 6 ≤ A.card at hSix
  change A.card ≤ 7 at hSeven
  intro u hu v hv huv
  obtain ⟨I, hI⟩ := c.retained_twelve_from_high_edge hSix hu hv huv
  let K := I ∩ A
  let D := I ∩ (H \ A)
  let S := I ∩ H
  let W := (H \ I).erase u
  have hK : K = A.erase u := c.retained_twelve_uses_other_eights_of_six_or_seven hSix hSeven hu hI
  have hKCount : K.card + 1 = A.card := by rw [hK, card_erase_add_one hu]
  have hKS : K ⊆ S := inter_subset_inter Subset.rfl eight_spoke_highs_subset
  have hSD : S \ K = D := by
    ext x
    simp only [S, K, D, mem_sdiff, mem_inter]
    tauto
  have hPart := card_sdiff_add_card_eq_card hKS
  rw [hSD] at hPart
  have hWidth : S.card = 7 := hI.width
  have huOut : u ∈ H \ I := by
    have hQ := hI.retain
    exact mem_sdiff.mpr ⟨eight_spoke_highs_subset hu,
      omitted_of_positive_low_contacts hI.independent (by omega : 0 < bareContacts G (I \ H) u)⟩
  have hW4 : W.card = 4 := by
    have hCut := card_sdiff_add_card_inter H I
    rw [inter_comm H I, c.twelve, hI.width] at hCut
    change ((H \ I).erase u).card = 4
    rw [card_erase_of_mem huOut]
    omega
  have hNoA (w : Fin 67) (hw : w ∈ W) : w ∈ H \ A := by
    obtain ⟨hne, hwOut⟩ := mem_erase.mp hw
    obtain ⟨hwH, hwI⟩ := mem_sdiff.mp hwOut
    refine mem_sdiff.mpr ⟨hwH, fun hwA => hwI ?_⟩
    have hwK : w ∈ K := by rw [hK]; exact mem_erase.mpr ⟨hne, hwA⟩
    exact (mem_inter.mp hwK).1
  have hZero (x : Fin 67) (hx : x ∈ K) : bareContacts G W x = 0 := by
    change (W.filter (Bare G x)).card = 0
    rw [card_eq_zero, filter_eq_empty_iff]
    intro w hw hxw
    exact c.six_or_seven_eights_no_cross hSix hSeven (mem_inter.mp hx).2 (hNoA w hw) hxw.1
  have hZeroSum := sum_eq_zero (s := K) hZero
  have hCross := sum_sdiff (f := fun x => bareContacts G W x) hKS
  rw [hSD, hZeroSum, add_zero] at hCross
  have hEach (x : Fin 67) (hx : x ∈ D) : bareContacts G W x ≤ 2 + 2 * (7 - spokes G H x) :=
    (card_le_card (filter_subset_filter _ ((erase_subset _ _).trans sdiff_subset))).trans
      (c.non_eight_bare_high_cap hSix (mem_inter.mp hx).2)
  have hDSpokes : (∑ x ∈ D, (7 - spokes G H x)) = spokeDeficitSeven G H I := by
    unfold spokeDeficitSeven
    apply sum_subset (inter_subset_inter Subset.rfl sdiff_subset)
    intro x hx hOut
    have hxA : x ∈ A := by
      by_contra hNot
      exact hOut (mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hNot⟩⟩)
    simp [(mem_filter.mp hxA).2]
  have hSupply := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, hDSpokes] at hSupply
  have hDemand := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S W
  rw [sum_bareContacts_comm W S, ← hCross, hW4] at hDemand
  change (∑ x ∈ D, bareContacts G W x) + markedShortage G H I u = _ at hDemand
  have hBudget := (c.retained_twelve_refined_counts hu hI).2
  change spokeDeficitSeven G H I + markedShortage G H I u + bareRemainingExcess G H I u + 5 ≤ K.card at hBudget
  omega

#print axioms Context.six_or_seven_eights_isolated

end Erdos151.Order67.TwelveHighUpper
