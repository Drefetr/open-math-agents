import Order67TwelveHighElevenSevenConeGeometry

/-! Purity and ordinary degree restrictions in the grade-eight seven-spoke branch. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private oneContact sum_fiber_sizes swap_two four_clique_absurd
  enlargesIn induced_local_of_no_enlargement swap_one fiber_card_le_two
  induced_incidence_bound ordinaryContacts)
open ElevenHighThirteen (spokes effective bare_grade_spoke_split center_omitted_of_positive_low_bare_contacts)
open ManyHigh (bareRow bare_row_cut markedShortage)
open TwelveHighUpper (sevenSpokeLoss bare_row_low_contacts)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem SevenContext.nonpure_raw_term (c : SevenContext G H) {w : Fin 67}
    (hw : w ∈ H) (hNot : w ∉ pureHighs G H) : bareDegree G w ≤ 7 + (7 - spokes G H w) := by
  have hCap := c.highGrade w hw
  have hs := c.spokesCap w hw
  by_cases h10 : bareDegree G w = 10
  · have := c.tenSpokes w hw h10
    omega
  by_cases h9 : bareDegree G w = 9
  · have hs6 : spokes G H w ≠ 6 := fun he => hNot (mem_filter.mpr ⟨hw, c.grade_nine_six_pure hw h9 he⟩)
    by_cases hs7 : spokes G H w = 7
    · have := c.sevenGrade w hw hs7
      omega
    · omega
  by_cases h8 : bareDegree G w = 8
  · have hs7 : spokes G H w ≠ 7 := fun he => hNot (mem_filter.mpr ⟨hw, c.grade_eight_seven_pure hw h8 he⟩)
    omega
  omega

open Classical in
theorem SevenContext.raw_with_pure_count (c : SevenContext G H) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * I.card + 2 * (I ∩ H).card + sevenSpokeLoss G H I +
      (I ∩ pureHighs G H).card := by
  let P := pureHighs G H
  have hTerm (w : Fin 67) (hw : w ∈ I ∩ H) :
      bareDegree G w ≤ 7 + (7 - spokes G H w) + (if w ∈ P then 1 else 0) := by
    by_cases hwP : w ∈ P
    · have := c.raw_term (mem_inter.mp hw).2
      simp only [hwP, if_true]
      omega
    · simpa [hwP] using c.nonpure_raw_term (mem_inter.mp hw).2 hwP
  have hSum := sum_le_sum hTerm
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hSum
  have hEq : (I ∩ H).filter (· ∈ P) = I ∩ P := by
    ext w
    simp only [mem_filter, mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (mem_filter.mp h.2).1⟩, h.2⟩⟩
  rw [hEq] at hSum
  change _ ≤ (I ∩ H).card * 7 + sevenSpokeLoss G H I + (I ∩ P).card at hSum
  have hRaw := (c.toContext.seven_upper c.spokesCap).many.raw_partition_bound I
  have hCut := card_sdiff_add_card_inter I H
  change _ ≤ _ + (I ∩ P).card
  omega

open Classical in
theorem SevenContext.grade_ten_pure_of_pure_cap (c : SevenContext G H)
    (hPCap : (pureHighs G H).card ≤ 4) {p : Fin 67} (hp : p ∈ H) (hp10 : bareDegree G p = 10) :
    Pure G p := by
  intro x hx
  by_contra hNot
  let B := bareRow G p
  let J := insert x B
  let S := B ∩ H
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ p
  have hB10 : B.card = 10 := hp10
  have hxB : x ∉ B := fun h => hNot (mem_filter.mp h).2
  have hJ : G.IsIndepSet J := indep_insert_of_misses hB (fun w hw h =>
    (mem_filter.mp hw).2.2 ⟨x, hx.symm, h⟩)
  have hJ11 : J.card = 11 := by rw [show J = insert x B from rfl, card_insert_of_notMem hxB, hB10]
  have hLocal := ordinary_local_of_maximum_independent hJ (hJ11.trans c.eleven.symm)
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  have hpJ : p ∉ J := by
    intro h
    rcases mem_insert.mp h with h | h
    · subst x
      exact G.irrefl hx
    · exact G.irrefl (mem_filter.mp h).2.1
  have hMark := (c.toContext.seven_upper c.spokesCap).no_eight_marked_budget c.spokesCap hJ
    (mem_sdiff.mpr ⟨hp, hpJ⟩)
  have hKeep := bare_row_low_contacts (G := G) (H := H) (u := p)
  change spokes G H p ≤ bareContacts G (B \ H) p at hKeep
  have hKeepJ : bareContacts G (B \ H) p ≤ bareContacts G (J \ H) p :=
    card_le_card (filter_subset_filter _ (sdiff_subset_sdiff_left _ (subset_insert x B)))
  have hCut := (bare_row_cut (G := G) (H := H) p).1
  rw [hp10] at hCut
  change S.card + spokes G H p = 10 at hCut
  let T := S.filter (fun w => spokes G H w = 7)
  have hPure (w : Fin 67) (hw : w ∈ T) : w ∈ pureHighs G H := by
    obtain ⟨hwS, hw7⟩ := mem_filter.mp hw
    obtain ⟨hwB, hwH⟩ := mem_inter.mp hwS
    have he := (mem_filter.mp hwB).2
    have hwp : Bare G w p := ⟨he.1.symm, fun ⟨z, hzw, hzp⟩ => he.2 ⟨z, hzp, hzw⟩⟩
    have hPos : 0 < bareContacts G H w := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hwp⟩⟩
    have hGrade := c.sevenGrade w hwH hw7
    have hSplit := bare_grade_spoke_split (G := G) (H := H) w
    exact mem_filter.mpr ⟨hwH, c.grade_eight_seven_pure hwH (by omega) hw7⟩
  have hT4 := (card_le_card hPure).trans hPCap
  have hSSub : S.filter (fun w => spokes G H w ≠ 7) ⊆ (J ∩ H) \ sevenHighs G H := by
    intro w hw
    obtain ⟨hwS, hw7⟩ := mem_filter.mp hw
    obtain ⟨hwB, hwH⟩ := mem_inter.mp hwS
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_insert_of_mem hwB, hwH⟩, fun he => hw7 (mem_filter.mp he).2⟩
  have hLoss := (card_le_card hSSub).trans (c.nonseven_high_count_le_loss J)
  have hPart := card_filter_add_card_filter_not (s := S) (fun w => spokes G H w = 7)
  change T.card + _ = S.card at hPart
  have hij : (S.filter fun w => spokes G H w ≠ 7).card = (S.filter fun a => ¬ spokes G H a = 7).card := rfl
  omega

open Classical in
theorem ConeGeometry.fiber_card_le_five {v p a : Fin 67} (hCone : ConeGeometry G H v p)
    (hG : G.CliqueFree 4) (ha : a ∈ bareRow G v) :
    (fiber G (bareRow G v) (univ \ bareRow G v) a).card ≤ 5 := by
  let A := bareRow G v
  let F := fiber G A (univ \ A) a
  have hPriv (x : Fin 67) (hx : x ∈ F) : OrdinaryPrivateAt G A a x :=
    fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hTri : G.CliqueFreeOn (F : Set (Fin 67)) 3 := by
    intro T hSub hCl
    exact hG _ (hCl.insert (a := a) fun x hx => (hPriv x (hSub hx)).2.1.symm)
  have hInd (T : Finset (Fin 67)) (hSub : T ⊆ F) (hT : G.IsIndepSet T) : T.card ≤ 2 := by
    by_contra! hBig
    obtain ⟨R, hRT, hR3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
    exact hCone.no_triple a ha R hR3 (fun x hx => hPriv x (hSub (hRT hx))) (hT.mono (coe_subset.mpr hRT))
  exact triangleFree_independentTwo_card_le_five hTri hInd

open Classical in
theorem SevenContext.grade_eight_seven_mate_degree_at_least_twelve (c : SevenContext G H)
    {v p : Fin 67} (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (hCone : ConeGeometry G H v p) : 12 ≤ G.degree p := by
  obtain ⟨hD11, hpNot, _, _, hP11⟩ := c.grade_eight_seven_cone_pure_cap hv hv8 hv7 hCone
  by_contra! hBelow
  have hp11 : G.degree p = 11 := by omega
  have hP := hP11 hp11
  let A := bareRow G v
  let O := univ \ A
  let P := pureHighs G H
  let Y := O ∩ (H \ P)
  let F (a : Fin 67) := fiber G A O a
  let N (a : Fin 67) := fiber G A Y a
  have hA8 : A.card = 8 := hv8
  have hpA : p ∈ A := by
    change p ∈ bareRow G v
    rw [hCone.row]
    exact mem_insert_self _ _
  have hCore : A ∩ H = {p} := by
    ext w
    constructor
    · intro h
      exact mem_singleton.mpr (hCone.unique_mate w (mem_inter.mp h).2 (mem_filter.mp (mem_inter.mp h).1).2)
    · intro he
      rw [mem_singleton.mp he]
      exact mem_inter.mpr ⟨hpA, hCone.mate_mem⟩
  have hY : Y = (H.erase p).erase v := by
    ext w
    have hPart : w ∈ A → w ∈ H → w = p := fun ha hh => mem_singleton.mp (hCore ▸ mem_inter.mpr ⟨ha, hh⟩)
    rw [show Y = (univ \ A) ∩ (H \ P) from rfl, show P = {v} from hP]
    simp only [mem_inter, mem_sdiff, mem_univ, true_and, mem_singleton, mem_erase]
    exact ⟨fun h => ⟨h.2.2, fun e => h.1 (e.symm ▸ hpA), h.2.1⟩,
      fun h => ⟨fun he => h.2.1 (hPart he h.2.2), h.2.2, h.1⟩⟩
  have hY10 : Y.card = 10 := by
    rw [hY, card_erase_of_mem (mem_erase.mpr ⟨hCone.mate_bare.1.ne, hv⟩),
      card_erase_of_mem hCone.mate_mem, c.twelve]
  have hPH : P ⊆ H := filter_subset _ _
  have hPure (x : Fin 67) (hx : x ∈ P) : Pure G x := (mem_filter.mp hx).2
  have hWeight (a : Fin 67) (ha : a ∈ A) : 5 * (F a).card ≤ 10 + 3 * (N a).card :=
    (TwelveHighUpper.private_fiber_pure_and_nonpure_bounds c.fourFree hPH hPure
      hCone.mixed_adjacent hCone.no_triple ha).1
  have hNsum : (∑ a ∈ A, (N a).card) = (oneContact G A Y).card := sum_fiber_sizes G A Y
  have hFsum : (∑ a ∈ A, (F a).card) = (oneContact G A O).card := sum_fiber_sizes G A O
  have hNCap : (oneContact G A Y).card ≤ 10 := (card_filter_le _ _).trans (by omega)
  have hInc := hCone.incidence
  change 33 ≤ G.degree p + (oneContact G A O).card at hInc
  have hSum := sum_le_sum hWeight
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hA8] at hSum
  have hNeq : (oneContact G A Y).card = 10 := by omega
  have hFeq : (oneContact G A O).card = 22 := by omega
  have hSumEq : (∑ a ∈ A, 5 * (F a).card) = ∑ a ∈ A, (10 + 3 * (N a).card) := by
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hA8, hNsum, hFsum, hNeq, hFeq]
    norm_num
  have hRowEq := (sum_eq_sum_iff_of_le hWeight).mp hSumEq
  have hYeq : oneContact G A Y = Y := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hIndHigh {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hIH : I ⊆ H) : I.card ≤ 5 := by
    let T := I ∩ Y
    have hOne (a : Fin 67) (ha : a ∈ A) : 5 * ((N a) ∩ I).card ≤ 2 * (N a).card := by
      have hV := hRowEq a ha
      have hNF : N a ⊆ F a := filter_subset_filter _ inter_subset_left
      have hNle := card_le_card hNF
      have hF5 := hCone.fiber_card_le_five c.fourFree ha
      change (F a).card ≤ 5 at hF5
      have hAlt : (N a).card = 0 ∨ (N a).card = 5 := by omega
      rcases hAlt with h0 | h5
      · have h := card_le_card (show N a ∩ I ⊆ N a from inter_subset_left)
        omega
      have hTwo : ((N a) ∩ I).card ≤ 2 := by
        by_contra! hBig
        obtain ⟨R, hRSub, hR3⟩ := exists_subset_card_eq (show 3 ≤ ((N a) ∩ I).card by omega)
        exact hCone.no_triple a ha R hR3 (fun w hw =>
          have hwF := hNF (mem_inter.mp (hRSub hw)).1
          fiber_private hwF (mem_sdiff.mp (mem_filter.mp hwF).1).2)
          (hI.mono (coe_subset.mpr fun w hw => (mem_inter.mp (hRSub hw)).2))
      omega
    have hCover : oneContact G A T = T := by
      ext w
      constructor
      · exact fun hw => (mem_filter.mp hw).1
      · intro hw
        have hwY := (mem_inter.mp hw).2
        rw [← hYeq] at hwY
        exact mem_filter.mpr ⟨hw, (mem_filter.mp hwY).2⟩
    have hFI (a : Fin 67) : N a ∩ I = fiber G A T a := by
      ext w
      simp only [N, T, fiber, mem_inter, mem_filter]
      tauto
    have hSel := sum_le_sum hOne
    rw [← mul_sum, ← mul_sum, hNsum, hNeq] at hSel
    simp only [hFI] at hSel
    rw [sum_fiber_sizes, hCover] at hSel
    have hDiff : I \ Y ⊆ {p,v} := by
      intro w hw
      obtain ⟨hwI, hwY⟩ := mem_sdiff.mp hw
      have hwH := hIH hwI
      rw [hY] at hwY
      by_cases hwp : w = p
      · exact mem_insert.mpr (Or.inl hwp)
      have hwv : w = v := by by_contra he; exact hwY (mem_erase.mpr ⟨he, mem_erase.mpr ⟨hwp, hwH⟩⟩)
      exact mem_insert_of_mem (mem_singleton.mpr hwv)
    have hSmall : (I \ Y).card ≤ 1 := by
      by_contra! hBig
      have hEq := eq_of_subset_of_card_le hDiff ((card_le_two : ({p,v} : Finset (Fin 67)).card ≤ 2).trans hBig)
      have hPInside : p ∈ I := (mem_sdiff.mp (hEq.symm ▸ (mem_insert_self _ _ : p ∈ ({p,v} : Finset (Fin 67))))).1
      have hVInside : v ∈ I := (mem_sdiff.mp (hEq.symm ▸ (mem_insert_of_mem (mem_singleton_self v) : v ∈ ({p,v} : Finset (Fin 67))))).1
      exact hI hVInside hPInside hCone.mate_bare.1.ne hCone.mate_bare.1
    have hSplit := card_sdiff_add_card_inter I Y
    change 5 * (I ∩ Y).card ≤ _ at hSel
    omega
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hI11 := hI.card_eq.trans c.eleven
  have hIInd := hI.isIndepSet
  have hTop := hIndHigh (I := I ∩ H) (hIInd.mono (coe_subset.mpr inter_subset_left)) inter_subset_right
  have hLocal := ordinary_local_of_maximum_independent hIInd (hI11.trans c.eleven.symm)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hIInd hLocal hI11
  have hRaw := c.raw_with_pure_count I
  have hInside : (I ∩ pureHighs G H).card ≤ 1 := by rw [hP]; simpa using card_le_card (inter_subset_right : I ∩ {v} ⊆ {v})
  have hMark := c.unmarked_budget hIInd
  have hExcess := bareDegree_sum_eq_effective_add_excess hIInd
  change (∑ w ∈ I, bareDegree G w) = effective G I + _ at hExcess
  omega

#print axioms SevenContext.grade_ten_pure_of_pure_cap
#print axioms SevenContext.grade_eight_seven_mate_degree_at_least_twelve

end Erdos151.Order67.TwelveHighEleven
