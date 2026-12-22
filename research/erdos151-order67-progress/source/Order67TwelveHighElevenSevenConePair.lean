import Order67TwelveHighElevenSevenConeGrades

/-! A private-pair swap at a low cone anchor forces two new high partners. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private oneContact sum_fiber_sizes swap_two four_clique_absurd
  enlargesIn induced_local_of_no_enlargement swap_one fiber_card_le_two
  induced_incidence_bound ordinaryContacts)
open ElevenHighThirteen (lows spokes effective bare_grade_spoke_split low_bare_contacts_after_enlargement
  step_high_bound center_omitted_of_positive_low_bare_contacts)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (sevenSpokeLoss)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

structure ConePairTen (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67))
    (p x y : Fin 67) (I : Finset (Fin 67)) where
  indep : G.IsIndepSet I
  rank : I.card = 10
  width : (I ∩ H).card = 5
  held : ({p,x,y} : Finset (Fin 67)) ⊆ I ∩ H
  grade_sum : 42 ≤ ∑ w ∈ I ∩ H, bareDegree G w
  loss : sevenSpokeLoss G H I ≤ 6

open Classical in
theorem SevenContext.cone_low_pair_successor (c : SevenContext G H) {v p a x y : Fin 67}
    (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (hCone : ConeGeometry G H v p) (hp8 : bareDegree G p ≤ 8) (hPCap : (pureHighs G H).card ≤ 4)
    (ha : a ∈ bareRow G v) (hap : a ≠ p) (hxH : x ∈ H) (hyH : y ∈ H)
    (hx : OrdinaryPrivateAt G (bareRow G v) a x) (hy : OrdinaryPrivateAt G (bareRow G v) a y)
    (hxy : x ≠ y) (hMiss : ¬ G.Adj x y) (hx9 : bareDegree G x ≤ 9) (hy9 : bareDegree G y ≤ 9) :
    ∃ I, Nonempty (ConePairTen G H p x y I) := by
  let A := bareRow G v
  let C := (lows H).filter (Bare G v)
  let S : Finset (Fin 67) := {p,x,y}
  let J := insert x (insert y (A.erase a))
  have hJsum : (∑ v ∈ insert x (insert y (A.erase a)), bareDegree G v) = ∑ v ∈ J, bareDegree G v := rfl
  have hJeff : effective G (insert x (insert y (A.erase a))) = effective G J := rfl
  have hJcon : bareContacts G (insert x (insert y (A.erase a))) v = bareContacts G J v := rfl
  have hJconH : bareContacts G (insert x (insert y (A.erase a)) \ H) v = bareContacts G (J \ H) v := rfl
  have hJcard : (insert x (insert y (A.erase a)) ∩ H).card = (J ∩ H).card := rfl
  have hp := hCone.mate_mem
  have hpA : p ∈ A := by
    change p ∈ bareRow G v
    rw [hCone.row]
    exact mem_insert_self _ _
  have hXp : x ≠ p := fun h => hx.1 (h.symm ▸ hpA)
  have hYp : y ≠ p := fun h => hy.1 (h.symm ▸ hpA)
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ v
  have hA8 : A.card = 8 := hv8
  have hC7 : C.card = 7 := hv7
  have hCSub : C ⊆ A := by
    intro w hw
    change w ∈ bareRow G v
    rw [hCone.row]
    exact mem_insert_of_mem (by simpa [C] using hw)
  have hOld (w : Fin 67) (hw : w ∈ A) : Bare G v w := (mem_filter.mp hw).2
  have hCLow (w : Fin 67) (hw : w ∈ C) : w ∉ H := (mem_sdiff.mp (mem_filter.mp hw).1).2
  obtain ⟨hJ, hSize⟩ := swap_two hA ha hx hy hxy hMiss
  have hJ9 : J.card = 9 := hSize.trans (by omega)
  have hpJ : p ∈ J := mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hap.symm, hpA⟩))
  have hJS : J ∩ H = S := by
    ext w
    constructor
    · intro hw
      obtain ⟨hwJ, hwH⟩ := mem_inter.mp hw
      rcases mem_insert.mp hwJ with rfl | hm
      · exact mem_insert_of_mem (mem_insert_self _ _)
      rcases mem_insert.mp hm with rfl | hm
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      · exact mem_insert.mpr (Or.inl (hCone.unique_mate w hwH (hOld w (mem_of_mem_erase hm))))
    · intro hw
      rcases mem_insert.mp hw with rfl | hw
      · exact mem_inter.mpr ⟨hpJ, hp⟩
      rcases mem_insert.mp hw with rfl | hw
      · exact mem_inter.mpr ⟨mem_insert_self _ _, hxH⟩
      · rw [mem_singleton.mp hw]
        exact mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), hyH⟩
  have hS3 : S.card = 3 := by simp [S, hXp.symm, hYp.symm, hxy]
  have hWidth : (J ∩ H).card = 3 := by rw [hJS, hS3]
  have hKeep : 6 ≤ bareContacts G (J \ H) v := by
    have hSub : C.erase a ⊆ (J \ H).filter (Bare G v) := fun w hw => mem_filter.mpr ⟨
      mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem
        (mem_erase.mpr ⟨ne_of_mem_erase hw, hCSub (mem_of_mem_erase hw)⟩)), hCLow w (mem_of_mem_erase hw)⟩,
      hOld w (hCSub (mem_of_mem_erase hw))⟩
    have hRetain := card_le_card hSub
    change (C.erase a).card ≤ bareContacts G (J \ H) v at hRetain
    have hErase := pred_card_le_card_erase (s := C) (a := a)
    omega
  have hOne : 1 ≤ bareContacts G (J ∩ H) v := card_pos.mpr ⟨p,
    mem_filter.mpr ⟨mem_inter.mpr ⟨hpJ, hp⟩, hCone.mate_bare⟩⟩
  have hSplit := bareContacts_partition (G := G) (I := J) (H := H) v
  have hNot : ¬ OrdinaryLocal G J := by
    intro hLoc
    have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine c.fourFree c.no14 hJ hLoc hJ9
    have hvJ := center_omitted_of_positive_low_bare_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
    have hCenter := centered_excess hJ hvJ
    have hRaw := (c.toContext.seven_upper c.spokesCap).many.raw_partition_bound J
    have hPart := card_sdiff_add_card_inter J H
    rw [hJS] at hRaw
    have hSum : (∑ w ∈ S, bareDegree G w) = bareDegree G p + bareDegree G x + bareDegree G y := by
      simp [S, hXp.symm, hYp.symm, hxy, Nat.add_assoc]
    rw [hSum] at hRaw
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ hNot
  have hI10 : I.card = 10 := by have := hStep.size; omega
  have hIWidth := step_high_bound (H := H) hStep
  have hKeepI := low_bare_contacts_after_enlargement (H := H) v hStep
  have hTotalI := bare_contacts_sum_partition (G := G) v hStep.lost
  have hLocal : OrdinaryLocal G I := by
    by_contra hNotI
    obtain ⟨K, hK, hNext⟩ := exists_ordinary_enlargement_step hI hNotI
    have hK11 : K.card = 11 := by have := hNext.size; omega
    have hWidthK := step_high_bound (H := H) hNext
    have hKeepK := low_bare_contacts_after_enlargement (H := H) v hNext
    obtain ⟨hMarkK, _⟩ := c.eleven_retained_budget hv hK hK11 (by omega)
    have hLocalK := ordinary_local_of_maximum_independent hK (hK11.trans c.eleven.symm)
    have hFloorK : 74 ≤ effective G K := effective_floor_at_local_eleven c.fourFree c.no14 hK hLocalK hK11
    have hvK := center_omitted_of_positive_low_bare_contacts hK (by omega : 0 < bareContacts G (K \ H) v)
    have hCenter := centered_excess hK hvK
    have hMono : bareContacts G (K \ H) v ≤ bareContacts G K v :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    have hPure := (card_le_card (show K ∩ pureHighs G H ⊆ pureHighs G H from inter_subset_right)).trans hPCap
    have hRaw := c.raw_with_pure_count K
    omega
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hvI := center_omitted_of_positive_low_bare_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hCenter := centered_excess hI hvI
  have hMark := (c.toContext.seven_upper c.spokesCap).no_eight_marked_budget c.spokesCap hI
    (mem_sdiff.mpr ⟨hv, hvI⟩)
  have hRough := c.raw_ten_bound I
  have hQ5 : bareContacts G (I \ H) v = 5 := by
    by_contra hNe
    exact c.no_ten_retaining_six hv hI hI10 (by omega)
  let L := (J \ H).filter (Bare G v)
  have hChain : EnlargementChain J I 1 := .step hStep.size hStep.lost (.refl I)
  have hKeepOld := enlargement_chain_retains_lows hChain (show J ∩ H ⊆ J from inter_subset_left)
    (show L ⊆ J from (filter_subset _ _).trans sdiff_subset) (disjoint_left.mpr fun w hw hwl =>
      (mem_sdiff.mp (mem_filter.mp hwl).1).2 (mem_inter.mp hw).2)
  change bareContacts G (J \ H) v - (1 - ((J ∩ H) \ I).card) ≤ (L ∩ I).card at hKeepOld
  have hRetains : (L ∩ I).card ≤ bareContacts G (I \ H) v := by
    apply card_le_card
    intro w hw
    obtain ⟨hwL, hwI⟩ := mem_inter.mp hw
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwI, (mem_sdiff.mp (mem_filter.mp hwL).1).2⟩, (mem_filter.mp hwL).2⟩
  have hLost : ((J ∩ H) \ I).card = 0 := by omega
  have hSSub : S ⊆ I ∩ H := by
    rw [← hJS]
    exact subset_inter (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)) inter_subset_right
  have hRaw := (c.toContext.seven_upper c.spokesCap).many.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  have hW5 : (I ∩ H).card = 5 := by
    by_contra hNot
    have hW4 : (I ∩ H).card = 4 := by omega
    have hRest : ((I ∩ H) \ S).card = 1 := by rw [card_sdiff_of_subset hSSub, hW4, hS3]
    have hRestRaw : (∑ w ∈ (I ∩ H) \ S, bareDegree G w) ≤ 10 := by
      simpa [hRest] using sum_le_sum (s := (I ∩ H) \ S)
        (fun w hw => c.highGrade w (mem_inter.mp (mem_sdiff.mp hw).1).2)
    have hSplit := sum_sdiff (f := bareDegree G) hSSub
    have hSum : (∑ w ∈ S, bareDegree G w) = bareDegree G p + bareDegree G x + bareDegree G y := by
      simp [S, hXp.symm, hYp.symm, hxy, Nat.add_assoc]
    omega
  exact ⟨I, ⟨⟨hI, hI10, hW5, hSSub, by omega, by omega⟩⟩⟩

open Classical in
theorem ConePairTen.new_partners {p x y : Fin 67} {I : Finset (Fin 67)}
    (h : ConePairTen G H p x y I) (hpx : p ≠ x) (hpy : p ≠ y) (hxy : x ≠ y) :
    ∃ a b, a ≠ b ∧ a ∈ (I ∩ H) \ {p,x,y} ∧ b ∈ (I ∩ H) \ {p,x,y} ∧
      bareDegree G p + bareDegree G x + bareDegree G y + bareDegree G a + bareDegree G b =
        ∑ w ∈ I ∩ H, bareDegree G w ∧
      (7 - spokes G H p) + (7 - spokes G H x) + (7 - spokes G H y) +
        (7 - spokes G H a) + (7 - spokes G H b) = sevenSpokeLoss G H I := by
  let S : Finset (Fin 67) := {p,x,y}
  have hSSub : S ⊆ I ∩ H := h.held
  have hS3 : S.card = 3 := by simp [S, hpx, hpy, hxy]
  have hRest : ((I ∩ H) \ S).card = 2 := by rw [card_sdiff_of_subset hSSub, h.width, hS3]
  obtain ⟨a, b, hne, hEq⟩ := card_eq_two.mp hRest
  have ha : a ∈ (I ∩ H) \ S := by rw [hEq]; exact mem_insert_self _ _
  have hb : b ∈ (I ∩ H) \ S := by rw [hEq]; exact mem_insert_of_mem (mem_singleton_self _)
  refine ⟨a, b, hne, ha, hb, ?_, ?_⟩
  · have hSplit := sum_sdiff (f := bareDegree G) hSSub
    rw [hEq] at hSplit
    simpa [S, hpx, hpy, hxy, hne, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using hSplit
  · have hSplit := sum_sdiff (f := fun w => 7 - spokes G H w) hSSub
    rw [hEq] at hSplit
    simpa [sevenSpokeLoss, S, hpx, hpy, hxy, hne, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using hSplit

#print axioms SevenContext.cone_low_pair_successor
#print axioms ConePairTen.new_partners

end Erdos151.Order67.TwelveHighEleven
