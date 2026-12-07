import Order67TwelveHighTenSixBudget
import Order67DominatingEightPrivate
import Order67AtMostFiveHighCommon
import Order67TenHighNineLedger
import Order67TenAnchorLinkCaps
import Order67TwelveHighTwelveNoEightMixedWeights
import Order67TwelveHighTwelveNoEight
import Order67TwelveHighUpperRefinedBudget
import Order67ResidualDensity

/-! The twelve-high rank-ten closing argument when all bare degrees are at most eight. -/


/- Low neighborhoods after the twelve-high, independence-ten branch reaches bare grade eight. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective step_high_bound low_bare_contacts_after_enlargement)
open AtMostFiveHigh (ordinaryContacts oneContact fiber fiber_private sum_fiber_sizes induced_incidence_bound)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.six_low_degree_le_thirteen (c : Context G H) (v : Fin 67) : G.degree v ≤ 13 := by
  simpa using c.many.no14 (G.neighborFinset v)
    (Erdos151.Pack_Clique151Pivot_good_neighborhood G c.many.fourFree v)

open Classical in
theorem Context.six_low_count (c : Context G H) : (lows H).card = 55 := by
  simp [lows, card_sdiff, c.twelve]

open Classical in
theorem Context.six_low_no_ten_width_four (c : Context G H) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hSize : I.card = 10) (hWidth : (I ∩ H).card ≤ 4) : False := by
  have hFloor : 63 ≤ effective G I := c.local_ten_floor hI hSize
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCap := independent_bare_sum_high_low_cap c.many.lowGrade (I := I) (r := 8) (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem Context.six_low_no_nine_width_two (c : Context G H) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hSize : I.card = 9) (hWidth : (I ∩ H).card ≤ 2) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNo
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNo
    have hJSize := hStep.size
    have hJWidth := step_high_bound (H := H) hStep
    exact c.six_low_no_ten_width_four hGrade hJ (by omega) (by omega)
  have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.many.fourFree c.many.no14 hI hLocal hSize
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCap := independent_bare_sum_high_low_cap c.many.lowGrade (I := I) (r := 8) (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem Context.six_low_no_ordinary_local_eight_with_five_contacts (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hSize : I.card = 8)
    (hLocal : OrdinaryLocal G I) (huI : u ∉ I) (hKeep : 5 ≤ ordinaryContacts G I u) : False := by
  have hCount := ordinary_private_card_add_degree_sum hI hLocal.1
  have hPrivate := ordinary_private_budget_of_local (P := ∅) c.many.fourFree hLocal (empty_subset _) (by simp)
  have hDegrees : (∑ v ∈ I, G.degree v) ≤ 104 := by
    simpa [hSize] using sum_le_sum (s := I) (g := fun _ => 13) (fun v _ => c.six_low_degree_le_thirteen v)
  have hExtra := single_le_sum (s := univ \ I) (f := fun w => (I.filter (G.Adj w)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  change ordinaryContacts G I u - 2 ≤ _ at hExtra
  rw [hSize] at hCount
  simp only [card_empty, add_zero, hSize] at hPrivate
  omega

open Classical in
theorem Context.six_low_no_low_eight_retaining_five (c : Context G H)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ H) (hI : G.IsIndepSet I) (hSize : I.card = 8)
    (hLow : I ⊆ lows H) (hKeep : 5 ≤ bareContacts G I u) : False := by
  have huI : u ∉ I := fun h => (mem_sdiff.mp (hLow h)).2 hu
  have hLocal : OrdinaryLocal G I := by
    by_contra hNo
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNo
    have hJSize := hStep.size
    have hJWidth := step_high_bound (H := H) hStep
    have hIWidth : (I ∩ H).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv =>
      (mem_sdiff.mp (hLow (mem_inter.mp hv).1)).2 (mem_inter.mp hv).2)
    exact c.six_low_no_nine_width_two hGrade hJ (by omega) (by omega)
  have hBoth : bareContacts G I u ≤ ordinaryContacts G I u := card_le_card fun v hv =>
    mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩
  exact c.six_low_no_ordinary_local_eight_with_five_contacts hI hSize hLocal huI (hKeep.trans hBoth)

open Classical in
noncomputable def sixLowRow (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (u : Fin 67) : Finset (Fin 67) :=
  (lows H).filter (Bare G u)

open Classical in
noncomputable def sixLowMeetingHighs (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (u : Fin 67) : Finset (Fin 67) :=
  (H.erase u).filter fun v => 0 < ordinaryContacts G (sixLowRow G H u) v

open Classical in
theorem six_low_retained_card_le_bare_contacts {I : Finset (Fin 67)} {u : Fin 67} :
    (sixLowRow G H u ∩ I).card ≤ bareContacts G I u := card_le_card fun _ hv =>
  mem_filter.mpr ⟨(mem_inter.mp hv).2, (mem_filter.mp (mem_inter.mp hv).1).2⟩

open Classical in
theorem Context.six_low_missed_highs_of_low_seven_clique (c : Context G H)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8) {I : Finset (Fin 67)} (hI : G.IsIndepSet I)
    (hSize : I.card = 7) (hLow : I ⊆ lows H) :
    G.IsClique ((H.filter (fun v => ordinaryContacts G I v = 0)) : Set (Fin 67)) := by
  intro v hv w hw hne
  by_contra hNo
  have hMiss {x : Fin 67} (hx : ordinaryContacts G I x = 0) (y : Fin 67) (hy : y ∈ I) : ¬ G.Adj x y := by
    intro hEdge
    have hPos : 0 < ordinaryContacts G I x := card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hEdge⟩⟩
    omega
  obtain ⟨hvH, hv0⟩ := mem_filter.mp hv
  obtain ⟨hwH, hw0⟩ := mem_filter.mp hw
  have hvI : v ∉ I := fun h => (mem_sdiff.mp (hLow h)).2 hvH
  have hwI : w ∉ I := fun h => (mem_sdiff.mp (hLow h)).2 hwH
  let J := insert v (insert w I)
  have hJ : G.IsIndepSet J := indep_insert_of_misses (indep_insert_of_misses hI (hMiss hw0)) (fun x hx =>
    (mem_insert.mp hx).elim (fun he => he.symm ▸ hNo) (hMiss hv0 x))
  have hJ9 : J.card = 9 := by
    change (insert v (insert w I)).card = 9
    rw [card_insert_of_notMem (fun h => (mem_insert.mp h).elim hne hvI), card_insert_of_notMem hwI, hSize]
  have hSub : J ∩ H ⊆ {v, w} := by
    intro x hx
    obtain ⟨hxJ, hxH⟩ := mem_inter.mp hx
    rcases mem_insert.mp hxJ with hxv | hxJ
    · exact mem_insert.mpr (Or.inl hxv)
    exact mem_insert_of_mem (mem_singleton.mpr ((mem_insert.mp hxJ).resolve_right (fun h => (mem_sdiff.mp (hLow h)).2 hxH)))
  have hWidth : (J ∩ H).card ≤ 2 := (card_le_card hSub).trans ((card_insert_le _ _).trans (by simp))
  exact c.six_low_no_nine_width_two hGrade hJ hJ9 hWidth

open Classical in
theorem six_low_degree_sum_split (G : SimpleGraph (Fin 67)) (H I : Finset (Fin 67)) :
    (∑ v ∈ I, ordinaryContacts G (lows H) v) + (∑ v ∈ H, ordinaryContacts G I v) = ∑ v ∈ I, G.degree v := by
  rw [← sum_ordinary_contacts_comm I H, ← sum_add_distrib]
  exact sum_congr rfl (fun v _ => ordinary_degree_high_low_partition G H v)

open Classical in
theorem Context.six_spoke_low_row_dominates (c : Context G H)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8) {u : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6) :
    ∀ x ∈ lows H \ sixLowRow G H u, 0 < ordinaryContacts G (sixLowRow G H u) x := by
  let C := sixLowRow G H u
  let L := lows H
  have hC6 : C.card = 6 := hu6
  have hCL : C ⊆ L := filter_subset _ _
  have hC : G.IsIndepSet C := bareNeighbors_independent G L u
  intro x hx
  by_contra hNo
  have hxC := (mem_sdiff.mp hx).2
  have hMiss (v : Fin 67) (hv : v ∈ C) : ¬ G.Adj x v := by
    intro hEdge
    have hPos : 0 < ordinaryContacts G C x := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hEdge⟩⟩
    exact hNo hPos
  let I := insert x C
  have hI : G.IsIndepSet I := indep_insert_of_misses hC hMiss
  have hI7 : I.card = 7 := by change (insert x C).card = 7; rw [card_insert_of_notMem hxC, hC6]
  have hIL : I ⊆ L := insert_subset (mem_sdiff.mp hx).1 hCL
  have hNoSwap : ¬ AtMostFiveHigh.enlargesIn G I L := by
    rintro ⟨J, hJL, hJ, hJSize, hLost⟩
    have hDiff : C \ J ⊆ I \ J := fun v hv => mem_sdiff.mpr
      ⟨mem_insert_of_mem (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩
    have hDrop := (card_le_card hDiff).trans hLost
    have hCut := card_sdiff_add_card_inter C J
    have hRet : (C ∩ J).card ≤ bareContacts G J u := six_low_retained_card_le_bare_contacts (H := H)
    exact c.six_low_no_low_eight_retaining_five hGrade hu hJ (by omega) hJL (by omega)
  obtain ⟨hDom, hFib⟩ := AtMostFiveHigh.induced_local_of_no_enlargement hI hIL hNoSwap
  have hCap (a : Fin 67) (ha : a ∈ I) : (fiber G I (L \ I) a).card ≤ 2 :=
    AtMostFiveHigh.fiber_card_le_two c.many.fourFree (hFib a ha)
  have hPrivate := sum_le_sum hCap
  rw [sum_fiber_sizes, sum_const, smul_eq_mul, hI7] at hPrivate
  have hLow := induced_incidence_bound hI hIL hDom
  change 2 * (L.card - I.card) ≤ _ at hLow
  rw [show L.card = 55 from c.six_low_count, hI7] at hLow
  let W := H.filter fun v => ordinaryContacts G I v = 0
  let V := H.filter fun v => ¬ ordinaryContacts G I v = 0
  have hClique : G.IsClique (W : Set (Fin 67)) := c.six_low_missed_highs_of_low_seven_clique hGrade hI hI7 hIL
  have hW3 : W.card ≤ 3 := by
    by_contra! hLarge
    obtain ⟨T, hT, hT4⟩ := exists_subset_card_eq (show 4 ≤ W.card by omega)
    exact c.many.fourFree _ ⟨hClique.subset (coe_subset.mpr hT), hT4⟩
  have hPart := card_filter_add_card_filter_not (s := H) (fun v => ordinaryContacts G I v = 0)
  change W.card + V.card = H.card at hPart
  rw [c.twelve] at hPart
  have hU : 6 ≤ ordinaryContacts G I u := by
    have hSub : C ⊆ I.filter (G.Adj u) := fun v hv => mem_filter.mpr
      ⟨mem_insert_of_mem hv, (mem_filter.mp hv).2.1⟩
    exact hC6.symm.le.trans (card_le_card hSub)
  have huV : u ∈ V := mem_filter.mpr ⟨hu, by omega⟩
  have hEach (v : Fin 67) (hv : v ∈ V.erase u) : 1 ≤ ordinaryContacts G I v := by
    have hNZ := (mem_filter.mp (mem_of_mem_erase hv)).2
    omega
  have hCross := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem huV] at hCross
  have hAdd := sum_erase_add V (ordinaryContacts G I) huV
  have hSum := sum_le_sum_of_subset_of_nonneg (f := ordinaryContacts G I)
    (show V ⊆ H from filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hDegrees : (∑ v ∈ I, G.degree v) ≤ 91 := by
    simpa [hI7] using sum_le_sum (s := I) (g := fun _ => 13) (fun v _ => c.six_low_degree_le_thirteen v)
  have hSplit := six_low_degree_sum_split G H I
  change (∑ v ∈ I, ordinaryContacts G L v) + _ = _ at hSplit
  omega

open Classical in
private theorem Context.six_low_row_private_fiber_cap (c : Context G H)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8) {u a : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6)
    (ha : a ∈ sixLowRow G H u) : (fiber G (sixLowRow G H u) (lows H \ sixLowRow G H u) a).card ≤ 5 := by
  let C := sixLowRow G H u
  let L := lows H
  let F := fiber G C (L \ C) a
  have hC6 : C.card = 6 := hu6
  have hCL : C ⊆ L := filter_subset _ _
  have hC : G.IsIndepSet C := bareNeighbors_independent G L u
  have hPr (x : Fin 67) (hx : x ∈ F) : OrdinaryPrivateAt G C a x :=
    fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hFree : G.CliqueFreeOn (F : Set (Fin 67)) 3 := by
    intro T hT hThree
    exact c.many.fourFree _ (hThree.insert (a := a) (fun x hx => (hPr x (hT hx)).2.1.symm))
  have hSmall (T : Finset (Fin 67)) (hT : T ⊆ F) (hTI : G.IsIndepSet T) : T.card ≤ 2 := by
    by_contra! hLarge
    obtain ⟨D, hDT, hD3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
    have hDF := hDT.trans hT
    let J := C.erase a ∪ D
    have hDis : Disjoint (C.erase a) D := Finset.disjoint_left.mpr fun x hx hxD =>
      (hPr x (hDF hxD)).1 (mem_of_mem_erase hx)
    have hJ : G.IsIndepSet J := by
      intro x hx y hy hne
      rcases mem_union.mp hx with hxC | hxD <;> rcases mem_union.mp hy with hyC | hyD
      · exact hC (mem_of_mem_erase hxC) (mem_of_mem_erase hyC) hne
      · exact fun h => (hPr y (hDF hyD)).2.2 x (mem_of_mem_erase hxC) (ne_of_mem_erase hxC) h.symm
      · exact (hPr x (hDF hxD)).2.2 y (mem_of_mem_erase hyC) (ne_of_mem_erase hyC)
      · exact hTI (hDT hxD) (hDT hyD) hne
    have hJL : J ⊆ L := union_subset ((erase_subset _ _).trans hCL) (fun _ hx =>
      (mem_sdiff.mp (mem_filter.mp (hDF hx)).1).1)
    have hJ8 : J.card = 8 := by
      change (C.erase a ∪ D).card = 8
      rw [card_union_of_disjoint hDis, card_erase_of_mem ha, hC6, hD3]
    have hSub : C.erase a ⊆ C ∩ J := fun x hx => mem_inter.mpr ⟨mem_of_mem_erase hx, mem_union_left _ hx⟩
    have hKeep := (card_le_card hSub).trans (six_low_retained_card_le_bare_contacts (G := G) (H := H) (I := J) (u := u))
    rw [card_erase_of_mem ha, hC6] at hKeep
    exact c.six_low_no_low_eight_retaining_five hGrade hu hJ hJ8 hJL (by omega)
  exact triangleFree_independentTwo_card_le_five hFree hSmall

open Classical in
theorem Context.six_spoke_low_row_counts (c : Context G H)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8) {u : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6) :
    let C := sixLowRow G H u
    let X := sixLowMeetingHighs G H u
    (oneContact G C (lows H \ C)).card ≤ 30 ∧ 26 + X.card ≤ (oneContact G C (lows H \ C)).card := by
  let C := sixLowRow G H u
  let X := sixLowMeetingHighs G H u
  let L := lows H
  have hC6 : C.card = 6 := hu6
  have hCL : C ⊆ L := filter_subset _ _
  have hC : G.IsIndepSet C := bareNeighbors_independent G L u
  have hDom := c.six_spoke_low_row_dominates hGrade hu hu6
  have hLow := induced_incidence_bound hC hCL hDom
  change 2 * (L.card - C.card) ≤ _ at hLow
  rw [show L.card = 55 from c.six_low_count, hC6] at hLow
  have hDegrees : (∑ v ∈ C, G.degree v) ≤ 78 := by
    simpa [hC6] using sum_le_sum (s := C) (g := fun _ => 13) (fun v _ => c.six_low_degree_le_thirteen v)
  have hSplit := six_low_degree_sum_split G H C
  change (∑ v ∈ C, ordinaryContacts G L v) + _ = _ at hSplit
  have huNo : u ∉ X := fun h => (ne_of_mem_erase (mem_filter.mp h).1) rfl
  have hXH : X ⊆ H := (filter_subset _ _).trans (erase_subset _ _)
  have hU : ordinaryContacts G C u = 6 := by
    change (C.filter (G.Adj u)).card = 6
    have hAll (v : Fin 67) (hv : v ∈ C) : G.Adj u v := (mem_filter.mp hv).2.1
    rw [filter_eq_self.mpr hAll, hC6]
  have hCross (v : Fin 67) (hv : v ∈ X) : 1 ≤ ordinaryContacts G C v := (mem_filter.mp hv).2
  have hSum := sum_le_sum hCross
  rw [sum_const, smul_eq_mul, mul_one] at hSum
  have hExtra := sum_le_sum_of_subset_of_nonneg (f := ordinaryContacts G C) (insert_subset hu hXH)
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert huNo, hU] at hExtra
  have hCap := sum_le_sum (s := C) (g := fun _ => 5) (fun a ha => c.six_low_row_private_fiber_cap hGrade hu hu6 ha)
  rw [sum_fiber_sizes, sum_const, smul_eq_mul, hC6] at hCap
  change (oneContact G C (L \ C)).card ≤ 30 at hCap
  change (oneContact G C (L \ C)).card ≤ 30 ∧ 26 + X.card ≤ (oneContact G C (L \ C)).card
  omega

open Classical in
theorem Context.six_spoke_low_missed_pair_bound (c : Context G H)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8) {u v w : Fin 67} (hu6 : spokes G H u = 6)
    (hv : v ∈ H \ insert u (sixLowMeetingHighs G H u)) (hw : w ∈ H \ insert u (sixLowMeetingHighs G H u))
    (hne : v ≠ w) (hNonedge : ¬ G.Adj v w) :
    (oneContact G (sixLowRow G H u) (lows H \ sixLowRow G H u)).card ≤
      12 + ordinaryContacts G (lows H) v + ordinaryContacts G (lows H) w := by
  let C := sixLowRow G H u
  let X := sixLowMeetingHighs G H u
  let L := lows H
  let U := L \ C
  let D := U.filter (fun x => ¬G.Adj v x ∧ ¬G.Adj w x)
  have hC6 : C.card = 6 := hu6
  have hCL : C ⊆ L := filter_subset _ _
  have hC : G.IsIndepSet C := bareNeighbors_independent G L u
  have hMiss (p : Fin 67) (hp : p ∈ H \ insert u X) (x : Fin 67) (hx : x ∈ C) : ¬ G.Adj p x := by
    intro hEdge
    have hPos : 0 < ordinaryContacts G C p := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hEdge⟩⟩
    have hpNe : p ≠ u := fun h => (mem_sdiff.mp hp).2 (mem_insert.mpr (Or.inl h))
    have hpX : p ∈ X := mem_filter.mpr ⟨mem_erase.mpr ⟨hpNe, (mem_sdiff.mp hp).1⟩, hPos⟩
    exact (mem_sdiff.mp hp).2 (mem_insert_of_mem hpX)
  have hCap (a : Fin 67) (ha : a ∈ C) : (fiber G C D a).card ≤ 2 := by
    apply AtMostFiveHigh.fiber_card_le_two c.many.fourFree
    intro x hx y hy hxy
    by_contra hNo
    have hxD := (mem_filter.mp hx).1
    have hyD := (mem_filter.mp hy).1
    obtain ⟨hxU, hvx, hwx⟩ := mem_filter.mp hxD
    obtain ⟨hyU, hvy, hwy⟩ := mem_filter.mp hyD
    let K := insert x (insert y (C.erase a))
    obtain ⟨hK, hKSize⟩ := AtMostFiveHigh.swap_two hC ha
      (fiber_private hx (mem_sdiff.mp hxU).2) (fiber_private hy (mem_sdiff.mp hyU).2) hxy hNo
    have hKL : K ⊆ L := insert_subset (mem_sdiff.mp hxU).1
      (insert_subset (mem_sdiff.mp hyU).1 ((erase_subset _ _).trans hCL))
    have hK7 : K.card = 7 := hKSize.trans (by omega)
    have hV (z : Fin 67) (hz : z ∈ K) : ¬ G.Adj v z := (mem_insert.mp hz).elim (fun h => h.symm ▸ hvx)
      (fun h => (mem_insert.mp h).elim (fun he => he.symm ▸ hvy) (fun hzC => hMiss v hv z (mem_of_mem_erase hzC)))
    have hW (z : Fin 67) (hz : z ∈ K) : ¬ G.Adj w z := (mem_insert.mp hz).elim (fun h => h.symm ▸ hwx)
      (fun h => (mem_insert.mp h).elim (fun he => he.symm ▸ hwy) (fun hzC => hMiss w hw z (mem_of_mem_erase hzC)))
    let J := insert v (insert w K)
    have hJ : G.IsIndepSet J := indep_insert_of_misses (indep_insert_of_misses hK hW) (fun z hz =>
      (mem_insert.mp hz).elim (fun h => h.symm ▸ hNonedge) (hV z))
    have hvK : v ∉ K := fun h => (mem_sdiff.mp (hKL h)).2 (mem_sdiff.mp hv).1
    have hwK : w ∉ K := fun h => (mem_sdiff.mp (hKL h)).2 (mem_sdiff.mp hw).1
    have hJ9 : J.card = 9 := by
      change (insert v (insert w K)).card = 9
      rw [card_insert_of_notMem (fun h => (mem_insert.mp h).elim hne hvK), card_insert_of_notMem hwK, hK7]
    have hSub : J ∩ H ⊆ {v, w} := by
      intro z hz
      obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
      rcases mem_insert.mp hzJ with h | h
      · exact mem_insert.mpr (Or.inl h)
      exact mem_insert_of_mem (mem_singleton.mpr ((mem_insert.mp h).resolve_right (fun hm => (mem_sdiff.mp (hKL hm)).2 hzH)))
    have hWidth : (J ∩ H).card ≤ 2 := (card_le_card hSub).trans ((card_insert_le _ _).trans (by simp))
    exact c.six_low_no_nine_width_two hGrade hJ hJ9 hWidth
  have hD12 := sum_le_sum hCap
  rw [sum_fiber_sizes, sum_const, smul_eq_mul, hC6] at hD12
  let Y := L.filter (G.Adj v)
  let Z := L.filter (G.Adj w)
  have hSub : oneContact G C U ⊆ (oneContact G C D ∪ Y) ∪ Z := by
    intro x hx
    obtain ⟨hxU, hxOne⟩ := mem_filter.mp hx
    by_cases hvx : G.Adj v x
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp hxU).1, hvx⟩))
    by_cases hwx : G.Adj w x
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp hxU).1, hwx⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hxU, hvx, hwx⟩, hxOne⟩))
  have hCount := (card_le_card hSub).trans (card_union_le _ _)
  have hSmall := card_union_le (oneContact G C D) Y
  change (oneContact G C U).card ≤ 12 + Y.card + Z.card
  omega

#print axioms Context.six_spoke_low_row_dominates
#print axioms Context.six_spoke_low_row_counts
#print axioms Context.six_spoke_low_missed_pair_bound

end Erdos151.Order67.TwelveHighTen



/- No six-spoke high has bare grade eight in the twelve-high rank-ten branch. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective step_high_bound)
open AtMostFiveHigh (ordinaryContacts oneContact)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem bare_contact_drop_at_most_one {I J : Finset (Fin 67)} (u : Fin 67)
    (hStep : OrdinaryEnlargementStep G I J) : bareContacts G I u - 1 ≤ bareContacts G J u := by
  let R := I.filter (Bare G u)
  have hSub : R \ J ⊆ I \ J := fun v hv => mem_sdiff.mpr
    ⟨(mem_filter.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp hv).2⟩
  have hDrop := (card_le_card hSub).trans hStep.lost
  have hCut := card_sdiff_add_card_inter R J
  have hKeep : R ∩ J ⊆ J.filter (Bare G u) := fun v hv =>
    mem_filter.mpr ⟨(mem_inter.mp hv).2, (mem_filter.mp (mem_inter.mp hv).1).2⟩
  have hLe := card_le_card hKeep
  change (R ∩ J).card ≤ bareContacts G J u at hLe
  change R.card - 1 ≤ bareContacts G J u
  omega

open Classical in
theorem Context.six_low_no_ten_width_five_retaining_six_bare (c : Context G H)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (hWidth : (I ∩ H).card ≤ 5)
    (hKeep : 6 ≤ bareContacts G I u) : False := by
  have huI : u ∉ I := by
    intro huI
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < bareContacts G I u by omega)
    obtain ⟨hvI, huv⟩ := mem_filter.mp hv
    exact hI huI hvI huv.1.ne huv.1
  have hFloor : 63 ≤ effective G I := c.local_ten_floor hI hSize
  have hCenter := TwelveHighUpper.centered_raw_bound hI huI
  have hCap := independent_bare_sum_high_low_cap c.many.lowGrade (I := I) (r := 8) (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
private theorem Context.six_low_no_nine_width_three_retaining_seven_bare (c : Context G H)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (hWidth : (I ∩ H).card ≤ 3)
    (hKeep : 7 ≤ bareContacts G I u) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNo
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNo
    have hJSize := hStep.size
    have hJWidth := step_high_bound (H := H) hStep
    have hJKeep := bare_contact_drop_at_most_one u hStep
    exact c.six_low_no_ten_width_five_retaining_six_bare hGrade (u := u) hJ (by omega) (by omega) (by omega)
  have huI : u ∉ I := by
    intro huI
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < bareContacts G I u by omega)
    obtain ⟨hvI, huv⟩ := mem_filter.mp hv
    exact hI huI hvI huv.1.ne huv.1
  have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.many.fourFree c.many.no14 hI hLocal hSize
  have hCenter := TwelveHighUpper.centered_raw_bound hI huI
  have hCap := independent_bare_sum_high_low_cap c.many.lowGrade (I := I) (r := 8) (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
private theorem Context.six_low_raw_with_two_grade_seven (c : Context G H)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8) {I T : Finset (Fin 67)} (hT : T ⊆ I ∩ H)
    (hT2 : T.card = 2) (hSmall : ∀ v ∈ T, bareDegree G v ≤ 7) :
    (∑ v ∈ I, bareDegree G v) + 2 ≤ 5 * I.card + 3 * (I ∩ H).card := by
  have hSum := sum_sdiff (f := bareDegree G) hT
  have hSep := card_sdiff_add_card_eq_card hT
  have hLo := sum_le_sum (s := T) (g := fun _ => 7) hSmall
  have hHi := sum_le_sum (s := (I ∩ H) \ T) (g := fun _ => 8)
    (fun v hv => hGrade v (mem_inter.mp (mem_sdiff.mp hv).1).2)
  rw [sum_const, smul_eq_mul, hT2] at hLo
  rw [sum_const, smul_eq_mul] at hHi
  have hRaw := c.many.raw_partition_bound I
  have hCut := card_sdiff_add_card_inter I H
  omega

open Classical in
private theorem Context.six_low_no_nine_retaining_seven_with_two_grade_seven (c : Context G H)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8) {I T : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (hWidth : (I ∩ H).card ≤ 4)
    (hKeep : 7 ≤ bareContacts G I u) (hT : T ⊆ I ∩ H) (hT2 : T.card = 2)
    (hSmall : ∀ v ∈ T, bareDegree G v ≤ 7) : False := by
  have huI : u ∉ I := by
    intro huI
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < bareContacts G I u by omega)
    obtain ⟨hvI, huv⟩ := mem_filter.mp hv
    exact hI huI hvI huv.1.ne huv.1
  have hNo : ¬ OrdinaryLocal G I := by
    intro hLocal
    have hRaw := c.six_low_raw_with_two_grade_seven hGrade hT hT2 hSmall
    have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.many.fourFree c.many.no14 hI hLocal hSize
    have hCenter := TwelveHighUpper.centered_raw_bound hI huI
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNo
  have hJ10 := hStep.size.trans (by rw [hSize])
  have hJKeep := bare_contact_drop_at_most_one u hStep
  have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
  have hJWidth := enlargement_chain_high_count (H := H) hChain
  have hJ6 : (J ∩ H).card = 6 := by
    by_contra hNot
    exact c.six_low_no_ten_width_five_retaining_six_bare hGrade (u := u) hJ hJ10 (by omega) (by omega)
  have hRet : I ∩ H ⊆ J := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have hTJ : T ⊆ J ∩ H := fun v hv => mem_inter.mpr ⟨hRet (hT hv), (mem_inter.mp (hT hv)).2⟩
  have huJ : u ∉ J := by
    intro huJ
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < bareContacts G J u by omega)
    obtain ⟨hvJ, huv⟩ := mem_filter.mp hv
    exact hJ huJ hvJ huv.1.ne huv.1
  have hFloor : 63 ≤ effective G J := c.local_ten_floor hJ hJ10
  have hCenter := TwelveHighUpper.centered_raw_bound hJ huJ
  have hRaw := c.six_low_raw_with_two_grade_seven hGrade hTJ hT2 hSmall
  omega

open Classical in
theorem Context.six_low_six_spoke_grade_le_seven (c : Context G H)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    (hEightDegree : ∀ v ∈ H, bareDegree G v = 8 → G.degree v ≤ 10)
    {u : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6) : bareDegree G u ≤ 7 := by
  by_contra! hMore
  have hCap := hGrade u hu
  have hu8 : bareDegree G u = 8 := by omega
  let A := bareRow G u
  let S := A ∩ H
  let O := univ \ A
  have hA8 : A.card = 8 := hu8
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ u
  have hOld (v : Fin 67) (hv : v ∈ A) : Bare G u v := (mem_filter.mp hv).2
  have huA : u ∉ A := fun h => G.irrefl (hOld u h).1
  have hS2 : S.card = 2 := by
    have hSplit := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hSplit
    omega
  have hRetain {B J : Finset (Fin 67)} (hBA : B ⊆ A) (hBJ : B ⊆ J) : B.card ≤ bareContacts G J u :=
    card_le_card (show B ⊆ J.filter (Bare G u) from fun v hv => mem_filter.mpr ⟨hBJ hv, hOld v (hBA hv)⟩)
  have hDom (x : Fin 67) (hx : x ∉ A) : ∃ a ∈ A, G.Adj x a := by
    by_contra! hMiss
    let J := insert x A
    have hJ : G.IsIndepSet J := indep_insert_of_misses hA hMiss
    have hJ9 : J.card = 9 := by change (insert x A).card = 9; rw [card_insert_of_notMem hx, hA8]
    have hSub : J ∩ H ⊆ insert x S := by
      intro v hv
      obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
      exact (mem_insert.mp hvJ).elim (fun he => mem_insert.mpr (Or.inl he))
        (fun he => mem_insert_of_mem (mem_inter.mpr ⟨he, hvH⟩))
    have hWidth := (card_le_card hSub).trans (card_insert_le _ _)
    have hKeep := hRetain (B := A) (J := J) Subset.rfl (fun _ hv => mem_insert_of_mem hv)
    exact c.six_low_no_nine_width_three_retaining_seven_bare hGrade (I := J) (u := u) hJ hJ9 (by omega) (by omega)
  have hPair (a : Fin 67) (ha : a ∈ A) (x y : Fin 67) (hx : OrdinaryPrivateAt G A a x)
      (hy : OrdinaryPrivateAt G A a y) (hne : x ≠ y) (hCase : a ∈ H ∨ x ∉ H) : G.Adj x y := by
    by_contra hMiss
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hSize⟩ := AtMostFiveHigh.swap_two hA ha hx hy hne hMiss
    have hJ9 : J.card = 9 := hSize.trans (by omega)
    have hKeep : (A.erase a).card ≤ bareContacts G J u := hRetain (erase_subset _ _)
      (fun _ hv => mem_insert_of_mem (mem_insert_of_mem hv))
    rw [card_erase_of_mem ha, hA8] at hKeep
    have hWidth : (J ∩ H).card ≤ 3 := by
      rcases hCase with haH | hxH
      · have hSub : J ∩ H ⊆ insert x (insert y (S.erase a)) := by
          intro v hv
          obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
          rcases mem_insert.mp hvJ with hvx | hvJ
          · exact mem_insert.mpr (Or.inl hvx)
          rcases mem_insert.mp hvJ with hvy | hvJ
          · exact mem_insert_of_mem (mem_insert.mpr (Or.inl hvy))
          exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr
            ⟨ne_of_mem_erase hvJ, mem_inter.mpr ⟨mem_of_mem_erase hvJ, hvH⟩⟩))
        have hBound := (card_le_card hSub).trans ((card_insert_le _ _).trans
          (Nat.add_le_add_right (card_insert_le _ _) 1))
        rw [card_erase_of_mem (show a ∈ S from mem_inter.mpr ⟨ha, haH⟩), hS2] at hBound
        omega
      · have hSub : J ∩ H ⊆ insert y S := by
          intro v hv
          obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
          rcases mem_insert.mp hvJ with h | hvJ
          · exact (hxH (h ▸ hvH)).elim
          rcases mem_insert.mp hvJ with h | hvJ
          · exact mem_insert.mpr (Or.inl h)
          exact mem_insert_of_mem (mem_inter.mpr ⟨mem_of_mem_erase hvJ, hvH⟩)
        have hBound := (card_le_card hSub).trans (card_insert_le _ _)
        omega
    exact c.six_low_no_nine_width_three_retaining_seven_bare hGrade (I := J) (u := u) hJ hJ9 hWidth (by omega)
  have hMixed (a : Fin 67) (ha : a ∈ A) (x y : Fin 67) (hx : OrdinaryPrivateAt G A a x)
      (hy : OrdinaryPrivateAt G A a y) (hxH : x ∉ H) (hne : x ≠ y) : G.Adj x y :=
    hPair a ha x y hx hy hne (Or.inr hxH)
  have hNoTriple (a : Fin 67) (ha : a ∈ A) (T : Finset (Fin 67)) (hT3 : T.card = 3)
      (hPriv : ∀ x ∈ T, OrdinaryPrivateAt G A a x) (hTI : G.IsIndepSet T) : False := by
    let J := A.erase a ∪ T
    have hDis : Disjoint (A.erase a) T := Finset.disjoint_left.mpr fun x hx hxt => (hPriv x hxt).1 (mem_of_mem_erase hx)
    have hJ : G.IsIndepSet J := by
      intro x hx y hy hne
      rcases mem_union.mp hx with hxA | hxT <;> rcases mem_union.mp hy with hyA | hyT
      · exact hA (mem_of_mem_erase hxA) (mem_of_mem_erase hyA) hne
      · exact fun h => (hPriv y hyT).2.2 x (mem_of_mem_erase hxA) (ne_of_mem_erase hxA) h.symm
      · exact (hPriv x hxT).2.2 y (mem_of_mem_erase hyA) (ne_of_mem_erase hyA)
      · exact hTI hxT hyT hne
    have hJ10 : J.card = 10 := by
      change (A.erase a ∪ T).card = 10
      rw [card_union_of_disjoint hDis, card_erase_of_mem ha, hA8, hT3]
    have hJSub : J ∩ H ⊆ S ∪ T := by
      intro x hx
      obtain ⟨hxJ, hxH⟩ := mem_inter.mp hx
      exact (mem_union.mp hxJ).elim
        (fun h => mem_union_left _ (mem_inter.mpr ⟨mem_of_mem_erase h, hxH⟩)) (mem_union_right _)
    have hWidth := (card_le_card hJSub).trans (card_union_le _ _)
    have hKeep : (A.erase a).card ≤ bareContacts G J u := hRetain (erase_subset _ _) (fun _ h => mem_union_left _ h)
    rw [card_erase_of_mem ha, hA8] at hKeep
    exact c.six_low_no_ten_width_five_retaining_six_bare hGrade (I := J) (u := u) hJ hJ10 (by omega) (by omega)
  have hWeight := TwelveHighUpper.private_nonpure_weight_total (H := H) (P := ∅) c.many.fourFree (empty_subset _)
    (by simp) hMixed hNoTriple
  simp only [sdiff_empty] at hWeight
  change 5 * (oneContact G A O).card ≤ 10 * A.card + 3 * (oneContact G A (O ∩ H)).card at hWeight
  have hU : ordinaryContacts G A u = 8 := by
    change (A.filter (G.Adj u)).card = 8
    rw [filter_eq_self.mpr (fun v hv => (hOld v hv).1), hA8]
  have hPrivateH : (oneContact G A (O ∩ H)).card ≤ (H \ insert u S).card := by
    apply card_le_card
    intro v hv
    obtain ⟨hvOH, hvOne⟩ := mem_filter.mp hv
    obtain ⟨hvO, hvH⟩ := mem_inter.mp hvOH
    exact mem_sdiff.mpr ⟨hvH, fun h => (mem_insert.mp h).elim (fun hu => by
      change ordinaryContacts G A v = 1 at hvOne
      rw [hu, hU] at hvOne
      omega) (fun hvS => (mem_sdiff.mp hvO).2 (mem_inter.mp hvS).1)⟩
  have huS : u ∉ S := fun h => huA (mem_inter.mp h).1
  rw [card_sdiff_of_subset (insert_subset hu (show S ⊆ H from inter_subset_right)),
    card_insert_of_notMem huS, c.twelve, hS2] at hPrivateH
  have hOrd := ordinary_private_card_add_degree_sum hA hDom
  change (∑ v ∈ A, G.degree v) + (oneContact G A O).card =
    2 * (67 - A.card) + ∑ v ∈ O, ((A.filter (G.Adj v)).card - 2) at hOrd
  rw [hA8] at hOrd
  have hExcess := single_le_sum (s := O) (f := fun v => (A.filter (G.Adj v)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huA⟩)
  change ordinaryContacts G A u - 2 ≤ _ at hExcess
  have hSmall (v : Fin 67) (hv : v ∈ S) : bareDegree G v ≤ 7 := by
    have hvH := (mem_inter.mp hv).2
    have hvA := (mem_inter.mp hv).1
    have hGradeV := hGrade v hvH
    by_contra! hNot
    have hDeg := hEightDegree v hvH (by omega)
    have hOthers := sum_le_sum (s := A.erase v) (g := fun _ => 13) (fun z _ => c.six_low_degree_le_thirteen z)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hvA, hA8] at hOthers
    have hDegreeSum := sum_erase_add A (fun z => G.degree z) hvA
    omega
  have hLocal : OrdinaryLocal G A := by
    refine ⟨hDom, ?_⟩
    intro a ha x y hx hy hne
    by_cases haH : a ∈ H
    · exact hPair a ha x y hx hy hne (Or.inl haH)
    by_cases hxH : x ∈ H
    · by_cases hyH : y ∈ H
      · by_contra hMiss
        let J := insert x (insert y (A.erase a))
        obtain ⟨hJ, hSize⟩ := AtMostFiveHigh.swap_two hA ha hx hy hne hMiss
        have hJ9 : J.card = 9 := hSize.trans (by omega)
        have hKeep : (A.erase a).card ≤ bareContacts G J u := hRetain (erase_subset _ _)
          (fun _ hv => mem_insert_of_mem (mem_insert_of_mem hv))
        rw [card_erase_of_mem ha, hA8] at hKeep
        have hKeepS : S ⊆ J ∩ H := fun v hv => mem_inter.mpr
          ⟨mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr
            ⟨fun h => haH (h ▸ (mem_inter.mp hv).2), (mem_inter.mp hv).1⟩)), (mem_inter.mp hv).2⟩
        have hSub : J ∩ H ⊆ insert x (insert y S) := by
          intro v hv
          obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
          rcases mem_insert.mp hvJ with h | hvJ
          · exact mem_insert.mpr (Or.inl h)
          rcases mem_insert.mp hvJ with h | hvJ
          · exact mem_insert_of_mem (mem_insert.mpr (Or.inl h))
          exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨mem_of_mem_erase hvJ, hvH⟩))
        have hWi := (card_le_card hSub).trans ((card_insert_le _ _).trans
          (Nat.add_le_add_right (card_insert_le _ _) 1))
        exact c.six_low_no_nine_retaining_seven_with_two_grade_seven hGrade (I := J) (u := u) hJ hJ9
          (by omega) (by omega) hKeepS hS2 hSmall
      · exact (hPair a ha y x hy hx hne.symm (Or.inr hyH)).symm
    · exact hPair a ha x y hx hy hne (Or.inr hxH)
  exact c.six_low_no_ordinary_local_eight_with_five_contacts hA hA8 hLocal huA (by omega)

#print axioms Context.six_low_six_spoke_grade_le_seven

end Erdos151.Order67.TwelveHighTen



/- Six-spoke highs cannot have a bare high neighbor in the rank-ten grade-eight branch. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective step_high_bound low_bare_contacts_after_enlargement bare_grade_spoke_split)
open AtMostFiveHigh (ordinaryContacts oneContact fiber sum_fiber_sizes induced_incidence_bound)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem six_low_independent_triple_of_nine (hG : G.CliqueFree 4)
    {W : Finset (Fin 67)} (hSize : 9 ≤ W.card) : ∃ T ⊆ W, G.IsIndepSet T ∧ T.card = 3 := by
  by_contra hAbsent
  have hTri : (Gᶜ).CliqueFreeOn (W : Finset (Fin 67)) 3 := by
    intro T hSub hCl
    exact hAbsent ⟨T, coe_subset.mp hSub, by simpa only [isClique_compl] using hCl.1, hCl.2⟩
  have hSmall := card_le_eight_of_triangle_free_on (G := Gᶜ) ramseyThreeFourOnNine (by simpa using hG) hTri
  omega

open Classical in
theorem Context.six_low_ten_width_ge_twice_retained (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    (hSix : ∀ v ∈ H, spokes G H v = 6 → bareDegree G v ≤ 7)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hSize : I.card = 10) (hu : u ∈ H \ I) :
    2 * bareContacts G (I \ H) u ≤ (I ∩ H).card := by
  have hEach (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 7 + (6 - spokes G H v) := by
    have hvH := (mem_inter.mp hv).2
    have hSpoke := hSpokes v hvH
    by_cases hs : spokes G H v = 6
    · have := hSix v hvH hs
      omega
    · have := hGrade v hvH
      omega
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hSum
  change _ ≤ (I ∩ H).card * 7 + spokeDeficit G H I 6 at hSum
  have hRaw := c.many.raw_partition_bound I
  have hCut := card_sdiff_add_card_inter I H
  have hMark := c.marked_ten_budget hSpokes (by decide) hI hSize hu
  have hFloor : 63 ≤ effective G I := c.local_ten_floor hI hSize
  have hCenter := TwelveHighUpper.effective_add_center_excess_le_raw (H := H) hI (mem_sdiff.mp hu).2
  omega

open Classical in
private theorem Context.six_low_no_seven_mate_eight (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    (hSix : ∀ v ∈ H, spokes G H v = 6 → bareDegree G v ≤ 7)
    {I : Finset (Fin 67)} {u a : Fin 67} (hu : u ∈ H) (ha : a ∈ H) (hua : Bare G u a)
    (hI : G.IsIndepSet I) (hSize : I.card = 8) (hLow : I ⊆ insert a (lows H)) (haI : a ∈ I)
    (hKeep : 5 ≤ bareContacts G (I \ H) u) : False := by
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hIHigh : (I ∩ H).card ≤ 1 := by
    have hSub : I ∩ H ⊆ {a} := by
      intro v hv
      exact mem_singleton.mpr ((mem_insert.mp (hLow (mem_inter.mp hv).1)).resolve_right
        (fun h => (mem_sdiff.mp h).2 (mem_inter.mp hv).2))
    simpa using card_le_card hSub
  have hLocal : OrdinaryLocal G I := by
    by_contra hNo
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNo
    have hJ9 := hStep.size.trans (by rw [hSize])
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hWidth := enlargement_chain_high_count (H := H) hChain
    have hJ3 : (J ∩ H).card = 3 := by
      by_contra hNot
      exact c.six_low_no_nine_width_two hGrade hJ hJ9 (by omega)
    have hAll : I ∩ H ⊆ J := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    have haJ := hAll (mem_inter.mpr ⟨haI, ha⟩)
    have hDrop := low_bare_contacts_after_enlargement (H := H) u hStep
    have hJKeep : 4 ≤ bareContacts G (J \ H) u := by omega
    have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
    have hJLocal : OrdinaryLocal G J := by
      by_contra hJNo
      obtain ⟨K, hK, hNext⟩ := exists_ordinary_enlargement_step hJ hJNo
      have hK10 := hNext.size.trans (by rw [hJ9])
      have hKWidth := step_high_bound (H := H) hNext
      have hKDrop := low_bare_contacts_after_enlargement (H := H) u hNext
      have huK := TwelveHighUpper.omitted_of_positive_low_contacts hK (by omega : 0 < bareContacts G (K \ H) u)
      have hMark := c.six_low_ten_width_ge_twice_retained hSpokes hGrade hSix hK hK10 (mem_sdiff.mpr ⟨hu, huK⟩)
      omega
    have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine c.many.fourFree c.many.no14 hJ hJLocal hJ9
    have hCenter := TwelveHighUpper.centered_raw_bound hJ huJ
    have hHit : 0 < bareContacts G (J ∩ H) u := card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_inter.mpr ⟨haJ, ha⟩, hua⟩⟩
    have hPart := bareContacts_partition (G := G) (I := J) (H := H) u
    have hRaw := independent_bare_sum_high_low_cap c.many.lowGrade (I := J) (r := 8) (fun v hv => hGrade v (mem_inter.mp hv).2)
    have hCut := card_sdiff_add_card_inter J H
    omega
  have hSub : bareContacts G (I \ H) u ≤ ordinaryContacts G I u := card_le_card (fun v hv =>
    mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2.1⟩)
  exact c.six_low_no_ordinary_local_eight_with_five_contacts hI hSize hLocal huI (hKeep.trans hSub)

open Classical in
theorem Context.six_low_six_spoke_grade_eq_six (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    (hSix : ∀ v ∈ H, spokes G H v = 6 → bareDegree G v ≤ 7)
    {u : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6) : bareDegree G u = 6 := by
  have hB7 := hSix u hu hu6
  have hCut := bare_grade_spoke_split (G := G) (H := H) u
  by_contra hneq
  have hHHit : 0 < bareContacts G H u := by omega
  obtain ⟨a, haRow⟩ := card_pos.mp hHHit
  obtain ⟨ha, hua⟩ := mem_filter.mp haRow
  let C := sixLowRow G H u
  let L := lows H
  let A := insert a C
  let K := insert a L
  let W := H \ ({u, a} : Finset (Fin 67))
  have hC6 : C.card = 6 := hu6
  have hCL : C ⊆ L := filter_subset _ _
  have haC : a ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 ha
  have haA : a ∈ A := mem_insert_self _ _
  have hCA : C ⊆ A := subset_insert a C
  have hOld (v : Fin 67) (hv : v ∈ A) : Bare G u v :=
    (mem_insert.mp hv).elim (fun h => h.symm ▸ hua) (fun h => (mem_filter.mp h).2)
  have hA : G.IsIndepSet A := (bareNeighbors_independent G univ u).mono
    (coe_subset.mpr fun v hv => mem_filter.mpr ⟨mem_univ v, hOld v hv⟩)
  have hA7 : A.card = 7 := by change (insert a C).card = 7; rw [card_insert_of_notMem haC, hC6]
  have hK56 : K.card = 56 := by
    change (insert a L).card = 56
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 ha), show L.card = 55 from c.six_low_count]
  have huK : u ∉ K := fun h => (mem_insert.mp h).elim hua.1.ne (fun hl => (mem_sdiff.mp hl).2 hu)
  have hAK : A ⊆ K := insert_subset (mem_insert_self _ _) (hCL.trans (subset_insert _ _))
  have hNo : ¬ AtMostFiveHigh.enlargesIn G A K := by
    rintro ⟨J, hJK, hJ, hSize, hLost⟩
    have hJ8 : J.card = 8 := by omega
    have hDrop : C \ J ⊆ A \ J := fun v hv => mem_sdiff.mpr ⟨hCA (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩
    have hLoss := (card_le_card hDrop).trans hLost
    have hKeep := card_sdiff_add_card_inter C J
    by_cases haJ : a ∈ J
    · have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := fun v hv => mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨(mem_inter.mp hv).2, (mem_sdiff.mp (hCL (mem_inter.mp hv).1)).2⟩,
          (mem_filter.mp (mem_inter.mp hv).1).2⟩
      have hCount := card_le_card hSub
      change (C ∩ J).card ≤ bareContacts G (J \ H) u at hCount
      exact c.six_low_no_seven_mate_eight hSpokes hGrade hSix hu ha hua hJ hJ8 hJK haJ (by omega)
    · have hJL : J ⊆ L := fun v hv => (mem_insert.mp (hJK hv)).resolve_left (fun h => haJ (h ▸ hv))
      have hCount : (C ∩ J).card ≤ bareContacts G J u := six_low_retained_card_le_bare_contacts (H := H)
      exact c.six_low_no_low_eight_retaining_five hGrade hu hJ hJ8 hJL (by omega)
  obtain ⟨hDom, hFib⟩ := AtMostFiveHigh.induced_local_of_no_enlargement hA hAK hNo
  have hPrivate := sum_le_sum (s := A) (g := fun _ => 2) (fun v hv =>
    AtMostFiveHigh.fiber_card_le_two c.many.fourFree (hFib v hv))
  rw [sum_fiber_sizes, sum_const, smul_eq_mul, hA7] at hPrivate
  have hInc := induced_incidence_bound hA hAK hDom
  rw [hK56, hA7] at hInc
  have hPoint (v : Fin 67) (hv : v ∈ A) : ordinaryContacts G K v ≤ 12 := by
    have hSeen := (hOld v hv).1.symm
    have hSub : insert u (K.filter (G.Adj v)) ⊆ G.neighborFinset v :=
      insert_subset ((G.mem_neighborFinset v u).mpr hSeen) (fun x hx => (G.mem_neighborFinset v x).mpr (mem_filter.mp hx).2)
    have hCap := card_le_card hSub
    rw [card_insert_of_notMem (fun h => huK (mem_filter.mp h).1), G.card_neighborFinset_eq_degree] at hCap
    change ordinaryContacts G K v + 1 ≤ G.degree v at hCap
    have := c.six_low_degree_le_thirteen v
    omega
  have hExact (v : Fin 67) (hv : v ∈ A) : ordinaryContacts G K v = 12 := by
    have hV := hPoint v hv
    have hSum := sum_erase_add A (ordinaryContacts G K) hv
    have hCap := sum_le_sum (s := A.erase v) (g := fun _ => 12) (fun x hx => hPoint x (mem_of_mem_erase hx))
    rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hA7] at hCap
    omega
  have hMiss (v : Fin 67) (hv : v ∈ A) (w : Fin 67) (hw : w ∈ W) : ¬ G.Adj v w := by
    intro hEdge
    obtain ⟨hwH, hwOut⟩ := mem_sdiff.mp hw
    have hwK : w ∉ K := fun h => (mem_insert.mp h).elim
      (fun he => hwOut (mem_insert_of_mem (mem_singleton.mpr he))) (fun hl => (mem_sdiff.mp hl).2 hwH)
    have hwu : w ≠ u := fun he => hwOut (mem_insert.mpr (Or.inl he))
    have hSub : insert u (insert w (K.filter (G.Adj v))) ⊆ G.neighborFinset v := insert_subset
      ((G.mem_neighborFinset v u).mpr (hOld v hv).1.symm) (insert_subset ((G.mem_neighborFinset v w).mpr hEdge)
        (fun x hx => (G.mem_neighborFinset v x).mpr (mem_filter.mp hx).2))
    have hSize := card_le_card hSub
    rw [card_insert_of_notMem (fun h => (mem_insert.mp h).elim hwu.symm (fun h => huK (mem_filter.mp h).1)),
      card_insert_of_notMem (fun h => hwK (mem_filter.mp h).1), G.card_neighborFinset_eq_degree] at hSize
    change ordinaryContacts G K v + 1 + 1 ≤ G.degree v at hSize
    have := hExact v hv
    have := c.six_low_degree_le_thirteen v
    omega
  have hW10 : W.card = 10 := by
    change (H \ ({u, a} : Finset (Fin 67))).card = 10
    rw [card_sdiff_of_subset (insert_subset hu (singleton_subset_iff.mpr ha)), card_pair hua.1.ne, c.twelve]
  obtain ⟨T, hTW, hTI, hT3⟩ := six_low_independent_triple_of_nine c.many.fourFree (W := W) (by omega)
  let J := A ∪ T
  have hDis : Disjoint A T := Finset.disjoint_left.mpr fun v hv hvT =>
    (mem_insert.mp hv).elim (fun h => (mem_sdiff.mp (hTW hvT)).2 (mem_insert_of_mem (mem_singleton.mpr h)))
      (fun h => (mem_sdiff.mp (hCL h)).2 (mem_sdiff.mp (hTW hvT)).1)
  have hJ : G.IsIndepSet J := by
    intro v hv w hw hne
    rcases mem_union.mp hv with hvA | hvT <;> rcases mem_union.mp hw with hwA | hwT
    · exact hA hvA hwA hne
    · exact hMiss v hvA w (hTW hwT)
    · exact fun h => hMiss w hwA v (hTW hvT) h.symm
    · exact hTI hvT hwT hne
  have hJ10 : J.card = 10 := by change (A ∪ T).card = 10; rw [card_union_of_disjoint hDis, hA7, hT3]
  have hJSub : J ∩ H ⊆ insert a T := by
    intro v hv
    obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
    rcases mem_union.mp hvJ with hvA | hvT
    · exact mem_insert.mpr (Or.inl ((mem_insert.mp hvA).resolve_right (fun h => (mem_sdiff.mp (hCL h)).2 hvH)))
    · exact mem_insert_of_mem hvT
  have hWidth := (card_le_card hJSub).trans (card_insert_le _ _)
  exact c.six_low_no_ten_width_four hGrade hJ hJ10 (by omega)

#print axioms Context.six_low_six_spoke_grade_eq_six

end Erdos151.Order67.TwelveHighTen



/- The final maximum-support ledger in the twelve-high rank-ten branch. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective bare_grade_spoke_split step_high_bound low_bare_contacts_after_enlargement)
open AtMostFiveHigh (ordinaryContacts oneContact)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem ordinary_low_plus_high_bare_le_degree (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (u : Fin 67) :
    ordinaryContacts G (lows H) u + bareContacts G H u ≤ G.degree u := by
  have hPart := ordinary_degree_high_low_partition G H u
  have hCap : bareContacts G H u ≤ ordinaryContacts G H u := card_le_card fun v hv =>
    mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩
  change ordinaryContacts G (lows H) u + ordinaryContacts G H u = G.degree u at hPart
  omega

open Classical in
private theorem Context.six_low_grade_six_ordinary_low_le_ten (c : Context G H)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8) {u : Fin 67} (hb : bareDegree G u = 6)
    (hs : spokes G H u ≤ 5) : ordinaryContacts G (lows H) u ≤ 10 := by
  by_cases hThree : spokes G H u ≤ 3
  · have hSplit := bare_grade_spoke_split (G := G) (H := H) u
    have hPart := ordinary_low_plus_high_bare_le_degree G H u
    have hCap := c.six_low_degree_le_thirteen u
    omega
  let B := bareRow G u
  let C := sixLowRow G H u
  let Y := (lows H).filter (G.Adj u)
  let E := Y \ C
  have hB6 : B.card = 6 := hb
  have hC : C.card = spokes G H u := rfl
  have hCY : C ⊆ Y := fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hFree : G.CliqueFreeOn (E : Set (Fin 67)) 3 := by
    intro T hT hTri
    exact c.many.fourFree _ (hTri.insert (a := u) (fun v hv => (mem_filter.mp (mem_sdiff.mp (hT hv)).1).2))
  have hSmall (T : Finset (Fin 67)) (hT : T ⊆ E) (hTI : G.IsIndepSet T) : T.card ≤ 2 := by
    by_contra! hLarge
    obtain ⟨D, hDT, hD3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
    have hDE := hDT.trans hT
    have hDL : D ⊆ lows H := fun v hv => (mem_filter.mp (mem_sdiff.mp (hDE hv)).1).1
    have hOrd (v : Fin 67) (hv : v ∈ D) : G.Adj u v := (mem_filter.mp (mem_sdiff.mp (hDE hv)).1).2
    have hDis : Disjoint B D := Finset.disjoint_left.mpr fun v hvB hvD =>
      (mem_sdiff.mp (hDE hvD)).2 (mem_filter.mpr ⟨hDL hvD, hOld v hvB⟩)
    let J := B ∪ D
    have hJ : G.IsIndepSet J := by
      intro v hv w hw hne
      rcases mem_union.mp hv with hvB | hvD <;> rcases mem_union.mp hw with hwB | hwD
      · exact hB hvB hwB hne
      · exact fun h => (hOld v hvB).2 ⟨w, (hOrd w hwD).symm, h.symm⟩
      · exact fun h => (hOld w hwB).2 ⟨v, (hOrd v hvD).symm, h⟩
      · exact hTI (hDT hvD) (hDT hwD) hne
    have hJ9 : J.card = 9 := by change (B ∪ D).card = 9; rw [card_union_of_disjoint hDis, hB6, hD3]
    have hSub : J ∩ H ⊆ B ∩ H := by
      intro v hv
      obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
      exact mem_inter.mpr ⟨(mem_union.mp hvJ).resolve_right (fun h => (mem_sdiff.mp (hDL h)).2 hvH), hvH⟩
    have hWi := card_le_card hSub
    have hSplit := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hSplit
    exact c.six_low_no_nine_width_two hGrade hJ hJ9 (by omega)
  have hE5 := triangleFree_independentTwo_card_le_five hFree hSmall
  have hPart := card_sdiff_add_card_eq_card hCY
  change E.card + C.card = Y.card at hPart
  change Y.card ≤ 10
  omega

open Classical in
private theorem Context.six_low_unmarked_with_isolated_center (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (hu : u ∈ H) (huZero : bareContacts G H u = 0) :
    (I ∩ H).card + spokeDeficit G H I 6 + (if u ∈ I then 0 else 2) ≤ 11 := by
  have hMark := bare_packing_marked_cap (H := H) (∅ : Finset (Fin 67)) hI
    (fun v hv => c.many.lowGrade v (mem_sdiff.mp hv).2)
  simp only [notMem_empty, if_false] at hMark
  rw [bareDegree_sum_eq_effective_add_excess hI] at hMark
  change effective G I + _ + (∑ v ∈ H \ I, (2 - bareContacts G (I ∩ H) v)) ≤
    5 * (I \ H).card + (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card + _ at hMark
  have hSum : spokeDeficit G H I 6 + (∑ v ∈ I ∩ H, spokes G H v) = 6 * (I ∩ H).card := by
    unfold spokeDeficit
    rw [← sum_add_distrib]
    exact (sum_congr rfl fun v hv => Nat.sub_add_cancel (hSpokes v (mem_inter.mp hv).2)).trans
      (by simp [Nat.mul_comm])
  have hPart := card_sdiff_add_card_inter I H
  have hPartHigh := card_sdiff_add_card_inter H I
  rw [inter_comm H I, c.twelve] at hPartHigh
  have hFloor : 63 ≤ effective G I := c.local_ten_floor hI hSize
  by_cases huI : u ∈ I
  · rw [if_pos huI]
    omega
  · rw [if_neg huI]
    have hSub : bareContacts G (I ∩ H) u ≤ bareContacts G H u := card_le_card (filter_subset_filter _ inter_subset_right)
    have hCost := single_le_sum (s := H \ I) (f := fun v => 2 - bareContacts G (I ∩ H) v)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hu, huI⟩)
    omega

open Classical in
private theorem independent_pair_link_degree_ge_four (hFourFree : G.CliqueFree 4)
    {W : Finset (Fin 67)} (hW8 : W.card = 8)
    (hSmall : ∀ T ⊆ W, G.IsIndepSet T → T.card ≤ 2) {v : Fin 67} (hv : v ∈ W) :
    4 ≤ ordinaryContacts G W v := by
  let D := (W.erase v) \ W.filter (G.Adj v)
  have hD : G.IsClique (D : Set (Fin 67)) := by
    intro x hx y hy hne
    by_contra hMiss
    obtain ⟨hxW, hxNo⟩ := mem_sdiff.mp hx
    obtain ⟨hyW, hyNo⟩ := mem_sdiff.mp hy
    have hxAdj : ¬ G.Adj v x := fun h => hxNo (mem_filter.mpr ⟨mem_of_mem_erase hxW, h⟩)
    have hyAdj : ¬ G.Adj v y := fun h => hyNo (mem_filter.mpr ⟨mem_of_mem_erase hyW, h⟩)
    let T : Finset (Fin 67) := {v, x, y}
    have hTI : G.IsIndepSet T := by
      apply indep_insert_of_misses (indep_insert_of_misses (by simp : G.IsIndepSet ({y} : Finset (Fin 67)))
        (fun z hz => (mem_singleton.mp hz).symm ▸ hMiss))
      intro z hz
      rcases mem_insert.mp hz with h | h
      · exact h.symm ▸ hxAdj
      · exact (mem_singleton.mp h).symm ▸ hyAdj
    have hT3 : T.card = 3 := by
      change ({v, x, y} : Finset (Fin 67)).card = 3
      simp [(ne_of_mem_erase hxW).symm, (ne_of_mem_erase hyW).symm, hne]
    have hSub : T ⊆ W := insert_subset hv (insert_subset (mem_of_mem_erase hxW)
      (singleton_subset_iff.mpr (mem_of_mem_erase hyW)))
    have := hSmall T hSub hTI
    omega
  have hD3 : D.card ≤ 3 := by
    by_contra! hLarge
    obtain ⟨T, hT, hT4⟩ := exists_subset_card_eq (show 4 ≤ D.card by omega)
    exact hFourFree _ ⟨hD.subset (coe_subset.mpr hT), hT4⟩
  have hSub : W.filter (G.Adj v) ⊆ W.erase v := fun x hx => mem_erase.mpr
    ⟨(mem_filter.mp hx).2.ne.symm, (mem_filter.mp hx).1⟩
  have hSplit := card_sdiff_add_card_eq_card hSub
  rw [card_erase_of_mem hv, hW8] at hSplit
  change D.card + ordinaryContacts G W v = 8 - 1 at hSplit
  omega

open Classical in
theorem Context.six_low_impossible (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v)
    (hEightDegree : ∀ v ∈ H, bareDegree G v = 8 → G.degree v ≤ 10)
    (hEightFiveLow : ∀ v ∈ H, bareDegree G v = 8 → spokes G H v = 5 → ordinaryContacts G (lows H) v ≤ 5)
    (hSevenFiveLow : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v = 5 → ordinaryContacts G (lows H) v ≤ 7)
    (hSevenLow : ∀ v ∈ H, bareDegree G v = 7 → ordinaryContacts G (lows H) v ≤ 9)
    {u : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6) : False := by
  let C := sixLowRow G H u
  let X := sixLowMeetingHighs G H u
  let W := H \ insert u X
  let L := lows H
  let q := (oneContact G C (L \ C)).card
  have hSixSeven (v : Fin 67) (hv : v ∈ H) (hv6 : spokes G H v = 6) : bareDegree G v ≤ 7 :=
    c.six_low_six_spoke_grade_le_seven hGrade hEightDegree hv hv6
  have hSix (v : Fin 67) (hv : v ∈ H) (hv6 : spokes G H v = 6) : bareDegree G v = 6 :=
    c.six_low_six_spoke_grade_eq_six hSpokes hGrade hSixSeven hv hv6
  have hLowSix (v : Fin 67) (hv : v ∈ H) (hv6 : spokes G H v = 6) : ordinaryContacts G L v = 6 := by
    let C' := sixLowRow G H v
    have hDom := c.six_spoke_low_row_dominates hGrade hv hv6
    have hEq : L.filter (G.Adj v) = C' := by
      apply Subset.antisymm ?_ (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩)
      intro x hx
      obtain ⟨hxL, hvx⟩ := mem_filter.mp hx
      by_contra hxC
      obtain ⟨y, hy⟩ := card_pos.mp (hDom x (mem_sdiff.mpr ⟨hxL, hxC⟩))
      obtain ⟨hyC, hxy⟩ := mem_filter.mp hy
      exact (mem_filter.mp hyC).2.2 ⟨x, hvx.symm, hxy⟩
    change (L.filter (G.Adj v)).card = 6
    exact (congrArg Finset.card hEq).trans hv6
  have hLowEight (v : Fin 67) (hv : v ∈ H) (hb : bareDegree G v = 8) : ordinaryContacts G L v ≤ 6 := by
    have hSpoke := hSpokes v hv
    have hNe6 : spokes G H v ≠ 6 := fun h => by have := hSix v hv h; omega
    by_cases h5 : spokes G H v = 5
    · exact (hEightFiveLow v hv hb h5).trans (by decide)
    · have hCut := bare_grade_spoke_split (G := G) (H := H) v
      have hD := hEightDegree v hv hb
      have hSum := ordinary_low_plus_high_bare_le_degree G H v
      change ordinaryContacts G L v + bareContacts G H v ≤ G.degree v at hSum
      omega
  have hLow (v : Fin 67) (hv : v ∈ H) : ordinaryContacts G L v ≤ 10 := by
    have hSp := hSpokes v hv
    have hB := hGrade v hv
    have hLo := hHigh v hv
    by_cases h6 : spokes G H v = 6
    · rw [hLowSix v hv h6]; decide
    by_cases h8 : bareDegree G v = 8
    · exact (hLowEight v hv h8).trans (by decide)
    by_cases h7 : bareDegree G v = 7
    · exact (hSevenLow v hv h7).trans (by decide)
    · exact c.six_low_grade_six_ordinary_low_le_ten hGrade (u := v) (by omega) (by omega)
  have huB := hSix u hu hu6
  have huZero : bareContacts G H u = 0 := by
    have := bare_grade_spoke_split (G := G) (H := H) u
    omega
  have hCL : C ⊆ L := filter_subset _ _
  have hC6 : C.card = 6 := hu6
  have hC : G.IsIndepSet C := bareNeighbors_independent G L u
  have hXH : X ⊆ H := (filter_subset _ _).trans (erase_subset _ _)
  have huX : u ∉ X := fun h => (ne_of_mem_erase (mem_filter.mp h).1) rfl
  have hWX : W.card + X.card + 1 = 12 := by
    change (H \ insert u X).card + X.card + 1 = 12
    rw [card_sdiff_of_subset (insert_subset hu hXH), card_insert_of_notMem huX, c.twelve]
    have h := card_le_card (insert_subset hu hXH)
    rw [card_insert_of_notMem huX, c.twelve] at h
    omega
  obtain ⟨hQ30, hQlower⟩ := c.six_spoke_low_row_counts hGrade hu hu6
  change q ≤ 30 at hQ30
  change 26 + X.card ≤ q at hQlower
  have hX4 : X.card ≤ 4 := by omega
  have hMiss (v : Fin 67) (hv : v ∈ W) (x : Fin 67) (hx : x ∈ C) : ¬ G.Adj v x := by
    intro hAdj
    have hPos : 0 < ordinaryContacts G C v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hAdj⟩⟩
    have hNe : v ≠ u := fun h => (mem_sdiff.mp hv).2 (mem_insert.mpr (Or.inl h))
    have hvX : v ∈ X := mem_filter.mpr ⟨mem_erase.mpr ⟨hNe, (mem_sdiff.mp hv).1⟩, hPos⟩
    exact (mem_sdiff.mp hv).2 (mem_insert_of_mem hvX)
  have hWSmall (T : Finset (Fin 67)) (hTW : T ⊆ W) (hTI : G.IsIndepSet T) : T.card ≤ 2 := by
    by_contra! hLarge
    obtain ⟨D, hDT, hD3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
    have hDW := hDT.trans hTW
    let J := C ∪ D
    have hJ : G.IsIndepSet J := by
      intro v hv w hw hne
      rcases mem_union.mp hv with hvC | hvD <;> rcases mem_union.mp hw with hwC | hwD
      · exact hC hvC hwC hne
      · exact fun h => hMiss w (hDW hwD) v hvC h.symm
      · exact hMiss v (hDW hvD) w hwC
      · exact hTI (hDT hvD) (hDT hwD) hne
    have hDis : Disjoint C D := Finset.disjoint_left.mpr fun v hv hvD =>
      (mem_sdiff.mp (hCL hv)).2 (mem_sdiff.mp (hDW hvD)).1
    have hJ9 : J.card = 9 := by change (C ∪ D).card = 9; rw [card_union_of_disjoint hDis, hC6, hD3]
    have hJWi : (J ∩ H).card ≤ 3 := by
      rw [← hD3]
      apply card_le_card
      intro v hv
      obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
      exact (mem_union.mp hvJ).resolve_left (fun h => (mem_sdiff.mp (hCL h)).2 hvH)
    have hRet : 6 ≤ bareContacts G (J \ H) u := hC6.symm.le.trans (card_le_card (fun v hv => mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨mem_union_left _ hv, (mem_sdiff.mp (hCL hv)).2⟩, (mem_filter.mp hv).2⟩))
    have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
    have hLocal : OrdinaryLocal G J := by
      by_contra hNo
      obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ hNo
      have hI10 := hStep.size.trans (by rw [hJ9])
      have hIWi := step_high_bound (H := H) hStep
      have hKeep := low_bare_contacts_after_enlargement (H := H) u hStep
      have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
      have hWidth := c.six_low_ten_width_ge_twice_retained hSpokes hGrade hSixSeven hI hI10 (mem_sdiff.mpr ⟨hu, huI⟩)
      omega
    have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine c.many.fourFree c.many.no14 hJ hLocal hJ9
    have hCenter := TwelveHighUpper.effective_add_center_excess_le_raw (H := H) hJ huJ
    have hCap := independent_bare_sum_high_low_cap c.many.lowGrade (I := J) (r := 8)
      (fun v hv => hGrade v (mem_inter.mp hv).2)
    have hCut := card_sdiff_add_card_inter J H
    omega
  have hW8 : W.card ≤ 8 := by
    by_contra! hLarge
    obtain ⟨T, hT, hTI, hT3⟩ := six_low_independent_triple_of_nine c.many.fourFree (W := W) hLarge
    have := hWSmall T hT hTI
    omega
  have hWNonneighbor (v : Fin 67) (hv : v ∈ W) : ∃ w ∈ W, w ≠ v ∧ ¬ G.Adj v w := by
    by_contra! hNone
    have hTri : G.CliqueFreeOn ((W.erase v) : Set (Fin 67)) 3 := by
      intro T hT hCl
      exact c.many.fourFree _ (hCl.insert (a := v) (fun w hw =>
        hNone w (mem_of_mem_erase (hT hw)) (ne_of_mem_erase (hT hw))))
    have hCap := triangleFree_independentTwo_card_le_five hTri (fun T hT hTI =>
      hWSmall T (hT.trans (erase_subset _ _)) hTI)
    rw [card_erase_of_mem hv] at hCap
    omega
  have hWLow (v : Fin 67) (hv : v ∈ W) : 8 ≤ ordinaryContacts G L v := by
    obtain ⟨w, hw, hwv, hMiss⟩ := hWNonneighbor v hv
    have hPair := c.six_spoke_low_missed_pair_bound hGrade hu6 hv hw hwv.symm hMiss
    change q ≤ 12 + ordinaryContacts G L v + ordinaryContacts G L w at hPair
    have hLw := hLow w (mem_sdiff.mp hw).1
    by_cases hX3 : X.card = 3
    · have hWSize : W.card = 8 := by omega
      have hDegree := independent_pair_link_degree_ge_four c.many.fourFree hWSize hWSmall hw
      have hMono : ordinaryContacts G W w ≤ ordinaryContacts G H w := card_le_card (filter_subset_filter _ sdiff_subset)
      have hSplit := ordinary_degree_high_low_partition G H w
      change ordinaryContacts G L w + ordinaryContacts G H w = G.degree w at hSplit
      have hDegreeCap := c.six_low_degree_le_thirteen w
      omega
    · omega
  have hWGrade (v : Fin 67) (hv : v ∈ W) : bareDegree G v + spokes G H v ≤ 11 := by
    have hvH := (mem_sdiff.mp hv).1
    have hL := hWLow v hv
    have hSp := hSpokes v hvH
    have hB := hGrade v hvH
    have hNe6 : spokes G H v ≠ 6 := fun h => by have := hLowSix v hvH h; omega
    have hNe8 : bareDegree G v ≠ 8 := fun h => by have := hLowEight v hvH h; omega
    by_cases h7 : bareDegree G v = 7
    · have hNe5 : spokes G H v ≠ 5 := fun h => by
        have hCap : ordinaryContacts G L v ≤ 7 := hSevenFiveLow v hvH h7 h
        omega
      omega
    · omega
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  let S := I ∩ H
  let d := spokeDeficit G H I 6
  let k := (I ∩ X).card
  let e : Nat := if u ∈ I then 1 else 0
  have hI := hMax.isIndepSet
  have hI10 := hMax.card_eq.trans c.ten
  have hS5 : 5 ≤ S.card := by
    by_contra! hNot
    exact c.six_low_no_ten_width_four hGrade hI hI10 (by change S.card ≤ 4; omega)
  have hK4 : k ≤ 4 := (card_le_card inter_subset_right).trans hX4
  have hFloor : 63 ≤ effective G I := c.local_ten_floor hI hI10
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hBound := c.many.raw_partition_bound I
  change _ ≤ 5 * (I \ H).card + ∑ v ∈ S, bareDegree G v at hBound
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  have hReq : 13 + 5 * S.card ≤ ∑ v ∈ S, bareDegree G v := by omega
  have hLimit := c.six_low_unmarked_with_isolated_center hSpokes hI hI10 hu huZero
  have hBudget : S.card + d + 2 * (1 - e) ≤ 11 := by
    by_cases huI : u ∈ I <;> simpa [S, d, e, huI] using hLimit
  have hPartition (v : Fin 67) (hv : v ∈ H) (hvu : v ≠ u) (hvX : v ∉ X) : v ∈ W :=
    mem_sdiff.mpr ⟨hv, fun h => (mem_insert.mp h).elim hvu hvX⟩
  have hXSum : (∑ v ∈ S, if v ∈ X then (1 : Nat) else 0) = k := by
    rw [← sum_filter]
    have hEq : S.filter (fun v => v ∈ X) = I ∩ X := by
      ext v
      simp only [S, mem_filter, mem_inter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hXH h.2⟩, h.2⟩⟩
    rw [hEq]
    simp [k]
  have hUSum : (∑ v ∈ S, if v = u then (1 : Nat) else 0) = e := by
    simp [S, e, hu]
  have hPoint (v : Fin 67) (hv : v ∈ S) :
      bareDegree G v ≤ 5 + (6 - spokes G H v) + 2 * (if v ∈ X then 1 else 0) + (if v = u then 1 else 0) := by
    have hvH := (mem_inter.mp hv).2
    have hLimit := hSpokes v hvH
    by_cases hvu : v = u
    · subst v
      rw [if_neg huX, if_pos rfl, huB, hu6]
    rw [if_neg hvu]
    by_cases hvX : v ∈ X
    · rw [if_pos hvX]
      have hB := hGrade v hvH
      by_cases h6 : spokes G H v = 6
      · have := hSix v hvH h6
        omega
      · omega
    · rw [if_neg hvX]
      have := hWGrade v (hPartition v hvH hvu hvX)
      omega
  have hWeighted := sum_le_sum hPoint
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hXSum, hUSum] at hWeighted
  change _ ≤ S.card * 5 + d + 2 * k + e at hWeighted
  have huI : u ∈ I := by
    by_contra hNo
    have hZero : e = 0 := if_neg hNo
    omega
  have he : e = 1 := if_pos huI
  have hPointSmall (v : Fin 67) (hv : v ∈ S) :
      bareDegree G v + (if v = u then 1 else 0) ≤ 7 + (if v ∈ X then 1 else 0) := by
    have hvH := (mem_inter.mp hv).2
    by_cases hvu : v = u
    · subst v
      simp [huB, huX]
    rw [if_neg hvu]
    by_cases hvX : v ∈ X
    · simpa only [if_pos hvX, add_zero] using hGrade v hvH
    · have hW := hPartition v hvH hvu hvX
      have hB := hGrade v hvH
      have hNot : bareDegree G v ≠ 8 := fun h => by
        have := hLowEight v hvH h
        have := hWLow v hW
        omega
      rw [if_neg hvX]
      omega
  have hSmallSum := sum_le_sum hPointSmall
  rw [sum_add_distrib, sum_add_distrib, hUSum, hXSum, sum_const, smul_eq_mul] at hSmallSum
  have hKexact : k = 4 := by omega
  have hXAll : X ⊆ I := by
    have hEq := eq_of_subset_of_card_le (show I ∩ X ⊆ X from inter_subset_right)
      (show X.card ≤ (I ∩ X).card by change X.card ≤ k; omega)
    exact fun v hv => (mem_inter.mp (hEq.symm ▸ hv)).1
  have hChosen (v : Fin 67) (hv : v ∈ S) : bareDegree G v ≤ 6 + (6 - spokes G H v) := by
    have hvH := (mem_inter.mp hv).2
    have hvI := (mem_inter.mp hv).1
    have hSp := hSpokes v hvH
    by_cases hvu : v = u
    · subst v
      omega
    by_cases hvX : v ∈ X
    · have hSub : H.filter (Bare G v) ⊆ W := by
        intro w hw
        obtain ⟨hwH, hvw⟩ := mem_filter.mp hw
        exact mem_sdiff.mpr ⟨hwH, fun h => (mem_insert.mp h).elim
          (fun he => hI hvI (he.symm ▸ huI) hvw.1.ne hvw.1)
          (fun hwX => hI hvI (hXAll hwX) hvw.1.ne hvw.1)⟩
      have hInd : G.IsIndepSet (H.filter (Bare G v) : Finset (Fin 67)) := bareNeighbors_independent G H v
      have hHighBare : bareContacts G H v ≤ 2 := hWSmall _ hSub hInd
      have hB := bare_grade_spoke_split (G := G) (H := H) v
      by_cases h6 : spokes G H v = 6
      · have := hSix v hvH h6
        omega
      · omega
    · have := hWGrade v (hPartition v hvH hvu hvX)
      omega
  have hFinish := sum_le_sum hChosen
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hFinish
  change _ ≤ S.card * 6 + d at hFinish
  omega

#print axioms Context.six_low_impossible

end Erdos151.Order67.TwelveHighTen

