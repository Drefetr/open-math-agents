import Order67AtMostFiveHighCommon
import Order67OrdinaryTerminalBudget
import Order67SevenLowSpokes

/-! Eight high vertices at ordinary independence ten. -/
namespace Erdos151.Order67.EightHighTen

open Finset SimpleGraph
open AtMostFiveHigh (lows spokes ordinaryContacts oneContact fiber fiber_contact fiber_private
  sum_fiber_sizes swap_two enlargesIn induced_local_of_no_enlargement induced_incidence_bound
  fiber_card_le_two low_holder_seen low_inter_empty step_high_bound)

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private structure Context (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) where
  fourFree : G.CliqueFree 4
  no14 : ∀ S, Safe G S → S.card ≤ 13
  eight : H.card = 8
  alpha : G.indepNum = 10
  lowGrade : ∀ v ∉ H, bareDegree G v ≤ 5

private theorem Context.high_partition (c : Context G H) (I : Finset (Fin 67)) :
    (H \ I).card + (I ∩ H).card = 8 := by
  rw [inter_comm I H, card_sdiff_add_card_inter, c.eight]

open Classical in
private theorem Context.degree (c : Context G H) (a : Fin 67) : G.degree a ≤ 13 := by
  simpa using c.no14 (G.neighborFinset a)
    (Erdos151.Pack_Clique151Pivot_good_neighborhood G c.fourFree a)

open Classical in
private theorem Context.degree_sum (c : Context G H) (I : Finset (Fin 67)) :
    (∑ a ∈ I, G.degree a) ≤ 13 * I.card := by
  simpa [Nat.mul_comm] using (sum_le_sum (s := I) (fun a _ => c.degree a))

open Classical in
private theorem Context.maximum_ten_spoke_budget (c : Context G H) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) :
    63 + (∑ y ∈ H \ I, bareContacts G (I \ H) y) ≤
      5 * (I \ H).card + (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card := by
  have hLocal := ordinary_local_of_maximum_independent hI (hI10.trans c.alpha.symm)
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hMarked := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  change (∑ y ∈ univ \ I, min (bareContacts G I y) 2) + _ ≤
    5 * (I \ H).card + (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card at hMarked
  omega

open Classical in
private theorem Context.maximum_ten_budget (c : Context G H) {I : Finset (Fin 67)} {s : Nat}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hSpokes : ∀ v ∈ H, spokes G H v ≤ s) :
    63 + (∑ y ∈ H \ I, bareContacts G (I \ H) y) ≤
      5 * (I \ H).card + s * (I ∩ H).card + 2 * (H \ I).card := by
  have hMarked := c.maximum_ten_spoke_budget hI hI10
  have hSum : (∑ v ∈ I ∩ H, spokes G H v) ≤ s * (I ∩ H).card := by
    simpa [Nat.mul_comm] using
      (sum_le_sum (s := I ∩ H) (fun v hv => hSpokes v (mem_inter.mp hv).2))
  omega

open Classical in
private theorem Context.nine_grows (c : Context G H) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hGap : (∑ y ∈ I, bareDegree G y) < 52 + ∑ y ∈ univ \ I, (bareContacts G I y - 2)) :
    ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ OrdinaryEnlargementStep G I K := by
  apply exists_ordinary_enlargement_step hI
  intro hLocal
  have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  omega

open Classical in
private theorem kept_through_step {C J K : Finset (Fin 67)} (hStep : OrdinaryEnlargementStep G J K) :
    (C ∩ J).card ≤ (C ∩ K).card + 1 := by
  have hLost : ((C ∩ J) \ K).card ≤ 1 := by
    apply (card_le_card ?_).trans hStep.lost
    intro x hx
    obtain ⟨hxCJ, hxK⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp hxCJ).2, hxK⟩
  have hRetained : ((C ∩ J) ∩ K).card ≤ (C ∩ K).card := by
    apply card_le_card
    intro x hx
    obtain ⟨hxCJ, hxK⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_inter.mp hxCJ).1, hxK⟩
  have hPart := card_sdiff_add_card_inter (C ∩ J) K
  omega

open Classical in
private theorem retained_low_contacts {C I : Finset (Fin 67)} {u : Fin 67}
    (hCL : C ⊆ lows H) (hOld : ∀ x ∈ C, Bare G u x) (hI : G.IsIndepSet I)
    (hKept : 0 < (C ∩ I).card) :
    u ∉ I ∧ (C ∩ I).card ≤ bareContacts G (I \ H) u := by
  obtain ⟨x, hx⟩ := card_pos.mp hKept
  have hux := hOld x (mem_inter.mp hx).1
  refine ⟨fun hu => hI hu (mem_inter.mp hx).2 hux.1.ne hux.1, ?_⟩
  apply card_le_card
  intro y hy
  obtain ⟨hyC, hyI⟩ := mem_inter.mp hy
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyI, (mem_sdiff.mp (hCL hyC)).2⟩, hOld y hyC⟩

open Classical in
private theorem low_contacts_excess {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∉ I) :
    bareContacts G (I \ H) u - 2 ≤ ∑ y ∈ univ \ I, (bareContacts G I y - 2) := by
  have hPart := bareContacts_partition (G := G) (I := I) (H := H) u
  have hExcess := single_le_sum (f := fun y => bareContacts G I y - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hu⟩)
  omega

open Classical in
private theorem Context.eight_spoke_cap (c : Context G H) (v : Fin 67) : spokes G H v ≤ 8 :=
  ten_independence_low_set_card_le_eight c.fourFree c.no14 c.alpha c.lowGrade
    (bareNeighbors_independent G (lows H) v) (filter_subset _ _)

open Classical in
private theorem Context.near_eight_meets_high (c : Context G H)
    {C J : Finset (Fin 67)} {u v : Fin 67} (hv : v ∈ H) (hCL : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (hJ : G.IsIndepSet J)
    (hJL : J ⊆ lows H) (hJ8 : J.card = 8) (hKeep : 7 ≤ (C ∩ J).card) :
    0 < ordinaryContacts G J v := by
  by_contra! hZero
  have hMiss (x : Fin 67) (hx : x ∈ J) : ¬ G.Adj v x := by
    intro ha
    have hPos : 0 < ordinaryContacts G J v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, ha⟩⟩
    omega
  have hvOut : v ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 hv
  let I := insert v J
  have hI : G.IsIndepSet I := indep_insert_of_misses hJ hMiss
  have hI9 : I.card = 9 := by simp [I, hvOut, hJ8]
  have hOne : (I ∩ H).card = 1 := by
    have he : I ∩ H = {v} := by
      ext x
      simp only [I, mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | hxJ, hxH⟩
        · rfl
        · exact ((mem_sdiff.mp (hJL hxJ)).2 hxH).elim
      · rintro rfl
        exact ⟨Or.inl rfl, hv⟩
    rw [he, card_singleton]
  have hGrade (x : Fin 67) : bareDegree G x ≤ 10 :=
    (bare_degree_le_independence_number G x).trans_eq c.alpha
  have hICap := independent_bare_sum_high_low_cap c.lowGrade (I := I) (fun x _ => hGrade x)
  have hIPart := card_sdiff_add_card_inter I H
  obtain ⟨K, hK, hStep⟩ := c.nine_grows hI hI9 (by omega)
  have hK10 : K.card = 10 := by have := hStep.size; omega
  have hRank := ten_independent_high_count_ge_three c.fourFree c.no14 c.alpha c.lowGrade hK hK10
  have hGain := step_high_bound (H := H) hStep
  have hW3 : (K ∩ H).card = 3 := by omega
  have hKeptI : (C ∩ J).card ≤ (C ∩ I).card := by
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_insert_of_mem (mem_inter.mp hx).2⟩
  have hRetain := kept_through_step (C := C) hStep
  obtain ⟨huK, hContact⟩ := retained_low_contacts hCL hOld hK (by omega)
  have hCharge := low_contacts_excess (G := G) (H := H) huK
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hK
    (ordinary_local_of_maximum_independent hK (hK10.trans c.alpha.symm)) hK10
  have hRaw := bareDegree_sum_eq_effective_add_excess hK
  have hKCap := independent_bare_sum_high_low_cap c.lowGrade (I := K) (fun x _ => hGrade x)
  have hKPart := card_sdiff_add_card_inter K H
  omega

open Classical in
private theorem bare_grade_partition (v : Fin 67) :
    bareDegree G v = spokes G H v + bareContacts G H v := by
  have h := bareContacts_partition (G := G) (I := (univ : Finset (Fin 67))) (H := H) v
  rw [univ_inter] at h
  exact h.symm

open Classical in
private theorem Context.eight_spokes_grade (c : Context G H)
    {u : Fin 67} (h8 : spokes G H u = 8) : bareDegree G u = 8 := by
  let C := (lows H).filter (Bare G u)
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hC8 : C.card = 8 := h8
  have hCL : C ⊆ lows H := filter_subset _ _
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hIsolated (v : Fin 67) (hv : v ∈ H) : ¬ G.Adj u v := by
    intro huv
    have hContact := c.near_eight_meets_high hv hCL hOld hC hCL hC8 (by rw [inter_self, hC8]; decide)
    obtain ⟨x, hx⟩ := card_pos.mp hContact
    obtain ⟨hxC, hvx⟩ := mem_filter.mp hx
    exact (hOld x hxC).2 ⟨v, huv.symm, hvx⟩
  have hEmpty : H.filter (Bare G u) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact hIsolated v (mem_filter.mp hv).1 (mem_filter.mp hv).2.1
  have hHigh : bareContacts G H u = 0 := by
    change (H.filter (Bare G u)).card = 0
    rw [hEmpty, card_empty]
  rw [bare_grade_partition (H := H), h8, hHigh]

open Classical in
private theorem Context.high_singletons_clique (c : Context G H) {C : Finset (Fin 67)} {u a : Fin 67}
    (hu : u ∈ H) (hC : G.IsIndepSet C) (hC8 : C.card = 8) (hCL : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (ha : a ∈ C) :
    G.IsClique (fiber G C H a : Set (Fin 67)) := by
  intro v hv w hw hne
  by_contra hMiss
  have hvOut : v ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 (mem_filter.mp hv).1
  have hwOut : w ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 (mem_filter.mp hw).1
  let I := insert v (insert w (C.erase a))
  have ⟨hI, hISize⟩ := swap_two hC ha (fiber_private hv hvOut) (fiber_private hw hwOut) hne hMiss
  change G.IsIndepSet I at hI
  change I.card = C.card + 1 at hISize
  have hI9 : I.card = 9 := by omega
  have hIWidth : (I ∩ H).card ≤ 2 := by
    apply (card_le_card ?_).trans (card_le_two (a := v) (b := w))
    intro x hx
    obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
    rcases mem_insert.mp hxI with rfl | hxI
    · exact mem_insert_self _ _
    · rcases mem_insert.mp hxI with rfl | hxC
      · exact mem_insert_of_mem (mem_singleton_self _)
      · exact ((mem_sdiff.mp (hCL (mem_of_mem_erase hxC))).2 hxH).elim
  have hIKeep : 7 ≤ (C ∩ I).card := by
    have hSub : C.erase a ⊆ C ∩ I := fun x hx =>
      mem_inter.mpr ⟨mem_of_mem_erase hx, mem_insert_of_mem (mem_insert_of_mem hx)⟩
    have h := card_le_card hSub
    rw [card_erase_of_mem ha, hC8] at h
    exact h
  obtain ⟨huI, hIContact⟩ := retained_low_contacts hCL hOld hI (by omega)
  have hICharge := low_contacts_excess (G := G) (H := H) huI
  have hICap := independent_bare_sum_high_low_cap c.lowGrade (I := I)
    (fun x _ => (bare_degree_le_independence_number G x).trans_eq c.alpha)
  have hIPart := card_sdiff_add_card_inter I H
  obtain ⟨K, hK, hStep⟩ := c.nine_grows hI hI9 (by omega)
  have hK10 : K.card = 10 := by have := hStep.size; omega
  have hGain := step_high_bound (H := H) hStep
  have hRetain := kept_through_step (C := C) hStep
  obtain ⟨huK, hKContact⟩ := retained_low_contacts hCL hOld hK (by omega)
  have hCharge := single_le_sum (f := fun y => bareContacts G (K \ H) y)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hu, huK⟩)
  have hKPart := card_sdiff_add_card_inter K H
  have hHighPart := c.high_partition K
  have hKRaw := bareDegree_sum_eq_effective_add_excess hK
  have hKExcess := low_contacts_excess (G := G) (H := H) huK
  have hKFloor := effective_floor_at_local_ten c.fourFree c.no14 hK
    (ordinary_local_of_maximum_independent hK (hK10.trans c.alpha.symm)) hK10
  have hFour : (K ∩ H).card = 4 := by
    by_contra hOther
    have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := K)
      (fun x _ => (bare_degree_le_independence_number G x).trans_eq c.alpha)
    omega
  have hMarked := c.maximum_ten_spoke_budget hK hK10
  have hGradeSpokes (v : Fin 67) (_ : v ∈ K ∩ H) :
      bareDegree G v + 2 * spokes G H v ≤ 24 := by
    by_cases h8 : spokes G H v = 8
    · simp [c.eight_spokes_grade h8, h8]
    · have hSpoke := c.eight_spoke_cap v
      have hGrade := (bare_degree_le_independence_number G v).trans_eq c.alpha
      omega
  have hGradeSum := sum_le_sum (s := K ∩ H) hGradeSpokes
  rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hFour] at hGradeSum
  have hLow : (∑ v ∈ K \ H, bareDegree G v) ≤ 5 * (K \ H).card := by
    simpa [Nat.mul_comm] using
      (sum_le_sum (s := K \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2))
  have hSplit := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  omega

open Classical in
private theorem Context.low_local_ledger (c : Context G H) {C : Finset (Fin 67)}
    (hC : G.IsIndepSet C) (hCL : C ⊆ lows H) (hNo : ¬ enlargesIn G C (lows H)) :
    (∀ a ∈ C, G.IsClique (fiber G C (lows H \ C) a : Set (Fin 67))) ∧
    2 * (59 - C.card) + (∑ v ∈ H, ordinaryContacts G C v) ≤
      13 * C.card + (oneContact G C (lows H \ C)).card := by
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hC hCL hNo
  have hInc := induced_incidence_bound hC hCL hDom
  have hL : (lows H).card = 59 := by simp [lows, card_sdiff, c.eight]
  rw [hL] at hInc
  have hDeg := c.degree_sum C
  have hSplit : (∑ a ∈ C, ordinaryContacts G (lows H) a) +
      (∑ a ∈ C, ordinaryContacts G H a) = ∑ a ∈ C, G.degree a := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun v _ => ordinary_degree_high_low_partition G H v)
  have hSwap : (∑ a ∈ C, ordinaryContacts G H a) = ∑ v ∈ H, ordinaryContacts G C v := by
    calc
      _ = ∑ a ∈ C, (H.bipartiteAbove G.Adj a).card := rfl
      _ = ∑ v ∈ H, (C.bipartiteBelow G.Adj v).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      _ = _ := by
        apply sum_congr rfl
        intro v _
        change (C.bipartiteBelow G.Adj v).card = (C.filter (G.Adj v)).card
        congr 1
        ext a
        simp [G.adj_comm v a]
  rw [hSwap] at hSplit
  exact ⟨hFib, by omega⟩

open Classical in
private theorem Context.low_private_bound (c : Context G H) {C : Finset (Fin 67)}
    (hFib : ∀ a ∈ C, G.IsClique (fiber G C (lows H \ C) a : Set (Fin 67))) :
    (oneContact G C (lows H \ C)).card ≤ 2 * C.card := by
  rw [← sum_fiber_sizes]
  simpa [Nat.mul_comm] using
    (sum_le_sum (s := C) (fun a ha => fiber_card_le_two c.fourFree (hFib a ha)))

open Classical in
private theorem Context.combined_private_bound (c : Context G H) {C : Finset (Fin 67)} {u : Fin 67}
    (hu : u ∈ H) (hC : G.IsIndepSet C) (hC8 : C.card = 8) (hCL : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x)
    (hFib : ∀ a ∈ C, G.IsClique (fiber G C (lows H \ C) a : Set (Fin 67))) :
    (oneContact G C (lows H \ C)).card + (oneContact G C H).card ≤ 16 := by
  have hEach (a : Fin 67) (ha : a ∈ C) :
      (fiber G C (lows H \ C) a).card + (fiber G C H a).card ≤ 2 := by
    let L := lows H \ C
    have hCross (v x : Fin 67) (hv : v ∈ fiber G C H a) (hx : x ∈ fiber G C L a) :
        G.Adj v x :=
      low_holder_seen hC hCL hC8 ha hv hx (fun K hKL hK hK8 hKeep =>
        c.near_eight_meets_high (mem_filter.mp hv).1 hCL hOld hK hKL hK8 hKeep)
    have hHigh := c.high_singletons_clique hu hC hC8 hCL hOld ha
    have hUnion : fiber G C (L ∪ H) a = fiber G C L a ∪ fiber G C H a := by
      simp only [fiber, filter_union]
    have hClique : G.IsClique (fiber G C (L ∪ H) a : Set (Fin 67)) := by
      intro x hx y hy hne
      change x ∈ fiber G C (L ∪ H) a at hx
      change y ∈ fiber G C (L ∪ H) a at hy
      rw [hUnion] at hx hy
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hFib a ha hx hy hne
      · exact (hCross y x hy hx).symm
      · exact hCross x y hx hy
      · exact hHigh hx hy hne
    have hDis : Disjoint (fiber G C L a) (fiber G C H a) := disjoint_left.mpr fun _ hx hy =>
      (mem_sdiff.mp ((mem_sdiff.mp (mem_filter.mp hx).1).1)).2 (mem_filter.mp hy).1
    have hBound := fiber_card_le_two c.fourFree hClique
    rw [hUnion, card_union_of_disjoint hDis] at hBound
    exact hBound
  have h := sum_le_sum (s := C) hEach
  rw [sum_add_distrib, sum_fiber_sizes G C (lows H \ C), sum_fiber_sizes G C H,
    sum_const, smul_eq_mul, hC8] at h
  exact h

open Classical in
private theorem Context.seven_spoke_cap (c : Context G H) : ∀ u ∈ H, spokes G H u ≤ 7 := by
  intro u hu
  by_contra! hLarge
  let C := (lows H).filter (Bare G u)
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC8 : C.card = 8 := by
    have hCap := c.eight_spoke_cap u
    change C.card ≤ 8 at hCap
    change 7 < C.card at hLarge
    omega
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hNo : ¬ enlargesIn G C (lows H) := by
    rintro ⟨J, hJL, hJ, hSize, _⟩
    have hCap := ten_independence_low_set_card_le_eight c.fourFree c.no14 c.alpha c.lowGrade hJ hJL
    omega
  obtain ⟨hFib, hBudget⟩ := c.low_local_ledger hC hCL hNo
  have hQ := c.low_private_bound hFib
  have hCombined := c.combined_private_bound hu hC hC8 hCL hOld hFib
  rw [hC8] at hBudget hQ
  have hMeet (v : Fin 67) (hv : v ∈ H) : 0 < ordinaryContacts G C v :=
    c.near_eight_meets_high hv hCL hOld hC hCL hC8 (by rw [inter_self, hC8]; decide)
  have hu8 : ordinaryContacts G C u = 8 := by
    change (C.filter (G.Adj u)).card = 8
    rw [filter_eq_self.mpr (fun x hx => (hOld x hx).1), hC8]
  have hPeers : (H.erase u).card = 7 := by rw [card_erase_of_mem hu, c.eight]
  have hErase := sum_erase_add H (ordinaryContacts G C) hu
  rw [hu8] at hErase
  have hAtLeast : 7 ≤ ∑ v ∈ H.erase u, ordinaryContacts G C v := by
    simpa [hPeers] using
      (sum_le_sum (s := H.erase u) (f := fun _ => (1 : Nat))
        (fun v hv => hMeet v (mem_of_mem_erase hv)))
  have hExtra (v : Fin 67) (hv : v ∈ H.erase u) :
      2 ≤ ordinaryContacts G C v + (if ordinaryContacts G C v = 1 then 1 else 0) := by
    have hPos := hMeet v (mem_of_mem_erase hv)
    split <;> omega
  have hCount : (∑ v ∈ H.erase u, if ordinaryContacts G C v = 1 then (1 : Nat) else 0) =
      (oneContact G C H).card := by
    rw [← sum_filter]
    have he : (H.erase u).filter (fun v => ordinaryContacts G C v = 1) = oneContact G C H := by
      ext v
      simp only [oneContact, mem_filter, mem_erase]
      constructor
      · exact fun h => ⟨h.1.2, h.2⟩
      · rintro ⟨hv, hOne⟩
        refine ⟨⟨?_, hv⟩, hOne⟩
        rintro rfl
        omega
    rw [he, sum_const, smul_eq_mul, mul_one]
  have hExtraSum := sum_le_sum (s := H.erase u) hExtra
  rw [sum_add_distrib, hCount, sum_const, smul_eq_mul, hPeers] at hExtraSum
  omega

open Classical in
private theorem Context.omitted_low_contacts_three (c : Context G H)
    (hSpoke : ∀ v ∈ H, spokes G H v ≤ 7) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) {u : Fin 67} (hu : u ∈ H \ I) :
    bareContacts G (I \ H) u ≤ 3 := by
  have hBudget := c.maximum_ten_budget hI hI10 hSpoke
  have hCharge := single_le_sum (f := fun y => bareContacts G (I \ H) y)
    (fun _ _ => Nat.zero_le _) hu
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  omega

open Classical in
/-- A grade-ten center forces a bare star whose leaves have seven low spokes. -/
private theorem Context.bare_ten_star (c : Context G H)
    (hSpoke : ∀ v ∈ H, spokes G H v ≤ 7) {u : Fin 67} (hu10 : bareDegree G u = 10) :
    u ∈ H ∧ ∀ v ∈ H, v ≠ u → Bare G u v ∧ spokes G H v = 7 ∧ bareDegree G v = 8 := by
  have huH : u ∈ H := by
    by_contra hu
    have hLow := c.lowGrade u hu
    omega
  let I := univ.filter (Bare G u)
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ u
  have hI10 : I.card = 10 := hu10
  have huI : u ∉ I := fun h => G.irrefl (mem_filter.mp h).2.1
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨huH, huI⟩
  have hThree := c.omitted_low_contacts_three hSpoke hI hI10 huOut
  have hLowContact : bareContacts G (I \ H) u = (I \ H).card := by
    change ((I \ H).filter (Bare G u)).card = (I \ H).card
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2)]
  have hPart := card_sdiff_add_card_inter I H
  have hParts := c.high_partition I
  have hOmit : 0 < (H \ I).card := card_pos.mpr ⟨u, huOut⟩
  have hWidth : (I ∩ H).card = 7 := by omega
  have hCharge := single_le_sum (f := fun y => bareContacts G (I \ H) y)
    (fun _ _ => Nat.zero_le _) huOut
  have hBudget := c.maximum_ten_spoke_budget hI hI10
  have hEach (v : Fin 67) (hv : v ∈ I ∩ H) : spokes G H v ≤ 7 := hSpoke v (mem_inter.mp hv).2
  have hSumCap := sum_le_sum (s := I ∩ H) hEach
  rw [sum_const, smul_eq_mul, hWidth] at hSumCap
  have hSumEq : (∑ v ∈ I ∩ H, spokes G H v) = ∑ _v ∈ I ∩ H, (7 : Nat) := by
    rw [sum_const, smul_eq_mul, hWidth]
    omega
  have hEachSeven := (sum_eq_sum_iff_of_le hEach).mp hSumEq
  have hPeers : I ∩ H = H.erase u := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
      exact mem_erase.mpr ⟨fun he => huI (he ▸ hvI), hvH⟩
    · rw [card_erase_of_mem huH, c.eight, hWidth]
  refine ⟨huH, ?_⟩
  intro v hvH hvu
  have hvSelected : v ∈ I ∩ H := by rw [hPeers]; exact mem_erase.mpr ⟨hvu, hvH⟩
  have hvI := (mem_inter.mp hvSelected).1
  have huv := (mem_filter.mp hvI).2
  have hvuBare : Bare G v u :=
    ⟨huv.1.symm, fun ⟨w, hwv, hwu⟩ => huv.2 ⟨w, hwu, hwv⟩⟩
  have hNeighbors : H.filter (Bare G v) = {u} := by
    ext x
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hxH, hvx⟩
      by_contra hxu
      have hxSelected : x ∈ I ∩ H := by rw [hPeers]; exact mem_erase.mpr ⟨hxu, hxH⟩
      exact hI hvI (mem_inter.mp hxSelected).1 hvx.1.ne hvx.1
    · rintro rfl
      exact ⟨huH, hvuBare⟩
  have hHighOne : bareContacts G H v = 1 := by
    change (H.filter (Bare G v)).card = 1
    rw [hNeighbors, card_singleton]
  have hSeven := hEachSeven v hvSelected
  exact ⟨huv, hSeven, by rw [bare_grade_partition (H := H), hSeven, hHighOne]⟩

open Classical in
private theorem Context.nine_grows_with_five_spokes (c : Context G H)
    (hSpoke : ∀ v ∈ H, spokes G H v ≤ 7) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hWidth : (I ∩ H).card ≤ 2)
    (hu : u ∉ I) (hContact : 5 ≤ bareContacts G (I \ H) u) :
    ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ OrdinaryEnlargementStep G I K := by
  apply c.nine_grows hI hI9
  have hPart := card_sdiff_add_card_inter I H
  by_cases hStar : ∃ z, bareDegree G z = 10
  · obtain ⟨z, hz⟩ := hStar
    obtain ⟨_, hLeaves⟩ := c.bare_ten_star hSpoke hz
    by_cases hzI : z ∈ I
    · have hOne : (I ∩ H).card ≤ 1 := by
        have hSub : I ∩ H ⊆ {z} := by
          intro v hv
          by_contra hOut
          obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
          have hvz : v ≠ z := fun he => hOut (mem_singleton.mpr he)
          have hzv := (hLeaves v hvH hvz).1
          exact hI hzI hvI hzv.1.ne hzv.1
        exact (card_le_card hSub).trans_eq (card_singleton z)
      have hRaw := independent_bare_sum_high_low_cap c.lowGrade (I := I)
        (fun v _ => (bare_degree_le_independence_number G v).trans_eq c.alpha)
      omega
    · have hRaw := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := 8)
        (fun v hv => (hLeaves v (mem_inter.mp hv).2
          (fun he => hzI (he ▸ (mem_inter.mp hv).1))).2.2.le)
      omega
  · have hCharge := low_contacts_excess (G := G) (H := H) hu
    have hGrade (v : Fin 67) : bareDegree G v ≤ 9 := by
      have hMax := (bare_degree_le_independence_number G v).trans_eq c.alpha
      have hNot : bareDegree G v ≠ 10 := fun he => hStar ⟨v, he⟩
      omega
    have hRaw := independent_bare_sum_high_low_cap c.lowGrade (I := I) (fun v _ => hGrade v)
    omega

open Classical in
private theorem Context.low_eight_not_local (c : Context G H) {J : Finset (Fin 67)} {u : Fin 67}
    (hJ : G.IsIndepSet J) (hJ8 : J.card = 8) (hu : u ∉ J)
    (hContact : 6 ≤ bareContacts G (J \ H) u) :
    ¬ OrdinaryLocal G J := by
  intro hLocal
  have hBudget := ordinary_local_deficit_private_excess_bound (P := ∅) c.fourFree hJ hLocal
    (empty_subset _) (by simp) (fun v _ => c.degree v)
  have hCharge := low_contacts_excess (G := G) (H := H) hu
  rw [card_empty, add_zero, hJ8] at hBudget
  omega

open Classical in
private theorem Context.six_spoke_cap (c : Context G H)
    (hSpoke : ∀ v ∈ H, spokes G H v ≤ 7) :
    ∀ u ∈ H, spokes G H u ≤ 6 := by
  intro u hu
  by_contra! hLarge
  let C := (lows H).filter (Bare G u)
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC7 : C.card = 7 := by
    have hBound := hSpoke u hu
    change C.card ≤ 7 at hBound
    change 6 < C.card at hLarge
    omega
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hEight : H.card ≤ 10 := by rw [c.eight]; decide
  obtain ⟨J, hJL, hJ, hJSize, hJLost⟩ :=
    bare_low_seven_enlarges_of_at_most_ten_highs c.fourFree hEight c.degree hu hCL hC7 hOld
  have hJ8 : J.card = 8 := by omega
  have hJPart := card_sdiff_add_card_inter C J
  have hKeepJ : 6 ≤ (C ∩ J).card := by omega
  obtain ⟨huJ, hJBare⟩ := retained_low_contacts hCL hOld hJ (by omega)
  have hNot := c.low_eight_not_local hJ hJ8 huJ (by omega)
  obtain ⟨I, hI, hStepI⟩ := exists_ordinary_enlargement_step hJ hNot
  have hI9 : I.card = 9 := by have := hStepI.size; omega
  have hIWidth : (I ∩ H).card ≤ 2 := by
    have hGain := step_high_bound (H := H) hStepI
    rw [low_inter_empty hJL, card_empty, zero_add] at hGain
    exact hGain
  have hKeepI := kept_through_step (C := C) hStepI
  obtain ⟨huI, hIContact⟩ := retained_low_contacts hCL hOld hI (by omega)
  obtain ⟨K, hK, hStepK⟩ := c.nine_grows_with_five_spokes hSpoke hI hI9 hIWidth huI (by omega)
  have hK10 : K.card = 10 := by have := hStepK.size; omega
  have hKeepK := kept_through_step (C := C) hStepK
  obtain ⟨huK, hKContact⟩ := retained_low_contacts hCL hOld hK (by omega)
  have hKThree := c.omitted_low_contacts_three hSpoke hK hK10 (mem_sdiff.mpr ⟨hu, huK⟩)
  omega

open Classical in
private theorem Context.impossible (c : Context G H) : False := by
  have hSeven := c.seven_spoke_cap
  have hSix := c.six_spoke_cap hSeven
  have hGrade (v : Fin 67) : bareDegree G v ≤ 9 := by
    by_contra! hLarge
    have hMax := (bare_degree_le_independence_number G v).trans_eq c.alpha
    obtain ⟨hvH, hLeaves⟩ := c.bare_ten_star hSeven (show bareDegree G v = 10 by omega)
    have hPeers : (H.erase v).card = 7 := by rw [card_erase_of_mem hvH, c.eight]
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (H.erase v).card by omega)
    have hwH := mem_of_mem_erase hw
    have hwSeven := (hLeaves w hwH (ne_of_mem_erase hw)).2.1
    have hwSix := hSix w hwH
    omega
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI10 := hMax.card_eq.trans c.alpha
  have hWidth := ten_independent_high_count_ge_three c.fourFree c.no14 c.alpha c.lowGrade
    hMax.isIndepSet hI10
  have hBudget := c.maximum_ten_budget hMax.isIndepSet hI10 hSix
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hRaw := bareDegree_sum_eq_effective_add_excess hMax.isIndepSet
  have hRawCap := independent_bare_sum_high_low_cap c.lowGrade (I := I) (fun v _ => hGrade v)
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hMax.isIndepSet
    (ordinary_local_of_maximum_independent hMax.isIndepSet hMax.card_eq) hI10
  omega

end
end Erdos151.Order67.EightHighTen

namespace Erdos151.Order67

/-- With exactly eight highs, ordinary independence ten forces a safe fourteen-set. -/
theorem eight_high_independence_ten_impossible {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 8)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5) : False :=
  EightHighTen.Context.impossible ⟨hG, hNo14, hH, hAlpha, hLow⟩

#print axioms eight_high_independence_ten_impossible

end Erdos151.Order67
