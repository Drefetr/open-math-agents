import Order67TwelveHighTwelveNoEightSeven
import Order67AtMostFiveHighCommon
import Order67PrivateGroups
import Order67TenHighNineLedger

/-! When all twelve highs have seven bare low neighbors. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open AtMostFiveHigh (enlargesIn induced_local_of_no_enlargement oneContact sum_fiber_sizes
  fiber_card_le_two induced_incidence_bound ordinaryContacts)
open ElevenHighThirteen (lows spokes effective bare_grade_spoke_split)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem degree_bound (c : Context G H) (v : Fin 67) : G.degree v ≤ 13 := by
  simpa using c.many.no14 (G.neighborFinset v)
    (Erdos151.Pack_Clique151Pivot_good_neighborhood G c.many.fourFree v)

open Classical in
private theorem Context.no_narrow_independent_set_when_all_seven (c : Context G H)
    (hAlpha : G.indepNum = 12)
    (hCap : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hMax : ∀ {I : Finset (Fin 67)}, G.IsIndepSet I → I.card = 12 → I ∩ H = H)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I)
    (hI9 : 9 ≤ I.card) (hI11 : I.card ≤ 11) (hWidth : (I ∩ H).card ≤ 3 * (I.card - 8)) : False := by
  obtain ⟨J, m, hJ, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hI
  have hSize := (enlargement_chain_bounds hChain).1
  have hW := enlargement_chain_high_count (H := H) hChain
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  by_cases hJ12 : J.card = 12
  · rw [hMax hJ hJ12, c.twelve] at hW
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ v ∈ J, bareDegree G v) = effective G J + _ at hRaw
  have hGrade := independent_bare_sum_high_low_cap (I := J) (r := 7) c.many.lowGrade
    (fun v hv => hCap v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter J H
  have hCases : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 := by omega
  rcases hCases with h | h | h
  · have : 52 ≤ effective G J := effective_floor_at_local_nine c.many.fourFree c.many.no14 hJ hLocal h
    omega
  · have : 63 ≤ effective G J := effective_floor_at_local_ten c.many.fourFree c.many.no14 hJ hLocal h
    omega
  · have : 74 ≤ effective G J := effective_floor_at_local_eleven c.many.fourFree c.many.no14 hJ hLocal h
    omega

open Classical in
private theorem Context.all_seven_low_eight_impossible (c : Context G H)
    (hNoNine : ∀ {I : Finset (Fin 67)}, G.IsIndepSet I → I.card = 9 → (I ∩ H).card ≤ 2 → False)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ8 : J.card = 8) (hJL : J ⊆ lows H)
    {u : Fin 67} (hu : u ∈ H) (hKeep : 6 ≤ bareContacts G J u) : False := by
  have hJHigh : (J ∩ H).card = 0 := by
    rw [ElevenHighThirteen.low_inter_empty hJL, card_empty]
  have hLocal : OrdinaryLocal G J := by
    by_contra hNot
    obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ hNot
    have hWidth := ElevenHighThirteen.step_high_bound (H := H) hStep
    have hI9 : I.card = 9 := by rw [hStep.size, hJ8]
    exact hNoNine hI hI9 (by omega)
  have hPrivate := ordinary_private_budget_of_local (P := ∅) c.many.fourFree hLocal
    (empty_subset _) (by simp)
  have hLedger := ordinary_private_card_add_degree_sum hJ hLocal.1
  have hDegreeSum := sum_le_sum (s := J) (fun v _ => degree_bound c v)
  rw [sum_const, smul_eq_mul, hJ8] at hDegreeSum
  have huJ : u ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 hu
  have hCharge := single_le_sum (s := univ \ J) (f := fun v => (J.filter (G.Adj v)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huJ⟩)
  have hRetained : bareContacts G J u ≤ (J.filter (G.Adj u)).card :=
    card_le_card (fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩)
  omega

open Classical in
theorem Context.no_eight_impossible_when_all_seven (c : Context G H) (hAlpha : G.indepNum = 12)
    (hSeven : ∀ v ∈ H, spokes G H v = 7)
    (hGrade : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8) : False := by
  have hSpokes (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 7 := (hSeven v hv).le
  have hMax {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI12 : I.card = 12) : I ∩ H = H := by
    rw [(c.no_eight_maximum_high_support hAlpha hSpokes hGrade hI hI12).1, filter_eq_self.mpr hSeven]
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hH : G.IsIndepSet H := by
    rw [← hMax hI.isIndepSet (hI.card_eq.trans hAlpha)]
    exact hI.isIndepSet.mono (coe_subset.mpr inter_subset_left)
  have hCap (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 7 := by
    have hEmpty : H.filter (Bare G v) = ∅ := filter_eq_empty_iff.mpr fun w hw h =>
      hH hv hw h.1.ne h.1
    have hCut := bare_grade_spoke_split (G := G) (H := H) v
    change bareDegree G v = spokes G H v + (H.filter (Bare G v)).card at hCut
    rw [hEmpty, card_empty, add_zero, hSeven v hv] at hCut
    omega
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < H.card by rw [c.twelve]; decide)
  let C := (lows H).filter (Bare G u)
  have hC7 : C.card = 7 := hSeven u hu
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  by_cases hEnlarge : enlargesIn G C (lows H)
  · obtain ⟨J, hJL, hJ, hSize, hLost⟩ := hEnlarge
    have hCut := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ J.filter (Bare G u) := fun v hv =>
      mem_filter.mpr ⟨(mem_inter.mp hv).2, hOld v (mem_inter.mp hv).1⟩
    have hKeep : (C ∩ J).card ≤ bareContacts G J u := card_le_card hSub
    exact c.all_seven_low_eight_impossible
      (fun hI hI9 hWidth => c.no_narrow_independent_set_when_all_seven hAlpha hCap hMax hI
        (by omega) (by omega) (by omega))
      hJ (by omega) hJL hu (by omega)
  · obtain ⟨hDom, hClique⟩ := induced_local_of_no_enlargement hC hCL hEnlarge
    have hPrivate : (oneContact G C (lows H \ C)).card ≤ 14 := by
      rw [← sum_fiber_sizes]
      simpa [hC7] using sum_le_sum (s := C) (fun a ha =>
        fiber_card_le_two c.many.fourFree (hClique a ha))
    have hL55 : (lows H).card = 55 := by simp [lows, card_sdiff, c.twelve]
    have hInc := induced_incidence_bound hC hCL hDom
    change 2 * ((lows H).card - C.card) ≤
      (∑ a ∈ C, ordinaryContacts G (lows H) a) + (oneContact G C (lows H \ C)).card at hInc
    have hDegree := sum_le_sum (s := C) (fun a _ => degree_bound c a)
    simp only [sum_const, smul_eq_mul, hC7] at hDegree
    have hTogether : (∑ a ∈ C, ordinaryContacts G (lows H) a) +
        (∑ w ∈ H, ordinaryContacts G C w) = ∑ a ∈ C, G.degree a := by
      rw [← sum_ordinary_contacts_comm C H, ← sum_add_distrib]
      exact sum_congr rfl (fun a _ => ordinary_degree_high_low_partition G H a)
    have hCenter : ordinaryContacts G C u = 7 := by
      change (C.filter (G.Adj u)).card = 7
      rw [filter_eq_self.mpr (fun v hv => (hOld v hv).1), hC7]
    let R := H.erase u
    let M := R.filter fun w => ¬ 0 < ordinaryContacts G C w
    have hErase := sum_erase_add H (ordinaryContacts G C) hu
    have hTouch := sum_le_sum (s := R.filter fun w => 0 < ordinaryContacts G C w)
      (fun w hw => show 1 ≤ ordinaryContacts G C w from (mem_filter.mp hw).2)
    rw [sum_const, smul_eq_mul, mul_one] at hTouch
    have hSub := sum_le_sum_of_subset_of_nonneg (f := ordinaryContacts G C)
      (filter_subset (fun w => 0 < ordinaryContacts G C w) R) (fun _ _ _ => Nat.zero_le _)
    have hCut := card_filter_add_card_filter_not (s := R) (fun w => 0 < ordinaryContacts G C w)
    have hR11 : R.card = 11 := by change (H.erase u).card = 11; rw [card_erase_of_mem hu, c.twelve]
    change _ + M.card = _ at hCut
    change (∑ w ∈ R, ordinaryContacts G C w) + ordinaryContacts G C u = _ at hErase
    obtain ⟨T, hTM, hT3⟩ := exists_subset_card_eq (show 3 ≤ M.card by omega)
    have hTH : T ⊆ H := fun w hw => mem_of_mem_erase (mem_filter.mp (hTM hw)).1
    let J := C ∪ T
    have hInd : G.IsIndepSet J := by
      have hMiss (w : Fin 67) (hw : w ∈ T) (a : Fin 67) (ha : a ∈ C) : ¬G.Adj w a := fun h =>
        (mem_filter.mp (hTM hw)).2 (card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, h⟩⟩)
      intro x hx y hy hne hEdge
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hC hx hy hne hEdge
      · exact hMiss y hy x hx hEdge.symm
      · exact hMiss x hx y hy hEdge
      · exact hH (hTH hx) (hTH hy) hne hEdge
    have hDis : Disjoint C T := Finset.disjoint_left.mpr (fun v hv hw => (mem_sdiff.mp (hCL hv)).2 (hTH hw))
    have hJ10 : J.card = 10 := by change (C ∪ T).card = 10; rw [card_union_of_disjoint hDis, hC7, hT3]
    have hJT : J ∩ H ⊆ T := by
      intro w hw
      exact (mem_union.mp (mem_inter.mp hw).1).resolve_left (fun h => (mem_sdiff.mp (hCL h)).2 (mem_inter.mp hw).2)
    have hWidth := (card_le_card hJT).trans_eq hT3
    exact c.no_narrow_independent_set_when_all_seven hAlpha hCap hMax hInd
      (by omega) (by omega) (by omega)

#print axioms Context.no_eight_impossible_when_all_seven

end Erdos151.Order67.TwelveHighUpper
