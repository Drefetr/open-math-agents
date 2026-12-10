import Order67ThirteenHighElevenFiveNineSevenSuccessorProfile

/-! A local ten-set retaining six spokes from a (9,7) center must have
four high vertices. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
/-- In the five-isolate branch, an ordinary-local independent ten-set cannot
have at most three vertices in H while retaining six low bare contacts at an
omitted eight-spoke center. -/
theorem rank_eleven_five_eights_no_local_ten_width_le_three_six_retained
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (hu7 : spokes G H u = 7) (hI : G.IsIndepSet I)
    (hI10 : I.card = 10) (hLocal : OrdinaryLocal G I)
    (hWidth : (I ∩ H).card ≤ 3)
    (hRet : 6 ≤ bareContacts G (I \ H) u)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5) : False := by
  classical
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let δ := ∑ v ∈ S, (7 - spokes G H v)
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hAll : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hEx : 4 ≤ ∑ v ∈ univ \ I, (bareContacts G I v - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hEach : ∀ v ∈ S, bareDegree G v ≤ 11 := by
    intro v hv
    exact (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha)
  have hHigh := sum_le_sum hEach
  rw [sum_const, smul_eq_mul] at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hPart := sum_sdiff (f := fun v => bareDegree G v) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ v ∈ I \ H, bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hPart
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  change S.card ≤ 3 at hWidth
  have hThree : S.card = 3 := by omega
  have hTotal : 67 ≤ ∑ x ∈ I, bareDegree G x := by rw [hRaw]; omega
  have hLow35 : (∑ v ∈ I \ H, bareDegree G v) ≤ 35 := by omega
  have hSumLower : 32 ≤ ∑ v ∈ S, bareDegree G v := by omega
  have hNoU : I ∩ U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hvU := (mem_inter.mp hv).2
    have hvS : v ∈ S := mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_filter.mp hvU).1⟩
    have hv8 := (mem_filter.mp hvU).2
    have hGrade := rank_eleven_five_eights_grade_eight c hH hAlpha hMany
      (mem_inter.mp hvS).2 hv8
    have hV : bareDegree G v = 8 := hGrade
    have hSUpper : (∑ x ∈ S, bareDegree G x) ≤ 8 + 2 * 11 := by
      have hEachUpper : ∀ x ∈ S, bareDegree G x ≤ if x = v then 8 else 11 := by
        intro x hx
        by_cases hxv : x = v
        · subst x
          simp [hV]
        · simp [hxv]
          exact hEach x hx
      have h := sum_le_sum hEachUpper
      have hRest : (∑ x ∈ S.erase v, bareDegree G x) ≤ 2 * 11 := by
        have hEachRest : ∀ x ∈ S.erase v, bareDegree G x ≤ 11 := by
          intro x hx
          exact hEach x (Finset.mem_of_mem_erase hx)
        have h := sum_le_sum hEachRest
        rw [sum_const, smul_eq_mul, card_erase_of_mem hvS, hThree] at h
        exact h
      have hSplit := sum_erase_add S (fun x => bareDegree G x) hvS
      rw [hV] at hSplit
      omega
    omega
  have hDelta : 5 ≤ δ := by
    have hDefEq : (∑ v ∈ S, (bareDegree G v + (11 - bareDegree G v))) = S.card * 11 := by
      calc
        _ = ∑ _v ∈ S, (11 : ℕ) := by
          apply sum_congr rfl
          intro v hv
          have hb := hEach v hv
          omega
        _ = _ := by simp
    rw [sum_add_distrib] at hDefEq
    have hDef : (∑ v ∈ S, (11 - bareDegree G v)) ≤ 1 := by
      rw [hThree] at hDefEq
      omega
    have hEachDelta : ∀ v ∈ S,
        2 ≤ (7 - spokes G H v) + (11 - bareDegree G v) := by
      intro v hv
      have hDeg : 10 ≤ bareDegree G v := by
        have hTerm := single_le_sum (s := S) (f := fun x => 11 - bareDegree G x)
          (fun _ _ => Nat.zero_le _) hv
        omega
      by_cases h11 : bareDegree G v = 11
      · have hSp := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha
          (mem_inter.mp hv).2 h11
        omega
      · have hb := hEach v hv
        have h10 : bareDegree G v = 10 := by omega
        have hSp := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha
          (mem_inter.mp hv).2 h10
        omega
    have h := sum_le_sum hEachDelta
    rw [sum_add_distrib, sum_const, smul_eq_mul, hThree] at h
    omega
  have hMark := rank_eleven_marked_budget_with_shortages c hH hAlpha hI huH huI hFloor
  have huNot8 : spokes G H u ≠ 8 := by omega
  simp only [huNot8] at hMark
  change 63 + U.card + bareContacts G (I \ H) u + δ + _ + _ ≤
    5 * I.card + 26 + 2 * (I ∩ U).card at hMark
  change U.card = 5 at hMany
  simp [hNoU] at hMark
  omega

#print axioms rank_eleven_five_eights_no_local_ten_width_le_three_six_retained

open Classical in
/-- If the ten-set successor is local, its H-width is forced to four. The
two added vertices can raise the bare row's width two by at most two, while
width at most three is excluded by the local budget above. -/
theorem rank_eleven_five_eights_nine_seven_local_successor_width_eq_four
    {G : SimpleGraph (Fin 67)} {H K : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp9 : bareDegree G p = 9) (hp7 : spokes G H p = 7)
    (hK : G.IsIndepSet K) (hK10 : K.card = 10) (hLocal : OrdinaryLocal G K)
    (hRet : 6 ≤ bareContacts G (K \ H) p) (hNew : (K \ ManyHigh.bareRow G p).card ≤ 2) :
    (K ∩ H).card = 4 := by
  classical
  let B := ManyHigh.bareRow G p
  have hB9 : B.card = 9 := (TwelveHighUpper.bare_row_card p).trans hp9
  have hBWidth : (B ∩ H).card = 2 := by
    have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) p).1
    change (B ∩ H).card + spokes G H p = bareDegree G p at hCut
    omega
  have hSub : K ∩ H ⊆ (B ∩ H) ∪ (K \ B) := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact Finset.mem_union.mpr (Or.inl (mem_inter.mpr ⟨hxB, (mem_inter.mp hx).2⟩))
    · exact Finset.mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨(mem_inter.mp hx).1, hxB⟩))
  have hNew' : (K \ B).card ≤ 2 := by simpa [B] using hNew
  have hWidth : (K ∩ H).card ≤ 4 := by
    have h := card_le_card hSub
    have hu := card_union_le (B ∩ H) (K \ B)
    rw [hBWidth] at hu
    omega
  have hWidthLower : 4 ≤ (K ∩ H).card := by
    by_contra! h
    exact rank_eleven_five_eights_no_local_ten_width_le_three_six_retained
      c hH hAlpha hpH hp7 hK hK10 hLocal (by omega) hRet
      (by omega)
  omega

open Classical in
/-- The constructed first enlargement carries the six-contact and two-isolate
bounds; its local branch is confined to H-width four. -/
theorem rank_eleven_five_eights_nine_seven_successor_local_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp9 : bareDegree G p = 9) (hp7 : spokes G H p = 7) :
    ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ K.card = 10 ∧
      6 ≤ bareContacts G (K \ H) p ∧
      (K ∩ H.filter fun y => spokes G H y = 8).card ≤ 2 ∧
      (OrdinaryLocal G K → (K ∩ H).card = 4) := by
  classical
  let U := H.filter fun y => spokes G H y = 8
  let B := ManyHigh.bareRow G p
  have hB : G.IsIndepSet B := TwelveHighUpper.bare_row_independent p
  have hB9 : B.card = 9 := (TwelveHighUpper.bare_row_card p).trans hp9
  have hNotLocal := rank_eleven_five_eights_nine_seven_bare_set_not_local
    c hH hAlpha hMany hpH hp9 hp7
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hB hNotLocal
  have hK10 : K.card = 10 := by rw [hStep.size, hB9]
  have hChain : EnlargementChain B K 1 := .step hStep.size hStep.lost (.refl K)
  have hNew : (K \ B).card ≤ 2 := (enlargement_chain_bounds hChain).2.2
  have hBU : B ∩ U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hqU := (mem_inter.mp hq).2
    have hqB := (mem_inter.mp hq).1
    exact (rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
      (mem_filter.mp hqU).1 (mem_filter.mp hqU).2 hpH
      (mem_filter.mp hqB).2.1.symm).elim
  have hSelected : (K ∩ U).card ≤ 2 := by
    have hSub : K ∩ U ⊆ K \ B := by
      intro q hq
      have hqU := (mem_inter.mp hq).2
      have hqNotB : q ∉ B := by
        intro hqB
        have h : q ∈ B ∩ U := mem_inter.mpr ⟨hqB, hqU⟩
        rw [hBU] at h
        exact Finset.notMem_empty q h
      exact mem_sdiff.mpr ⟨(mem_inter.mp hq).1, hqNotB⟩
    exact (card_le_card hSub).trans hNew
  have hRet : 6 ≤ bareContacts G (K \ H) p := by
    let C := (ElevenHighThirteen.lows H).filter (Bare G p)
    have hCcard : C.card = 7 := by
      change spokes G H p = 7
      simpa [C, spokes] using hp7
    have hCsubset : C ⊆ B := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
    have hLoss : (C \ K).card ≤ 1 := by
      have hSub : C \ K ⊆ B \ K := by
        intro x hx
        exact mem_sdiff.mpr ⟨hCsubset (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
      exact (card_le_card hSub).trans hStep.lost
    have hRetC : 6 ≤ (C ∩ K).card := by
      have hPart := card_sdiff_add_card_inter C K
      change (C \ K).card + (C ∩ K).card = C.card at hPart
      omega
    have hSub : C ∩ K ⊆ (K \ H).filter (Bare G p) := by
      intro x hx
      have hxC := (mem_inter.mp hx).1
      have hxK := (mem_inter.mp hx).2
      have hxLow := (mem_sdiff.mp (mem_filter.mp hxC).1).2
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxK, hxLow⟩, (mem_filter.mp hxC).2⟩
    have h := card_le_card hSub
    change (C ∩ K).card ≤ bareContacts G (K \ H) p at h
    omega
  refine ⟨K, hK, hK10, hRet, ?_, ?_⟩
  · simpa [U] using hSelected
  · intro hLocal
    exact rank_eleven_five_eights_nine_seven_local_successor_width_eq_four
      c hH hAlpha hMany hpH hp9 hp7 hK hK10 hLocal hRet (by simpa [B] using hNew)

#print axioms rank_eleven_five_eights_nine_seven_local_successor_width_eq_four
#print axioms rank_eleven_five_eights_nine_seven_successor_local_profile

end Erdos151.Order67
