import Order67TenHighNineLedger
import Order67TenHighThirteenSupport
import Order67SevenLowSpokes

/-! Highs of grade eight or nine cannot be bare to a six-spoke high. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.nine_floor (c : Context G H) (hAlpha : G.indepNum = 9)
    (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hI9 : I.card = 9) : 52 ≤ effective G I :=
  effective_floor_at_local_nine c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)) hI9

open Classical in
theorem Context.nine_spokes_le_six (c : Context G H) (hAlpha : G.indepNum = 9) :
    ∀ v ∈ H, spokes G H v ≤ 6 :=
  six_low_spokes_at_independence_nine_of_at_most_ten_highs c.fourFree c.no14 c.ten.le hAlpha c.lowGrade

open Classical in
theorem nine_grade_nine_pure (hAlpha : G.indepNum = 9) {u : Fin 67} (hU9 : bareDegree G u = 9) :
    ∀ v, G.Adj u v → Bare G u v := by
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB9 : B.card = 9 := hU9
  have hLocal := ordinary_local_of_maximum_independent hB (hB9.trans hAlpha.symm)
  intro v huv
  by_contra hNot
  have hvB : v ∉ B := fun h => hNot (mem_filter.mp h).2
  obtain ⟨w, hw, hvw⟩ := hLocal.1 v hvB
  exact (mem_filter.mp hw).2.2 ⟨v, huv.symm, hvw⟩

open Classical in
theorem Context.nine_large_grade_ordinary_degree_le_ten (c : Context G H)
    (hAlpha : G.indepNum = 9) {u : Fin 67} (hLarge : 8 ≤ bareDegree G u) : G.degree u ≤ 10 := by
  have hCap := (bare_degree_le_independence_number G u).trans_eq hAlpha
  have hCases : bareDegree G u = 8 ∨ bareDegree G u = 9 := by omega
  rcases hCases with h8 | h9
  · exact independence_nine_grade_eight_degree_le_ten c.fourFree hAlpha h8
  · rw [pure_vertex_degree_eq_bare_degree (nine_grade_nine_pure hAlpha h9), h9]
    decide

open Classical in
private theorem Context.nine_induced_row_contacts_upper (c : Context G H)
    {J : Finset (Fin 67)} {u p : Fin 67} (hu : u ∈ H) (hp : p ∈ H) (hup : G.Adj u p)
    (hJ8 : J.card = 8) (huJ : u ∈ J) (hP : 5 ≤ ordinaryContacts G (J.erase u) p)
    (hMeet : ∀ v ∈ H.erase u, 0 < ordinaryContacts G J v) :
    (∑ x ∈ J, ordinaryContacts G ((univ \ H) ∪ {u}) x) ≤ 77 + G.degree u := by
  let D := H.erase u
  let K := (univ \ H) ∪ {u}
  let W := J.erase u
  let E := D.filter fun v => ¬ G.Adj u v
  have hD9 : D.card = 9 := by simp [D, card_erase_of_mem hu, c.ten]
  have hW7 : W.card = 7 := by simp [W, card_erase_of_mem huJ, hJ8]
  have hpD : p ∈ D := mem_erase.mpr ⟨hup.ne.symm, hp⟩
  have hpE : p ∉ E := by simp [E, hup]
  have hKD : K = univ \ D := by ext v; simp [K, D] <;> tauto
  have hCenterSplit : ordinaryContacts G K u + ordinaryContacts G D u = G.degree u := by
    rw [hKD]
    exact ordinary_degree_high_low_partition G D u
  have hEach (v : Fin 67) (hv : v ∈ E) : 1 ≤ ordinaryContacts G W v := by
    obtain ⟨x, hx⟩ := card_pos.mp (hMeet v (mem_filter.mp hv).1)
    obtain ⟨hxJ, hvx⟩ := mem_filter.mp hx
    have hxu : x ≠ u := fun h => (mem_filter.mp hv).2 (h ▸ hvx.symm)
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_erase.mpr ⟨hxu, hxJ⟩, hvx⟩⟩
  have hSupply : 5 + E.card ≤ ∑ v ∈ D, ordinaryContacts G W v := by
    have hOne : E.card ≤ ∑ v ∈ E, ordinaryContacts G W v := by simpa using sum_le_sum hEach
    have hESub : E ⊆ D := filter_subset _ _
    have hMonotone := sum_le_sum_of_subset_of_nonneg (insert_subset hpD hESub)
      (f := ordinaryContacts G W) (fun _ _ _ => Nat.zero_le _)
    change (∑ v ∈ insert p E, ordinaryContacts G W v) ≤ _ at hMonotone
    rw [sum_insert hpE] at hMonotone
    change 5 ≤ ordinaryContacts G W p at hP
    omega
  have hLowTotal : (∑ x ∈ W, G.degree x) ≤ 91 := by
    have h := sum_le_sum (s := W) (fun x _ => c.degree x)
    simpa [hW7] using h
  have hLowCut : (∑ x ∈ W, ordinaryContacts G K x) +
      (∑ v ∈ D, ordinaryContacts G W v) = ∑ x ∈ W, G.degree x := by
    rw [← sum_ordinary_contacts_comm W D, hKD, ← sum_add_distrib]
    exact sum_congr rfl (fun x _ => ordinary_degree_high_low_partition G D x)
  have hEPart := card_filter_add_card_filter_not (s := D) (G.Adj u)
  change ordinaryContacts G D u + E.card = D.card at hEPart
  have hSum := sum_erase_add J (ordinaryContacts G K) huJ
  change (∑ x ∈ W, ordinaryContacts G K x) + ordinaryContacts G K u =
    ∑ x ∈ J, ordinaryContacts G K x at hSum
  change (∑ x ∈ J, ordinaryContacts G K x) ≤ 77 + G.degree u
  omega

open Classical in
/-- For ten highs at independence nine, a grade-eight or grade-nine high
is not bare to a six-spoke high. -/
theorem Context.nine_grade_at_least_eight_no_six_spoke_neighbor (c : Context G H)
    (hAlpha : G.indepNum = 9) {u p : Fin 67} (hu : u ∈ H) (hp : p ∈ H)
    (hLarge : 8 ≤ bareDegree G u) (hSix : spokes G H p = 6) : ¬ Bare G u p := by
  intro hup
  have huDegree := c.nine_large_grade_ordinary_degree_le_ten hAlpha hLarge
  have hpu : Bare G p u := ⟨hup.1.symm, fun ⟨z, hzp, hzu⟩ => hup.2 ⟨z, hzu, hzp⟩⟩
  let L := (univ : Finset (Fin 67)) \ H
  let D := H.erase u
  let K := L ∪ {u}
  let C := L.filter (Bare G p)
  let A := insert u C
  have hC6 : C.card = 6 := hSix
  have hCL : C ⊆ L := filter_subset _ _
  have huC : u ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hu
  have hpD : p ∈ D := mem_erase.mpr ⟨hup.1.ne.symm, hp⟩
  have hD9 : D.card = 9 := by simp [D, card_erase_of_mem hu, c.ten]
  have hKComp : K = univ \ D := by ext v; simp [K, L, D]; tauto
  have hK58 : K.card = 58 := by rw [hKComp]; simp [card_sdiff, hD9]
  have hDis : Disjoint D K := disjoint_left.mpr (by
    intro v hvD hvK
    rw [hKComp] at hvK
    exact (mem_sdiff.mp hvK).2 hvD)
  have hpK : p ∉ K := (disjoint_left.mp hDis) hpD
  have hC : G.IsIndepSet C := bareNeighbors_independent G L p
  have hMiss (x : Fin 67) (hx : x ∈ C) : ¬ G.Adj u x := fun hux =>
    hup.2 ⟨x, hux.symm, (mem_filter.mp hx).2.1.symm⟩
  have hA : G.IsIndepSet A := indep_insert_of_misses hC hMiss
  have hAK : A ⊆ K := insert_subset (mem_union_right _ (mem_singleton_self _)) (hCL.trans subset_union_left)
  have hA7 : A.card = 7 := by simp [A, huC, hC6]
  have huA : u ∈ A := mem_insert_self _ _
  have hCenter : ordinaryContacts G K u ≤ 8 := by
    have hSpokeU := c.nine_spokes_le_six hAlpha u hu
    have hBareSplit := eight_high_total_bare_degree_eq_low_add_high (G := G) H u
    have hBareSub : H.filter (Bare G u) ⊆ D.filter (G.Adj u) := by
      intro x hx
      obtain ⟨hxH, hux⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hux.1.ne.symm, hxH⟩, hux.1⟩
    have h := card_le_card hBareSub
    change bareContacts G H u ≤ ordinaryContacts G D u at h
    have hSplit : ordinaryContacts G K u + ordinaryContacts G D u = G.degree u := by
      rw [hKComp]
      exact ordinary_degree_high_low_partition G D u
    change bareContacts G L u ≤ 6 at hSpokeU
    change bareDegree G u = bareContacts G L u + bareContacts G H u at hBareSplit
    omega
  have hOther (x : Fin 67) (hx : x ∈ A.erase u) : ordinaryContacts G K x ≤ 12 := by
    have hxC : x ∈ C := (mem_insert.mp (mem_of_mem_erase hx)).resolve_left (ne_of_mem_erase hx)
    have hxp := (mem_filter.mp hxC).2.1.symm
    have hSub : insert p (K.filter (G.Adj x)) ⊆ G.neighborFinset x := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact (G.mem_neighborFinset x _).mpr hxp
      · exact (G.mem_neighborFinset x _).mpr (mem_filter.mp hy).2
    have hpOut : p ∉ K.filter (G.Adj x) := fun h => hpK (mem_filter.mp h).1
    have h := card_le_card hSub
    rw [card_insert_of_notMem hpOut, G.card_neighborFinset_eq_degree] at h
    change ordinaryContacts G K x + 1 ≤ G.degree x at h
    have := c.degree x
    omega
  obtain ⟨J, hJK, hJ, hJ8, huJ, hLost⟩ :=
    retained_anchor_induced_enlargement_58 c.fourFree hK58 hA hAK hA7 huA hCenter hOther
  have hCLost : (C \ J).card ≤ 1 := by
    have hSub : C \ J ⊆ A \ J := fun x hx =>
      mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    exact (card_le_card hSub).trans hLost
  have hRetain : 5 ≤ (C ∩ J).card := by have := card_sdiff_add_card_inter C J; omega
  have hMax (T : Finset (Fin 67)) (hTK : T ⊆ K) (hT : G.IsIndepSet T) : T.card ≤ 8 :=
    low_plus_one_high_independence_le_eight hAlpha c.lowGrade (c.nine_floor hAlpha) hT hTK
  have hBareRetain (T : Finset (Fin 67)) (huT : u ∈ T) :
      (C ∩ T).card + 1 ≤ bareContacts G T p := by
    have hSub : insert u (C ∩ T) ⊆ T.filter (Bare G p) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨huT, hpu⟩
      · exact mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2⟩
    have h := card_le_card hSub
    rw [card_insert_of_notMem (fun hx => huC (mem_inter.mp hx).1)] at h
    exact h
  have hNearMeets (T : Finset (Fin 67)) (hTK : T ⊆ K) (hT : G.IsIndepSet T) (hT8 : T.card = 8)
      (hNear : 4 ≤ (C ∩ T).card) (v : Fin 67) (hvD : v ∈ D) : 0 < ordinaryContacts G T v := by
    by_cases huT : u ∈ T
    · have := hBareRetain T huT
      exact induced_eight_meets_omitted_highs_of_five_contacts hAlpha c.lowGrade (c.nine_floor hAlpha)
        hu huT hT hT8 hTK (fun h => hpK (hTK h)) (by omega) v
        (mem_sdiff.mpr ⟨mem_of_mem_erase hvD, fun h => (disjoint_left.mp hDis) hvD (hTK h)⟩)
    · have hTL : T ⊆ L := fun x hx => (mem_union.mp (hTK hx)).resolve_right
        (fun h => huT ((mem_singleton.mp h) ▸ hx))
      exact independence_nine_low_eight_meets_highs hAlpha c.lowGrade (c.nine_floor hAlpha)
        hT hTL hT8 v (mem_of_mem_erase hvD)
  have hMeet (v : Fin 67) (hv : v ∈ D) : 0 < ordinaryContacts G J v :=
    hNearMeets J hJK hJ hJ8 (by omega) v hv
  have hP : 5 ≤ ordinaryContacts G (J.erase u) p := by
    refine hRetain.trans (card_le_card ?_)
    intro x hx
    obtain ⟨hxC, hxJ⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => huC (h ▸ hxC), hxJ⟩, (mem_filter.mp hxC).2.1⟩
  have hInternal := c.nine_induced_row_contacts_upper hu hp hup.1 hJ8 huJ hP hMeet
  change (∑ x ∈ J, ordinaryContacts G K x) ≤ 77 + G.degree u at hInternal
  have hInternal87 : (∑ x ∈ J, ordinaryContacts G K x) ≤ 87 := by omega
  have hDegreeSum : (∑ x ∈ J, G.degree x) ≤ 101 := by
    have hErase := sum_le_sum (s := J.erase u) (fun x _ => c.degree x)
    simp only [sum_const, smul_eq_mul] at hErase
    rw [card_erase_of_mem huJ, hJ8] at hErase
    have hSplit := sum_erase_add J (fun x => G.degree x) huJ
    omega
  have hpSix : 6 ≤ ordinaryContacts G J p := by
    have h := hBareRetain J huJ
    have hLe : bareContacts G J p ≤ ordinaryContacts G J p := by
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
    omega
  refine induced_eight_58_private_singleton_impossible c.fourFree hAlpha hJ hJK hJ8 hK58 hKComp
    hD9 hMax hInternal87 hDegreeSum hMeet hpD hpSix ?_
  intro a ha v hv x hx
  have hvD := (mem_filter.mp hv).1
  have hvOut : v ∉ J := fun h => (disjoint_left.mp hDis) hvD (hJK h)
  have hxK := (mem_sdiff.mp (mem_filter.mp hx).1).1
  have hxOut := (mem_sdiff.mp (mem_filter.mp hx).1).2
  let T := insert x (J.erase a)
  obtain ⟨hT, hSize⟩ := swap_one hJ ha (fiber_private hx hxOut)
  have hTK : T ⊆ K := insert_subset hxK ((erase_subset _ _).trans hJK)
  have hNear : 4 ≤ (C ∩ T).card := by
    have hSub : (C ∩ J).erase a ⊆ C ∩ T := by
      intro y hy
      obtain ⟨hyC, hyJ⟩ := mem_inter.mp (mem_of_mem_erase hy)
      exact mem_inter.mpr ⟨hyC, mem_insert_of_mem (mem_erase.mpr ⟨ne_of_mem_erase hy, hyJ⟩)⟩
    have h := card_le_card hSub
    by_cases hMem : a ∈ C ∩ J
    · rw [card_erase_of_mem hMem] at h
      omega
    · rw [erase_eq_of_notMem hMem] at h
      omega
  obtain ⟨y, hy⟩ := card_pos.mp (hNearMeets T hTK hT (hSize.trans hJ8) hNear v hvD)
  obtain ⟨hyT, hvy⟩ := mem_filter.mp hy
  rcases mem_insert.mp hyT with rfl | hyJ
  · exact hvy
  · exact ((fiber_private hv hvOut).2.2 y (mem_of_mem_erase hyJ) (ne_of_mem_erase hyJ) hvy).elim

#print axioms Context.nine_grade_at_least_eight_no_six_spoke_neighbor

end
end Erdos151.Order67.TenHighThirteen
