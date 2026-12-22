import Order67ThirteenHighNineGradeEightCSixSole
import Order67ThirteenHighNineGradeEightPureAll

/-!
# The `c = 6` sole-holder close at a grade-eight hub

Reference: `Erdos 151 Order 67 Proof.md`, line 3298.

A pure `b = 8` hub `u` with `t ≥ 6` high bare spokes cannot have a high bare
spoke `v` with `c_v = 6`.  The proof uses `C = N_b(v) ∩ L`, `K = L + u`,
`W = H - {u,v}` and `A = C + u`, as in the `b = 9` close.  Every independent
eight-set of `K` containing `u` and retaining five `C` meets all of `W`; at most
one fellow high bare spoke of `u` is a sole holder at `u`; the resulting
incidence count exceeds the local budget.  Hence `A` dominates `K`, and a
nonadjacent private pair swap produces a forbidden eight-set.
-/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- A private-pair row for a seven-set inside a `55`-vertex induced graph with a
weakly covered centre: an independent eight-set retaining the six non-centre
anchors always exists. -/
private theorem retained_neighbor_row_fiftyfive {K A : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hK55 : K.card = 55) (hA : G.IsIndepSet A)
    (hAK : A ⊆ K) (hA7 : A.card = 7) (huA : u ∈ A)
    (hCenter : ordinaryContacts G K u ≤ 2)
    (hOther : ∀ x ∈ A.erase u, ordinaryContacts G K x ≤ 12) :
    ∃ J : Finset (Fin 67), J ⊆ K ∧ G.IsIndepSet J ∧ J.card = 8 ∧
      u ∈ J ∧ (A \ J).card ≤ 1 := by
  by_contra hNo
  have hDom (x : Fin 67) (hx : x ∈ K \ A) : 0 < ordinaryContacts G A x := by
    by_contra! hZero
    have hMiss (y : Fin 67) (hy : y ∈ A) : ¬ G.Adj x y := by
      intro hxy
      have hPos : 0 < ordinaryContacts G A x := card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩⟩
      omega
    have hSub : A \ insert x A = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_insert x A)
    exact hNo ⟨insert x A, insert_subset (mem_sdiff.mp hx).1 hAK,
      indep_insert_of_misses hA hMiss, by rw [card_insert_of_notMem (mem_sdiff.mp hx).2, hA7],
      mem_insert_of_mem huA, by simp [hSub]⟩
  have hFiber (a : Fin 67) (ha : a ∈ A.erase u) :
      G.IsClique (fiber G A (K \ A) a : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hMiss
    have hxKA := mem_sdiff.mp (mem_filter.mp hx).1
    have hyKA := mem_sdiff.mp (mem_filter.mp hy).1
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hSize⟩ := swap_two hA (mem_of_mem_erase ha) (fiber_private hx hxKA.2)
      (fiber_private hy hyKA.2) hxy hMiss
    have hJK : J ⊆ K := insert_subset hxKA.1
      (insert_subset hyKA.1 ((erase_subset _ _).trans hAK))
    have huJ : u ∈ J := mem_insert_of_mem (mem_insert_of_mem
      (mem_erase.mpr ⟨(ne_of_mem_erase ha).symm, huA⟩))
    have hLost : A \ J ⊆ {a} := by
      intro z hz
      obtain ⟨hzA, hzJ⟩ := mem_sdiff.mp hz
      apply mem_singleton.mpr
      by_contra hne
      exact hzJ (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hne, hzA⟩)))
    exact hNo ⟨J, hJK, hJ, hSize.trans (by omega), huJ, by simpa using card_le_card hLost⟩
  have hInc := induced_incidence_bound hA hAK hDom
  have hCenterFiber : (fiber G A (K \ A) u).card ≤ ordinaryContacts G K u := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1, (fiber_contact hx).2.symm⟩
  have hOtherFiber (a : Fin 67) (ha : a ∈ A.erase u) : (fiber G A (K \ A) a).card ≤ 2 :=
    fiber_card_le_two hG (hFiber a ha)
  have hPrivate : (oneContact G A (K \ A)).card ≤ 14 := by
    rw [← sum_fiber_sizes]
    have hErase := sum_le_sum (s := A.erase u) hOtherFiber
    simp only [sum_const, smul_eq_mul] at hErase
    rw [card_erase_of_mem huA, hA7] at hErase
    have hSplit := sum_erase_add A (fun x => (fiber G A (K \ A) x).card) huA
    omega
  have hTotal : (∑ x ∈ A, ordinaryContacts G K x) ≤ 74 := by
    have hErase := sum_le_sum (s := A.erase u) hOther
    simp only [sum_const, smul_eq_mul] at hErase
    rw [card_erase_of_mem huA, hA7] at hErase
    have hSplit := sum_erase_add A (ordinaryContacts G K) huA
    omega
  omega

open Classical in
/-- A pure grade-eight hub with at least six high bare spokes has no high bare
spoke of low-spoke count six. -/
theorem grade_eight_no_six_spoke
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 9)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : bareDegree G u = 8)
    (hv : v ∈ H) (hv6 : spokes G H v = 6) (huv : Bare G u v)
    (ht : 6 ≤ bareContacts G H u) : False := by
  classical
  let L := lows H
  let D := H.erase u
  let K := L ∪ {u}
  let C := L.filter (Bare G v)
  let A := insert u C
  let S := H.filter (Bare G u)
  let O := D.erase v
  let F := S.erase v
  have hvS : v ∈ S := mem_filter.mpr ⟨hv, huv⟩
  have hC6 : C.card = 6 := hv6
  have hCL : C ⊆ L := filter_subset _ _
  have huC : u ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hu
  have hvD : v ∈ D := mem_erase.mpr ⟨huv.1.ne.symm, hv⟩
  have hD12 : D.card = 12 := by simp [D, card_erase_of_mem hu, hH]
  have hO11 : O.card = 11 := by simp [O, card_erase_of_mem hvD, hD12]
  have hKComp : K = univ \ D := by ext w; simp [K, L, D, lows]; tauto
  have hK55 : K.card = 55 := by rw [hKComp]; simp [card_sdiff, hD12]
  have hvK : v ∉ K := fun h => (mem_sdiff.mp (hKComp ▸ h)).2 hvD
  have hC : G.IsIndepSet C := bareNeighbors_independent G L v
  have hA : G.IsIndepSet A := indep_insert_of_misses hC (fun x hx hux =>
    huv.2 ⟨x, hux.symm, (mem_filter.mp hx).2.1.symm⟩)
  have hAK : A ⊆ K := insert_subset (mem_union_right _ (mem_singleton_self _))
    (hCL.trans subset_union_left)
  have hA7 : A.card = 7 := by simp [A, huC, hC6]
  have huA : u ∈ A := mem_insert_self _ _
  have hPure := grade_eight_pure_thirteen hG hNo14 hH hAlpha hHigh hLow hSpokes hGrade hu hu8
  have huDeg : G.degree u = 8 := (pure_vertex_degree_eq_bare_degree hPure).trans hu8
  have hSSubD : S ⊆ D.filter (G.Adj u) := by
    intro x hx
    obtain ⟨hxH, hxbare⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hxbare.1.ne.symm, hxH⟩, hxbare.1⟩
  have hDge : S.card ≤ ordinaryContacts G D u := card_le_card hSSubD
  have hS6 : 6 ≤ S.card := by simpa [S, bareContacts] using ht
  have hPartU : ordinaryContacts G K u + ordinaryContacts G D u = G.degree u := by
    rw [hKComp]
    exact ordinary_degree_high_low_partition G D u
  have hCenter : ordinaryContacts G K u ≤ 2 := by omega
  have hDeg (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hOther (x : Fin 67) (hx : x ∈ A.erase u) : ordinaryContacts G K x ≤ 12 := by
    have hxC : x ∈ C := (mem_insert.mp (mem_of_mem_erase hx)).resolve_left (ne_of_mem_erase hx)
    have hLoss : 1 ≤ ordinaryContacts G D x :=
      card_pos.mpr ⟨v, mem_filter.mpr ⟨hvD, (mem_filter.mp hxC).2.1.symm⟩⟩
    have hPart : ordinaryContacts G K x + ordinaryContacts G D x = G.degree x := by
      rw [hKComp]
      exact ordinary_degree_high_low_partition G D x
    have := hDeg x
    omega
  obtain ⟨J, hJK, hJ, hJ8, huJ, hLost⟩ :=
    retained_neighbor_row_fiftyfive hG hK55 hA hAK hA7 huA hCenter hOther
  have hCLost : (C \ J).card ≤ 1 := by
    have hSub : C \ J ⊆ A \ J := fun x hx =>
      mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    exact (card_le_card hSub).trans hLost
  have hRetain : 5 ≤ (C ∩ J).card := by have := card_sdiff_add_card_inter C J; omega
  have hvJ : v ∉ J := fun h => hvK (hJK h)
  have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hzv, hzu⟩ => huv.2 ⟨z, hzu, hzv⟩⟩
  have hP : 6 ≤ bareContacts G J v := by
    have hSub : insert u (C ∩ J) ⊆ J.filter (Bare G v) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨huJ, hvu⟩
      · exact mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2⟩
    have h := card_le_card hSub
    rw [card_insert_of_notMem (fun hx => huC (mem_inter.mp hx).1)] at h
    change _ ≤ bareContacts G J v at h
    omega
  have hMeet (w : Fin 67) (hw : w ∈ D) : 0 < ordinaryContacts G J w := by
    have hwu := (mem_erase.mp hw).1
    have hwH := (mem_erase.mp hw).2
    by_contra! hZero
    have hMiss : ∀ x ∈ J, ¬ G.Adj w x := by
      intro x hx hwx
      have hPos : 0 < ordinaryContacts G J w := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hwx⟩⟩
      omega
    exact grade_eight_c_six_meets_omitted hG hNo14 hAlpha hLow hGrade hu8 hJ hJ8 huJ
      (by simpa [K] using hJK) hwH hwu hMiss
  let Q := F.filter fun x => ordinaryContacts G J x = 1
  have hQ : Q.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra hxy
    have hxF := (mem_filter.mp hx).1
    have hyF := (mem_filter.mp hy).1
    have hxS := mem_of_mem_erase hxF
    have hyS := mem_of_mem_erase hyF
    have hxU : x ∈ H ∧ Bare G u x := mem_filter.mp hxS
    have hyU : y ∈ H ∧ Bare G u y := mem_filter.mp hyS
    have hxne : x ≠ u := hxU.2.1.ne.symm
    have hyne : y ≠ u := hyU.2.1.ne.symm
    have hxone : ordinaryContacts G J x = 1 := (mem_filter.mp hx).2
    have hyone : ordinaryContacts G J y = 1 := (mem_filter.mp hy).2
    have hsole1 : ∀ z ∈ J, z ≠ u → ¬ G.Adj x z := by
      intro z hz hzu hxz
      have : 2 ≤ ordinaryContacts G J x := by
        have hSub : ({z, u} : Finset (Fin 67)) ⊆ J.filter (G.Adj x) := by
          intro w hw
          rcases mem_insert.mp hw with rfl | hw
          · exact mem_filter.mpr ⟨hz, hxz⟩
          · rw [mem_singleton.mp hw]
            exact mem_filter.mpr ⟨huJ, hxU.2.1.symm⟩
        have hCard := (card_pair hzu).symm.le.trans (card_le_card hSub)
        change 2 ≤ ordinaryContacts G J x at hCard
        exact hCard
      omega
    have hsole2 : ∀ z ∈ J, z ≠ u → ¬ G.Adj y z := by
      intro z hz hzu hyz
      have : 2 ≤ ordinaryContacts G J y := by
        have hSub : ({z, u} : Finset (Fin 67)) ⊆ J.filter (G.Adj y) := by
          intro w hw
          rcases mem_insert.mp hw with rfl | hw
          · exact mem_filter.mpr ⟨hz, hyz⟩
          · rw [mem_singleton.mp hw]
            exact mem_filter.mpr ⟨huJ, hyU.2.1.symm⟩
        have hCard := (card_pair hzu).symm.le.trans (card_le_card hSub)
        change 2 ≤ ordinaryContacts G J y at hCard
        exact hCard
      omega
    exact grade_eight_c_six_sole_holder_unique hG hNo14 hAlpha hLow hGrade hu8 hJ hJ8 huJ
      (by simpa [K] using hJK) hxU.1 hxne hyU.1 hyne hxy hxU.2 hyU.2 hsole1 hsole2
  let M := F \ Q
  have hM : 4 ≤ M.card := by
    have hFcard : F.card = S.card - 1 := card_erase_of_mem hvS
    have hMcard : M.card = F.card - Q.card :=
      card_sdiff_of_subset (filter_subset (fun x => ordinaryContacts G J x = 1) F)
    omega
  have hOEach (w : Fin 67) (hw : w ∈ O) :
      1 + (if w ∈ M then 1 else 0) ≤ ordinaryContacts G J w := by
    have hPos := hMeet w (mem_of_mem_erase hw)
    split
    · rename_i hwM
      have hwQ := (mem_sdiff.mp hwM).2
      have hne : ordinaryContacts G J w ≠ 1 := fun h =>
        hwQ (mem_filter.mpr ⟨(mem_sdiff.mp hwM).1, h⟩)
      omega
    · omega
  have hOSum := sum_le_sum (s := O) hOEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hOSum
  have hMO : O.filter (fun x => x ∈ M) = M := by
    ext w
    simp only [mem_filter]
    refine ⟨And.right, fun hwM => ⟨?_, hwM⟩⟩
    have hwF : w ∈ F := (mem_sdiff.mp hwM).1
    have hwS : w ∈ S := mem_of_mem_erase hwF
    have hwH : w ∈ H := (mem_filter.mp hwS).1
    have hww : w ≠ u := ((mem_filter.mp hwS).2).1.ne.symm
    have hwv : w ≠ v := ne_of_mem_erase hwF
    exact mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hww, hwH⟩⟩
  rw [hMO, sum_const, smul_eq_mul, hO11] at hOSum
  have hvBareOrd : bareContacts G J v ≤ ordinaryContacts G J v :=
    card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
  have hOutside := sum_erase_add D (ordinaryContacts G J) hvD
  change (∑ w ∈ O, ordinaryContacts G J w) + ordinaryContacts G J v = _ at hOutside
  have hDegSum : (∑ x ∈ J, G.degree x) ≤ 99 := by
    have h := sum_le_sum (s := J.erase u) (fun x _ => hDeg x)
    simp only [sum_const, smul_eq_mul] at h
    rw [card_erase_of_mem huJ, hJ8] at h
    have hAdd := sum_erase_add J (fun x => G.degree x) huJ
    rw [huDeg] at hAdd
    omega
  have hPart : (∑ x ∈ J, ordinaryContacts G K x) +
      (∑ w ∈ D, ordinaryContacts G J w) = ∑ x ∈ J, G.degree x := by
    rw [← sum_ordinary_contacts_comm J D, ← sum_add_distrib, hKComp]
    exact sum_congr rfl (fun x _ => ordinary_degree_high_low_partition G D x)
  have hFloor (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hI9 : I.card = 9) :
      52 ≤ effective G I :=
    effective_floor_at_local_nine hG hNo14 hI
      (ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)) hI9
  have hNo : ¬ enlargesIn G J K := by
    rintro ⟨T, hTK, hT, hTSize, _⟩
    have hMax := low_plus_one_high_independence_le_eight hAlpha hLow hFloor hT
      (by simpa [K, L, lows] using hTK)
    omega
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hJ hJK hNo
  have huFiber : (fiber G J (K \ J) u).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra hxy
    have hxU := hPure x (fiber_contact hx).2.symm
    have hyU := (fiber_contact hy).2
    exact hxU.2 ⟨y, hyU, (hFib u huJ hx hy hxy).symm⟩
  have hPriv : (oneContact G J (K \ J)).card ≤ 15 := by
    rw [← sum_fiber_sizes]
    have hOthers := sum_le_sum (s := J.erase u) fun w hw =>
      fiber_card_le_two hG (hFib w (mem_of_mem_erase hw))
    simp only [sum_const, smul_eq_mul] at hOthers
    rw [card_erase_of_mem huJ, hJ8] at hOthers
    have hAdd := sum_erase_add J (fun x => (fiber G J (K \ J) x).card) huJ
    omega
  have hInc := induced_incidence_bound hJ hJK hDom
  omega

#print axioms grade_eight_no_six_spoke

end Erdos151.Order67.ElevenHighThirteen
