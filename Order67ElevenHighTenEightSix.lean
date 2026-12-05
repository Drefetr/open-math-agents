import Order67ElevenHighTenSevenNeighbor
import Order67OrdinaryTerminalBudget

/-! Excluding a six-spoke high of bare grade eight once all grades are at most eight. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_card_le_two fiber_private oneContact sum_fiber_sizes swap_two)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem ten_eight_six_retained_nine_local
    (hNoFive : ∀ {I : Finset (Fin 67)} {s : Fin 67}, G.IsIndepSet I →
      I.card = 10 → s ∈ H \ I → 5 ≤ bareContacts G (I \ H) s → False)
    (hFour : ∀ {I : Finset (Fin 67)} {s : Fin 67}, G.IsIndepSet I →
      I.card = 10 → s ∈ H \ I → bareContacts G (I \ H) s = 4 →
        bareContacts G (I ∩ H) s = 0)
    {s : Fin 67} (hs : s ∈ H) (hs8 : bareDegree G s = 8) (hs6 : spokes G H s = 6)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ9 : J.card = 9)
    (hLost : ((univ.filter (Bare G s)) \ J).card ≤ 1) : OrdinaryLocal G J := by
  by_contra hNotLocal
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ hNotLocal
  have hI10 : I.card = 10 := by rw [hStep.size, hJ9]
  let A := univ.filter (Bare G s)
  let C := (lows H).filter (Bare G s)
  have hA8 : A.card = 8 := hs8
  have hC6 : C.card = 6 := hs6
  have hChain : EnlargementChain A I 2 :=
    .step (by omega) hLost (.step hStep.size hStep.lost (.refl I))
  have hOld (x : Fin 67) (hx : x ∈ A) : Bare G s x := (mem_filter.mp hx).2
  obtain ⟨hsI, hP⟩ := retained_center_contact hOld hI hChain (by omega)
  have hCA : C ⊆ A := filter_subset_filter _ (subset_univ _)
  have hRetain := enlargement_chain_retains_lows hChain (empty_subset A) hCA (by simp)
  have hL4 : 4 ≤ (C ∩ I).card := by simpa [hC6] using hRetain
  have hSub : C ∩ I ⊆ (I \ H).filter (Bare G s) := by
    intro x hx
    obtain ⟨hxC, hxI⟩ := mem_inter.mp hx
    obtain ⟨hxL, hxBare⟩ := mem_filter.mp hxC
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxI, (mem_sdiff.mp hxL).2⟩, hxBare⟩
  have hQ : 4 ≤ bareContacts G (I \ H) s := hL4.trans (card_le_card hSub)
  have hsOut : s ∈ H \ I := mem_sdiff.mpr ⟨hs, hsI⟩
  by_cases hQ5 : 5 ≤ bareContacts G (I \ H) s
  · exact hNoFive hI hI10 hsOut hQ5
  · have hZ := hFour hI hI10 hsOut (by omega)
    have hPart := bareContacts_partition (I := I) (H := H) (G := G) s
    omega

open Classical in
private theorem Context.ten_eight_six_no_retained_nine_with_raw_cap (c : Context G H)
    (hNoFive : ∀ {I : Finset (Fin 67)} {s : Fin 67}, G.IsIndepSet I →
      I.card = 10 → s ∈ H \ I → 5 ≤ bareContacts G (I \ H) s → False)
    (hFour : ∀ {I : Finset (Fin 67)} {s : Fin 67}, G.IsIndepSet I →
      I.card = 10 → s ∈ H \ I → bareContacts G (I \ H) s = 4 →
        bareContacts G (I ∩ H) s = 0)
    {s : Fin 67} (hs : s ∈ H) (hs8 : bareDegree G s = 8) (hs6 : spokes G H s = 6)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ9 : J.card = 9)
    (hLost : ((univ.filter (Bare G s)) \ J).card ≤ 1)
    (hCap : (∑ x ∈ J, bareDegree G x) ≤ 55) : False := by
  have hLocal := ten_eight_six_retained_nine_local hNoFive hFour hs hs8 hs6 hJ hJ9 hLost
  have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hJ hLocal hJ9
  let A := univ.filter (Bare G s)
  have hA8 : A.card = 8 := hs8
  have hChain : EnlargementChain A J 1 := .step (by omega) hLost (.refl J)
  have hOld (x : Fin 67) (hx : x ∈ A) : Bare G s x := (mem_filter.mp hx).2
  obtain ⟨hsJ, hP⟩ := retained_center_contact hOld hJ hChain (by omega)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  have hExtra := single_le_sum (s := univ \ J)
    (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨mem_univ s, hsJ⟩)
  omega

open Classical in
private theorem Context.ten_eight_six_no_retained_nine_width_three (c : Context G H)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 8)
    (hNoFive : ∀ {I : Finset (Fin 67)} {s : Fin 67}, G.IsIndepSet I →
      I.card = 10 → s ∈ H \ I → 5 ≤ bareContacts G (I \ H) s → False)
    (hFour : ∀ {I : Finset (Fin 67)} {s : Fin 67}, G.IsIndepSet I →
      I.card = 10 → s ∈ H \ I → bareContacts G (I \ H) s = 4 →
        bareContacts G (I ∩ H) s = 0)
    {s : Fin 67} (hs : s ∈ H) (hs8 : bareDegree G s = 8) (hs6 : spokes G H s = 6)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ9 : J.card = 9)
    (hLost : ((univ.filter (Bare G s)) \ J).card ≤ 1)
    (hWidth : (J ∩ H).card ≤ 3) : False := by
  have hRaw := independent_bare_sum_high_low_cap c.lowGrade (I := J) (r := 8)
    (fun x hx => hGrade x (mem_inter.mp hx).2)
  have hPart := card_sdiff_add_card_inter J H
  exact c.ten_eight_six_no_retained_nine_with_raw_cap hNoFive hFour hs hs8 hs6
    hJ hJ9 hLost (by omega)

open Classical in
theorem Context.ten_eight_spoke_six_neighbors_bare (c : Context G H)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 8)
    (hNoFive : ∀ {I : Finset (Fin 67)} {s : Fin 67}, G.IsIndepSet I →
      I.card = 10 → s ∈ H \ I → 5 ≤ bareContacts G (I \ H) s → False)
    (hFour : ∀ {I : Finset (Fin 67)} {s : Fin 67}, G.IsIndepSet I →
      I.card = 10 → s ∈ H \ I → bareContacts G (I \ H) s = 4 →
        bareContacts G (I ∩ H) s = 0)
    {s x : Fin 67} (hs : s ∈ H) (hs8 : bareDegree G s = 8) (hs6 : spokes G H s = 6)
    (hx : G.Adj s x) : Bare G s x := by
  by_contra hxBare
  let A := univ.filter (Bare G s)
  let J := insert x A
  have hA8 : A.card = 8 := hs8
  have hxA : x ∉ A := fun h => hxBare (mem_filter.mp h).2
  have hA := bareNeighbors_independent G univ s
  have hJ : G.IsIndepSet J := indep_insert_of_misses hA (fun a ha hEdge =>
    (mem_filter.mp ha).2.2 ⟨x, hx.symm, hEdge⟩)
  have hJ9 : J.card = 9 := by
    change (insert x A).card = 9
    rw [card_insert_of_notMem hxA, hA8]
  have hCL : (A \ H).card = 6 := by
    have hEq : A \ H = (lows H).filter (Bare G s) := by
      ext w
      simp [A, lows, and_comm]
    rw [hEq]
    exact hs6
  have hAHigh := card_sdiff_add_card_inter A H
  have hWidth : (J ∩ H).card ≤ 3 := by
    have hSub : J ∩ H ⊆ insert x (A ∩ H) := by
      intro y hy
      obtain ⟨hyJ, hyH⟩ := mem_inter.mp hy
      rcases mem_insert.mp hyJ with rfl | hyA
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hyA, hyH⟩)
    have h := card_le_card hSub
    have hInsert := card_insert_le x (A ∩ H)
    omega
  have hLost : A \ J = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_insert x A)
  exact c.ten_eight_six_no_retained_nine_width_three hGrade hNoFive hFour hs hs8 hs6
    hJ hJ9 (by change (A \ J).card ≤ 1; simp [hLost]) hWidth

open Classical in
private theorem private_pair_row {A : Finset (Fin 67)} {a x y : Fin 67}
    (hA : G.IsIndepSet A) (ha : a ∈ A) (hx : OrdinaryPrivateAt G A a x)
    (hy : OrdinaryPrivateAt G A a y) (hne : x ≠ y) (hNotAdj : ¬ G.Adj x y) :
    let J := insert x (insert y (A.erase a))
    G.IsIndepSet J ∧ J.card = A.card + 1 ∧ (A \ J).card ≤ 1 := by
  dsimp only
  obtain ⟨hJ, hSize⟩ := swap_two hA ha hx hy hne hNotAdj
  refine ⟨hJ, hSize, ?_⟩
  have hSub : A \ (insert x (insert y (A.erase a))) ⊆ {a} := by
    intro z hz
    obtain ⟨hzA, hzJ⟩ := mem_sdiff.mp hz
    apply mem_singleton.mpr
    by_contra hza
    exact hzJ (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hza, hzA⟩)))
  simpa using card_le_card hSub

open Classical in
theorem Context.ten_no_grade_eight_six_spokes_of_grade_le_eight (c : Context G H)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 8) (hSpokes : ∀ x ∈ H, spokes G H x ≤ 6)
    (hNoFive : ∀ {I : Finset (Fin 67)} {s : Fin 67}, G.IsIndepSet I →
      I.card = 10 → s ∈ H \ I → 5 ≤ bareContacts G (I \ H) s → False)
    (hFour : ∀ {I : Finset (Fin 67)} {s : Fin 67}, G.IsIndepSet I →
      I.card = 10 → s ∈ H \ I → bareContacts G (I \ H) s = 4 →
        bareContacts G (I ∩ H) s = 0)
    {s : Fin 67} (hs : s ∈ H) (hs8 : bareDegree G s = 8) (hs6 : spokes G H s = 6) : False := by
  let A := univ.filter (Bare G s)
  let C := (lows H).filter (Bare G s)
  let B := A ∩ H
  have hA8 : A.card = 8 := hs8
  have hC6 : C.card = 6 := hs6
  have hEqC : A \ H = C := by
    ext x
    simp [A, C, lows, and_comm]
  have hB2 : B.card = 2 := by
    have hPart := card_sdiff_add_card_inter A H
    change (A \ H).card + B.card = A.card at hPart
    rw [hEqC] at hPart
    omega
  have hCL : C ⊆ lows H := filter_subset _ _
  have hCA : C ⊆ A := filter_subset_filter _ (subset_univ _)
  have hBA : B ⊆ A := inter_subset_left
  have hBH : B ⊆ H := inter_subset_right
  have hCB : Disjoint C B :=
    disjoint_left.mpr fun x hx hxb => (mem_sdiff.mp (hCL hx)).2 (hBH hxb)
  have hUnion : C ∪ B = A := by
    rw [← hEqC]
    ext x
    simp only [B, mem_union, mem_sdiff, mem_inter]
    tauto
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ s
  have hsA : s ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hDom : ∀ x ∉ A, ∃ a ∈ A, G.Adj x a := by
    by_contra! hMiss
    obtain ⟨x, hx, hNo⟩ := hMiss
    let J := insert x A
    have hJ : G.IsIndepSet J := indep_insert_of_misses hA hNo
    have hJ9 : J.card = 9 := by
      change (insert x A).card = 9
      rw [card_insert_of_notMem hx, hA8]
    have hWidth : (J ∩ H).card ≤ 3 := by
      have hSub : J ∩ H ⊆ insert x B := by
        intro y hy
        obtain ⟨hyJ, hyH⟩ := mem_inter.mp hy
        rcases mem_insert.mp hyJ with rfl | hyA
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hyA, hyH⟩)
      have h := card_le_card hSub
      have hInsert := card_insert_le x B
      omega
    have hLost : A \ J = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_insert x A)
    exact c.ten_eight_six_no_retained_nine_width_three hGrade hNoFive hFour hs hs8 hs6
      hJ hJ9 (by change (A \ J).card ≤ 1; simp [hLost]) hWidth
  have hPair (a : Fin 67) (ha : a ∈ A) (x y : Fin 67)
      (hx : OrdinaryPrivateAt G A a x) (hy : OrdinaryPrivateAt G A a y) (hxy : x ≠ y)
      (hWidthOr : a ∈ H ∨ x ∉ H) : G.Adj x y := by
    by_contra hMiss
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hSize, hLost⟩ := private_pair_row hA ha hx hy hxy hMiss
    change J.card = A.card + 1 at hSize
    have hWidth : (J ∩ H).card ≤ 3 := by
      rcases hWidthOr with haH | hxL
      · have hSub : J ∩ H ⊆ insert x (insert y (B.erase a)) := by
          intro z hz
          obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
          rcases mem_insert.mp hzJ with rfl | hzJ
          · exact mem_insert_self _ _
          rcases mem_insert.mp hzJ with rfl | hzJ
          · exact mem_insert_of_mem (mem_insert_self _ _)
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr
              ⟨ne_of_mem_erase hzJ, mem_inter.mpr ⟨mem_of_mem_erase hzJ, hzH⟩⟩))
        have h := card_le_card hSub
        have hxInsert := card_insert_le x (insert y (B.erase a))
        have hyInsert := card_insert_le y (B.erase a)
        have haB : a ∈ B := mem_inter.mpr ⟨ha, haH⟩
        rw [card_erase_of_mem haB, hB2] at hyInsert
        omega
      · have hSub : J ∩ H ⊆ insert y B := by
          intro z hz
          obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
          rcases mem_insert.mp hzJ with rfl | hzJ
          · exact (hxL hzH).elim
          rcases mem_insert.mp hzJ with rfl | hzJ
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_inter.mpr ⟨mem_of_mem_erase hzJ, hzH⟩)
        have h := card_le_card hSub
        have hInsert := card_insert_le y B
        omega
    have hJ9 : J.card = 9 := hSize.trans (by rw [hA8])
    exact c.ten_eight_six_no_retained_nine_width_three hGrade hNoFive hFour hs hs8 hs6
      hJ hJ9 hLost hWidth
  have hMixed (a : Fin 67) (ha : a ∈ A) (x y : Fin 67)
      (hx : OrdinaryPrivateAt G A a x) (hy : OrdinaryPrivateAt G A a y)
      (hxL : x ∉ H) (hxy : x ≠ y) : G.Adj x y :=
    hPair a ha x y hx hy hxy (Or.inr hxL)
  have hNoTriple (a : Fin 67) (ha : a ∈ A) (T : Finset (Fin 67)) (hT3 : T.card = 3)
      (hPriv : ∀ x ∈ T, OrdinaryPrivateAt G A a x) : ¬ G.IsIndepSet T := by
    intro hT
    let I := A.erase a ∪ T
    have hI : G.IsIndepSet I := by
      intro x hx y hy hxy hEdge
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hA (mem_of_mem_erase hx) (mem_of_mem_erase hy) hxy hEdge
      · exact (hPriv y hy).2.2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx) hEdge.symm
      · exact (hPriv x hx).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy) hEdge
      · exact hT hx hy hxy hEdge
    have hDis : Disjoint (A.erase a) T :=
      disjoint_left.mpr fun x hx hxT => (hPriv x hxT).1 (mem_of_mem_erase hx)
    have hI10 : I.card = 10 := by
      change (A.erase a ∪ T).card = 10
      rw [card_union_of_disjoint hDis, card_erase_of_mem ha, hA8, hT3]
    have hKept : C.erase a ⊆ (I \ H).filter (Bare G s) := by
      intro x hx
      obtain ⟨hxNe, hxC⟩ := mem_erase.mp hx
      have hxI : x ∈ I := mem_union_left T (mem_erase.mpr ⟨hxNe, hCA hxC⟩)
      exact mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨hxI, (mem_sdiff.mp (hCL hxC)).2⟩, (mem_filter.mp hxC).2⟩
    have hQ : 5 ≤ bareContacts G (I \ H) s := by
      have h := card_le_card hKept
      change (C.erase a).card ≤ bareContacts G (I \ H) s at h
      have hErase := pred_card_le_card_erase (s := C) (a := a)
      omega
    have hsI : s ∉ I := by
      intro hsI
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < ((I \ H).filter (Bare G s)).card by
        change 0 < bareContacts G (I \ H) s
        omega)
      obtain ⟨hxL, hsx⟩ := mem_filter.mp hx
      exact hI hsI (mem_sdiff.mp hxL).1 hsx.1.ne hsx.1
    exact hNoFive hI hI10 (mem_sdiff.mpr ⟨hs, hsI⟩) hQ

  let O := univ \ A
  let F (a : Fin 67) := fiber G A O a
  let L (a : Fin 67) := fiber G A (O \ H) a
  let U (a : Fin 67) := fiber G A (O ∩ H) a
  let P := oneContact G A O
  have hFPrivate (a x : Fin 67) (hx : x ∈ F a) : OrdinaryPrivateAt G A a x :=
    fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hHCap (a : Fin 67) (ha : a ∈ B) : (F a).card ≤ 2 := by
    have hClique : G.IsClique (F a : Set (Fin 67)) := by
      intro x hx y hy hNe
      exact hPair a (hBA ha) x y (hFPrivate a x hx) (hFPrivate a y hy) hNe (Or.inl (hBH ha))
    exact fiber_card_le_two c.fourFree hClique
  have hFPart (a : Fin 67) : (F a).card = (L a).card + (U a).card := by
    have hLEq : L a = (F a).filter (· ∉ H) := by
      ext x
      simp only [L, F, fiber, mem_filter, mem_sdiff]
      tauto
    have hUEq : U a = (F a).filter (· ∈ H) := by
      ext x
      simp only [U, F, fiber, mem_filter, mem_inter]
      tauto
    have h := card_filter_add_card_filter_not (s := F a) (fun x => x ∈ H)
    rw [← hUEq, ← hLEq] at h
    omega
  have hLWeight (a : Fin 67) (ha : a ∈ C) : 5 * (F a).card ≤ 10 + 3 * (U a).card := by
    rw [hFPart]
    exact ordinary_private_fiber_weight_bound c.fourFree hMixed hNoTriple (hCA ha)
  have hW := sum_le_sum (s := C) hLWeight
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hC6] at hW
  have hHS := sum_le_sum (s := B) hHCap
  simp only [sum_const, smul_eq_mul, hB2] at hHS
  have hUS : (∑ a ∈ A, (U a).card) = (oneContact G A (O ∩ H)).card :=
    sum_fiber_sizes G A (O ∩ H)
  have hUCap : (oneContact G A (O ∩ H)).card ≤ 8 := by
    have hSub : oneContact G A (O ∩ H) ⊆ (H \ A).erase s := by
      intro x hx
      obtain ⟨hxO, hxH⟩ := mem_inter.mp (mem_filter.mp hx).1
      have hxA := (mem_sdiff.mp hxO).2
      refine mem_erase.mpr ⟨?_, mem_sdiff.mpr ⟨hxH, hxA⟩⟩
      intro h
      subst x
      have hOne : (A.filter (G.Adj s)).card = 1 := (mem_filter.mp hx).2
      have hAdj : A.filter (G.Adj s) = A :=
        filter_eq_self.mpr (fun w hw => (mem_filter.mp hw).2.1)
      rw [hAdj, hA8] at hOne
      omega
    have h := card_le_card hSub
    have hsOut : s ∈ H \ A := mem_sdiff.mpr ⟨hs, hsA⟩
    rw [card_erase_of_mem hsOut] at h
    have hPart := c.high_partition A
    change (H \ A).card + B.card = 11 at hPart
    omega
  have hUAll : (∑ a ∈ C, (U a).card) ≤ 8 := by
    have hSub := sum_le_sum_of_subset_of_nonneg (f := fun a => (U a).card) hCA
      (fun _ _ _ => Nat.zero_le _)
    omega
  have hSumF : (∑ a ∈ C, (F a).card) + (∑ a ∈ B, (F a).card) = P.card := by
    have hSum : (∑ a ∈ C ∪ B, (F a).card) =
        (∑ a ∈ C, (F a).card) + (∑ a ∈ B, (F a).card) := sum_union hCB
    rw [hUnion] at hSum
    exact hSum.symm.trans (sum_fiber_sizes G A O)
  have hPCap : P.card ≤ 20 := by omega
  have hCardCenter : A.filter (G.Adj s) = A :=
    filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2.1)
  have hExtra := single_le_sum (s := O) (f := fun x => (A.filter (G.Adj x)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ s, hsA⟩)
  rw [hCardCenter, hA8] at hExtra
  have hInc := ordinary_private_card_add_degree_sum hA hDom
  change (∑ x ∈ A, G.degree x) + P.card =
    2 * (67 - A.card) + (∑ x ∈ O, ((A.filter (G.Adj x)).card - 2)) at hInc
  have hDegreeCap := sum_le_sum (s := A) (fun x _ => c.degree x)
  simp only [sum_const, smul_eq_mul, hA8] at hDegreeCap
  have hD13 (x : Fin 67) (hx : x ∈ A) : G.degree x = 13 := by
    have hLe := c.degree x
    have hRest := sum_le_sum (s := A.erase x) (fun w _ => c.degree w)
    simp only [sum_const, smul_eq_mul, card_erase_of_mem hx, hA8] at hRest
    have hFull := sum_erase_add A (fun w => G.degree w) hx
    omega
  have hU7 : 7 ≤ (∑ a ∈ C, (U a).card) := by omega

  let R := C.biUnion U
  have hFibDis (a : Fin 67) (_ : a ∈ C) (b : Fin 67) (_ : b ∈ C) (hNe : a ≠ b) :
      Disjoint (U a) (U b) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hEq := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    exact hNe (singleton_inj.mp hEq)
  have hR7 : 7 ≤ R.card := by
    change 7 ≤ (C.biUnion U).card
    rw [card_biUnion hFibDis]
    exact hU7
  have hRAlong (x : Fin 67) (hx : x ∈ R) : x ∈ O ∩ H := by
    obtain ⟨a, _, hxa⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hxa).1
  have hDisBR : Disjoint B R := disjoint_left.mpr fun x hxB hxR =>
    (mem_sdiff.mp (mem_inter.mp (hRAlong x hxR)).1).2 (hBA hxB)
  have hBRH : B ∪ R ⊆ H := union_subset hBH (fun x hx => (mem_inter.mp (hRAlong x hx)).2)
  have hBRCard : (B ∪ R).card = B.card + R.card := card_union_of_disjoint hDisBR
  have hNoHigh (v : Fin 67) (hv : v ∈ B) : (H.filter (G.Adj v)).card ≤ 2 := by
    have hSub : H.filter (G.Adj v) ⊆ H \ (B ∪ R) := by
      intro x hx
      obtain ⟨hxH, hvx⟩ := mem_filter.mp hx
      refine mem_sdiff.mpr ⟨hxH, ?_⟩
      intro hxBR
      rcases mem_union.mp hxBR with hxB | hxR
      · exact hA (hBA hv) (hBA hxB) hvx.ne hvx
      · obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hxR
        have hPriv := fiber_private hxa (mem_sdiff.mp (mem_inter.mp (hRAlong x hxR)).1).2
        have hNe : v ≠ a := fun h => (mem_sdiff.mp (hCL ha)).2 (h ▸ hBH hv)
        exact hPriv.2.2 v (hBA hv) hNe hvx.symm
    have h := card_le_card hSub
    rw [card_sdiff_of_subset hBRH, c.eleven, hBRCard, hB2] at h
    omega
  have hBGrade (v : Fin 67) (hv : v ∈ B) : bareDegree G v ≤ 7 := by
    by_contra! hLarge
    have hvH := hBH hv
    have hGrade8 : bareDegree G v = 8 := by have := hGrade v hvH; omega
    have hBareHigh : bareContacts G H v ≤ 2 := by
      have hSub : H.filter (Bare G v) ⊆ H.filter (G.Adj v) :=
        fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
      exact (card_le_card hSub).trans (hNoHigh v hv)
    have hSplit := bare_grade_spoke_split (G := G) (H := H) v
    have hSpoke6 : spokes G H v = 6 := by have := hSpokes v hvH; omega
    have hOrdBare (x : Fin 67) (hx : G.Adj v x) : Bare G v x :=
      c.ten_eight_spoke_six_neighbors_bare hGrade hNoFive hFour hvH hGrade8 hSpoke6 hx
    have hDegree : G.degree v = bareDegree G v := by
      rw [← G.card_neighborFinset_eq_degree]
      apply congrArg card
      ext x
      simp only [mem_neighborFinset, mem_filter, mem_univ, true_and]
      exact ⟨hOrdBare x, And.left⟩
    have := hD13 v (hBA hv)
    omega

  have hLocal : OrdinaryLocal G A := by
    refine ⟨hDom, ?_⟩
    intro a ha x y hx hy hxy
    by_contra hMiss
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hSize, hLost⟩ := private_pair_row hA ha hx hy hxy hMiss
    change J.card = A.card + 1 at hSize
    have hJ9 : J.card = 9 := by omega
    have hErase := card_erase_of_mem ha
    have hKeepHigh : ((A.erase a) ∩ H).card ≤ 2 := by
      have hSub : (A.erase a) ∩ H ⊆ B :=
        fun z hz => mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩
      exact (card_le_card hSub).trans hB2.le
    have hOldRaw := independent_bare_sum_high_low_cap c.lowGrade (I := A.erase a) (r := 7)
      (fun z hz => hBGrade z (mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hz).1,
        (mem_inter.mp hz).2⟩))
    have hPart := card_sdiff_add_card_inter (A.erase a) H
    have hx8 : bareDegree G x ≤ 8 := by
      by_cases hxH : x ∈ H
      · exact hGrade x hxH
      · exact (c.lowGrade x hxH).trans (by decide)
    have hy8 : bareDegree G y ≤ 8 := by
      by_cases hyH : y ∈ H
      · exact hGrade y hyH
      · exact (c.lowGrade y hyH).trans (by decide)
    have hxOut : x ∉ insert y (A.erase a) := by
      simp [hxy, hx.1]
    have hyOut : y ∉ A.erase a := fun h => hy.1 (mem_of_mem_erase h)
    have hCap : (∑ z ∈ J, bareDegree G z) ≤ 55 := by
      change (∑ z ∈ insert x (insert y (A.erase a)), bareDegree G z) ≤ 55
      rw [sum_insert hxOut, sum_insert hyOut]
      omega
    exact c.ten_eight_six_no_retained_nine_with_raw_cap hNoFive hFour hs hs8 hs6 hJ hJ9 hLost hCap
  have hOrd := ordinary_local_deficit_private_excess_bound (P := ∅) c.fourFree hA hLocal
    (empty_subset _) (by simp) (fun x _ => c.degree x)
  have hBare : bareContacts G A s = A.card := by
    change (A.filter (Bare G s)).card = A.card
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)]
  have hCharge := single_le_sum (s := univ \ A) (f := fun x => bareContacts G A x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ s, hsA⟩)
  simp [hA8] at hOrd
  omega

#print axioms Context.ten_no_grade_eight_six_spokes_of_grade_le_eight

end Erdos151.Order67.ElevenHighThirteen
