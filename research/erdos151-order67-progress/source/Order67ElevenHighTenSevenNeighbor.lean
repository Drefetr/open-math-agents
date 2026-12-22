import Order67AtMostFiveHighCommon
import Order67ElevenHighElevenIsolation
import Order67PackingArithmetic
import Order67TenAnchorLinkCaps

/-! A seven-spoke center cannot have a high bare neighbor of grade nine or ten. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private four_clique_absurd oneContact
  sum_fiber_sizes swap_two)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.ten_no_width_four_of_retained_five_and_six_bare (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hGradeSum : ∀ x ∈ H, bareDegree G x + spokes G H x ≤ 15)
    {v : Fin 67} {I : Finset (Fin 67)} (hI : G.IsIndepSet I)
    (hI10 : I.card = 10) (hWidth : (I ∩ H).card ≤ 4) (hv : v ∈ H \ I)
    (hQ : 5 ≤ bareContacts G (I \ H) v) (hP : 6 ≤ bareContacts G I v) : False := by
  have hLocal := ordinary_local_of_maximum_independent hI (hI10.trans hAlpha.symm)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  simp [rankFloor, hI10] at hFloor
  have hCap := c.raw_add_spoke_budget hI hv (s := 15)
    (fun x hx => hGradeSum x (mem_inter.mp hx).2)
  have hCut := card_sdiff_add_card_inter I H
  have hPart := c.high_partition I
  omega

open Classical in
private theorem Context.ten_no_width_two_enlargement_of_low_seven_and_high (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hGradeSum : ∀ x ∈ H, bareDegree G x + spokes G H x ≤ 15)
    {v : Fin 67} (hv : v ∈ H) {A C J : Finset (Fin 67)}
    (hA8 : A.card = 8) (hC7 : C.card = 7) (hCA : C ⊆ A) (hCL : C ⊆ lows H)
    (hOld : ∀ x ∈ A, Bare G v x)
    (hJ : G.IsIndepSet J) (hJ9 : J.card = 9) (hJWidth : (J ∩ H).card ≤ 2)
    (hLost : (A \ J).card ≤ 1) : False := by
  by_cases hLocal : OrdinaryLocal G J
  · have hChain : EnlargementChain A J 1 := .step (by omega) hLost (.refl J)
    have hRaw := c.retained_raw_budget (s := 10) hOld hJ hChain (by omega)
      (fun x _ => (bare_degree_le_independence_number G x).trans hAlpha.le)
    have hFloor := c.local_rank_floor hJ hLocal (by omega) (by omega)
    simp [rankFloor, hJ9] at hFloor
    have hCut := card_sdiff_add_card_inter J H
    omega
  · obtain ⟨I, hI, hEnlarge⟩ := exists_ordinary_enlargement_step hJ hLocal
    have hI10 : I.card = 10 := by have := hEnlarge.size; omega
    have hWidth := step_high_bound (H := H) hEnlarge
    have hChain : EnlargementChain A I 2 :=
      .step (by omega) hLost (.step hEnlarge.size hEnlarge.lost (.refl I))
    obtain ⟨hvI, hP⟩ := retained_center_contact hOld hI hChain (by omega)
    have hRetain := enlargement_chain_retains_lows hChain (empty_subset A) hCA (by simp)
    have hRen : 5 ≤ (C ∩ I).card := by simp [hC7] at hRetain; omega
    have hSub : C ∩ I ⊆ (I \ H).filter (Bare G v) := by
      intro x hx
      obtain ⟨hxC, hxI⟩ := mem_inter.mp hx
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxI, (mem_sdiff.mp (hCL hxC)).2⟩, hOld x (hCA hxC)⟩
    exact c.ten_no_width_four_of_retained_five_and_six_bare hAlpha hGradeSum hI hI10
      (by omega) (mem_sdiff.mpr ⟨hv, hvI⟩) (hRen.trans (card_le_card hSub)) (by omega)

open Classical in
theorem ordinary_private_fiber_weight_bound {A : Finset (Fin 67)} {a : Fin 67}
    (hK4 : G.CliqueFree 4)
    (hMixed : ∀ a ∈ A, ∀ x y, OrdinaryPrivateAt G A a x → OrdinaryPrivateAt G A a y →
      x ∉ H → x ≠ y → G.Adj x y)
    (hNoTriple : ∀ a ∈ A, ∀ T : Finset (Fin 67), T.card = 3 →
      (∀ x ∈ T, OrdinaryPrivateAt G A a x) → ¬ G.IsIndepSet T)
    (ha : a ∈ A) :
    5 * ((fiber G A ((univ \ A) \ H) a).card + (fiber G A ((univ \ A) ∩ H) a).card) ≤
      10 + 3 * (fiber G A ((univ \ A) ∩ H) a).card := by
  let O := univ \ A
  let L (a : Fin 67) := fiber G A (O \ H) a
  let U (a : Fin 67) := fiber G A (O ∩ H) a
  have hPL (a x : Fin 67) (hx : x ∈ L a) : OrdinaryPrivateAt G A a x :=
    fiber_private hx (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2
  have hPU (a x : Fin 67) (hx : x ∈ U a) : OrdinaryPrivateAt G A a x :=
    fiber_private hx (mem_sdiff.mp (mem_inter.mp (mem_filter.mp hx).1).1).2
  have hNotH (a x : Fin 67) (hx : x ∈ L a) : x ∉ H :=
    (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hTerm (a : Fin 67) (ha : a ∈ A) :
      5 * ((L a).card + (U a).card) ≤ 10 + 3 * (U a).card := by
    have hLClique : G.IsClique (L a : Set (Fin 67)) := by
      intro x hx y hy hNe
      exact hMixed a ha x y (hPL a x hx) (hPL a y hy) (hNotH a x hx) hNe
    have hL : (L a).card ≤ 2 := AtMostFiveHigh.fiber_card_le_two hK4 hLClique
    have hUSmall (T : Finset (Fin 67)) (hTU : T ⊆ U a) (hT : G.IsIndepSet T) : T.card ≤ 2 := by
      by_contra! hBig
      obtain ⟨R, hRT, hR3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
      exact hNoTriple a ha R hR3 (fun x hx => hPU a x (hTU (hRT hx)))
        (hT.mono (coe_subset.mpr hRT))
    have hUFree : G.CliqueFreeOn (U a : Set (Fin 67)) 3 := by
      intro T hTU hTri
      exact hK4 _ (hTri.insert (a := a) fun x hx => (hPU a x (hTU hx)).2.1.symm)
    by_cases hL0 : (L a).card = 0
    · have hU := triangleFree_independentTwo_card_le_five hUFree hUSmall
      exact ordinary_private_group_weight_bound (Or.inr (Or.inr ⟨hL0, hU⟩))
    · obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (L a).card by omega)
      have hSeen (x : Fin 67) (hx : x ∈ U a) : G.Adj z x :=
        hMixed a ha z x (hPL a z hz) (hPU a x hx) (hNotH a z hz)
          (fun h => hNotH a z hz (h ▸ (mem_inter.mp (mem_filter.mp hx).1).2))
      have hInd : G.IsIndepSet (U a : Set (Fin 67)) := by
        intro x hx y hy hxy hEdge
        exact four_clique_absurd hK4 (hPU a x hx).2.1.symm (hPU a y hy).2.1.symm
          hEdge (hPL a z hz).2.1 (hSeen x hx) (hSeen y hy)
      have hU := hUSmall (U a) Subset.rfl hInd
      by_cases hL1 : (L a).card = 1
      · exact ordinary_private_group_weight_bound (Or.inr (Or.inl ⟨hL1, hU⟩))
      · have hL2 : (L a).card = 2 := by omega
        have hU0 : (U a).card = 0 := by
          by_contra hNonempty
          obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero hNonempty)
          obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < (L a).card by omega)
          have hwH := (mem_inter.mp (mem_filter.mp hw).1).2
          have hMix (t : Fin 67) (ht : t ∈ L a) : G.Adj w t :=
            (hMixed a ha t w (hPL a t ht) (hPU a w hw) (hNotH a t ht)
              (fun h => hNotH a t ht (h ▸ hwH))).symm
          exact four_clique_absurd hK4 (hPL a x hx).2.1.symm (hPL a y hy).2.1.symm
            (hLClique hx hy hxy) (hPU a w hw).2.1 (hMix x hx) (hMix y hy)
        exact ordinary_private_group_weight_bound (Or.inl ⟨hL2, hU0⟩)
  exact hTerm a ha

open Classical in
private theorem seven_neighbor_private_weight {A : Finset (Fin 67)}
    (hK4 : G.CliqueFree 4)
    (hMixed : ∀ a ∈ A, ∀ x y, OrdinaryPrivateAt G A a x → OrdinaryPrivateAt G A a y →
      x ∉ H → x ≠ y → G.Adj x y)
    (hNoTriple : ∀ a ∈ A, ∀ T : Finset (Fin 67), T.card = 3 →
      (∀ x ∈ T, OrdinaryPrivateAt G A a x) → ¬ G.IsIndepSet T) :
    5 * (oneContact G A (univ \ A)).card ≤
      10 * A.card + 3 * (oneContact G A ((univ \ A) ∩ H)).card := by
  let O := univ \ A
  let L (a : Fin 67) := fiber G A (O \ H) a
  let U (a : Fin 67) := fiber G A (O ∩ H) a
  have hTerm (a : Fin 67) (ha : a ∈ A) :
      5 * ((L a).card + (U a).card) ≤ 10 + 3 * (U a).card :=
    ordinary_private_fiber_weight_bound hK4 hMixed hNoTriple ha
  have hSum := sum_le_sum (s := A) hTerm
  simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hSum
  have hSL := sum_fiber_sizes G A (O \ H)
  have hSU := sum_fiber_sizes G A (O ∩ H)
  change (∑ a ∈ A, (L a).card) = (oneContact G A (O \ H)).card at hSL
  change (∑ a ∈ A, (U a).card) = (oneContact G A (O ∩ H)).card at hSU
  have hEqL : oneContact G A (O \ H) = (oneContact G A O).filter (· ∉ H) := by
    ext x
    simp only [oneContact, mem_filter, mem_sdiff]
    tauto
  have hEqU : oneContact G A (O ∩ H) = (oneContact G A O).filter (· ∈ H) := by
    ext x
    simp only [oneContact, mem_filter, mem_inter]
    tauto
  have hTotal := card_filter_add_card_filter_not (s := oneContact G A O) (fun x => x ∈ H)
  rw [← hEqU, ← hEqL] at hTotal
  change 5 * (oneContact G A O).card ≤ 10 * A.card + 3 * (oneContact G A (O ∩ H)).card
  omega

open Classical in
theorem Context.ten_no_seven_spoke_bare_to_grade_nine_or_more (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hGradeSum : ∀ x ∈ H, bareDegree G x + spokes G H x ≤ 15)
    (hOrdinaryDegree : ∀ x ∈ H, 9 ≤ bareDegree G x → G.degree x ≤ 11)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H) (hv7 : spokes G H v = 7)
    (hu9 : 9 ≤ bareDegree G u) : ¬ Bare G v u := by
  intro hvu
  let C := (lows H).filter (Bare G v)
  let A := insert u C
  have hC7 : C.card = 7 := hv7
  have hCL : C ⊆ lows H := filter_subset _ _
  have huC : u ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hu
  have huA : u ∈ A := mem_insert_self _ _
  have hA8 : A.card = 8 := by
    change (insert u C).card = 8
    rw [card_insert_of_notMem huC, hC7]
  have hOld (x : Fin 67) (hx : x ∈ A) : Bare G v x := by
    rcases mem_insert.mp hx with rfl | hx
    · exact hvu
    · exact (mem_filter.mp hx).2
  have hA : G.IsIndepSet A :=
    (bareNeighbors_independent G univ v).mono (coe_subset.mpr fun x hx =>
      mem_filter.mpr ⟨mem_univ _, hOld x hx⟩)
  have hvA : v ∉ A := fun h => (hOld v h).1.ne rfl
  have hHigh (x : Fin 67) (hx : x ∈ A) (hxH : x ∈ H) : x = u := by
    rcases mem_insert.mp hx with rfl | hx
    · rfl
    · exact ((mem_sdiff.mp (hCL hx)).2 hxH).elim
  have hNoNine {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ9 : J.card = 9)
      (hWidth : (J ∩ H).card ≤ 2) (hLost : (A \ J).card ≤ 1) : False :=
    c.ten_no_width_two_enlargement_of_low_seven_and_high hAlpha hGradeSum hv
      hA8 hC7 (subset_insert u C) hCL hOld hJ hJ9 hWidth hLost
  have hDom : ∀ x ∉ A, ∃ a ∈ A, G.Adj x a := by
    by_contra! hMiss
    obtain ⟨x, hx, hNo⟩ := hMiss
    let J := insert x A
    have hJ : G.IsIndepSet J := indep_insert_of_misses hA hNo
    have hJ9 : J.card = 9 := by
      change (insert x A).card = 9
      rw [card_insert_of_notMem hx, hA8]
    have hSub : J ∩ H ⊆ {x, u} := by
      intro y hy
      obtain ⟨hyJ, hyH⟩ := mem_inter.mp hy
      rcases mem_insert.mp hyJ with rfl | hyA
      · exact mem_insert_self _ _
      · rw [hHigh y hyA hyH]
        exact mem_insert_of_mem (mem_singleton_self u)
    have hLost : A \ J = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_insert x A)
    exact hNoNine hJ hJ9 ((card_le_card hSub).trans card_le_two) (by simp [hLost])
  have hMixed (a : Fin 67) (ha : a ∈ A) (x y : Fin 67)
      (hx : OrdinaryPrivateAt G A a x) (hy : OrdinaryPrivateAt G A a y)
      (hxL : x ∉ H) (hxy : x ≠ y) : G.Adj x y := by
    by_contra hMiss
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hJSize⟩ := swap_two hA ha hx hy hxy hMiss
    have hJ9 : J.card = 9 := by
      change J.card = A.card + 1 at hJSize
      omega
    have hSub : J ∩ H ⊆ {y, u} := by
      intro z hz
      obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
      rcases mem_insert.mp hzJ with rfl | hzJ
      · exact (hxL hzH).elim
      rcases mem_insert.mp hzJ with rfl | hzJ
      · exact mem_insert_self _ _
      · rw [hHigh z (mem_of_mem_erase hzJ) hzH]
        exact mem_insert_of_mem (mem_singleton_self u)
    have hLost : A \ J ⊆ {a} := by
      intro z hz
      obtain ⟨hzA, hzJ⟩ := mem_sdiff.mp hz
      apply mem_singleton.mpr
      by_contra hNe
      exact hzJ (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hNe, hzA⟩)))
    exact hNoNine hJ hJ9 ((card_le_card hSub).trans card_le_two)
      (by simpa using card_le_card hLost)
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
    have hWidth : (I ∩ H).card ≤ 4 := by
      have hSub : I ∩ H ⊆ insert u T := by
        intro x hx
        obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
        rcases mem_union.mp hxI with hxOld | hxT
        · rw [hHigh x (mem_of_mem_erase hxOld) hxH]
          exact mem_insert_self _ _
        · exact mem_insert_of_mem hxT
      have h := card_le_card hSub
      have hInsert := card_insert_le u T
      omega
    have hKept : C.erase a ⊆ (I \ H).filter (Bare G v) := by
      intro x hx
      obtain ⟨hxNe, hxC⟩ := mem_erase.mp hx
      have hxI : x ∈ I := mem_union_left T (mem_erase.mpr ⟨hxNe, mem_insert_of_mem hxC⟩)
      exact mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨hxI, (mem_sdiff.mp (hCL hxC)).2⟩, (mem_filter.mp hxC).2⟩
    have hQ : 6 ≤ bareContacts G (I \ H) v := by
      have h := card_le_card hKept
      change (C.erase a).card ≤ bareContacts G (I \ H) v at h
      have hErase := pred_card_le_card_erase (s := C) (a := a)
      omega
    have hP : bareContacts G (I \ H) v ≤ bareContacts G I v :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    have hvI : v ∉ I := by
      intro hvI
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < ((I \ H).filter (Bare G v)).card by
        change 0 < bareContacts G (I \ H) v
        omega)
      obtain ⟨hxL, hvx⟩ := mem_filter.mp hx
      exact hI hvI (mem_sdiff.mp hxL).1 hvx.1.ne hvx.1
    exact c.ten_no_width_four_of_retained_five_and_six_bare hAlpha hGradeSum hI hI10 hWidth
      (mem_sdiff.mpr ⟨hv, hvI⟩) (by omega) (by omega)
  have hWeight := seven_neighbor_private_weight (H := H) c.fourFree hMixed hNoTriple
  have hCenter : A.filter (G.Adj v) = A := filter_eq_self.mpr (fun x hx => (hOld x hx).1)
  have hHighCap : (oneContact G A ((univ \ A) ∩ H)).card ≤ 9 := by
    have hSub : oneContact G A ((univ \ A) ∩ H) ⊆ (H.erase u).erase v := by
      intro x hx
      have hxRem : x ∈ (univ \ A) ∩ H := (mem_filter.mp hx).1
      obtain ⟨hxL, hxH⟩ := mem_inter.mp hxRem
      have hxu : x ≠ u := fun h => (mem_sdiff.mp hxL).2 (h ▸ huA)
      have hxv : x ≠ v := by
        intro h
        subst x
        have hOne : (A.filter (G.Adj v)).card = 1 := (mem_filter.mp hx).2
        rw [hCenter, hA8] at hOne
        omega
      exact mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, hxH⟩⟩
    have h := card_le_card hSub
    rw [card_erase_of_mem (mem_erase.mpr ⟨hvu.1.ne, hv⟩), card_erase_of_mem hu, c.eleven] at h
    omega
  have hSum := sum_le_sum (s := A.erase u) fun x _ => c.degree x
  rw [sum_const, smul_eq_mul, card_erase_of_mem huA, hA8] at hSum
  have hDegree := sum_erase_add A (fun x => G.degree x) huA
  have huDegree := hOrdinaryDegree u hu hu9
  have hExtra := single_le_sum (s := univ \ A)
    (f := fun x => (A.filter (G.Adj x)).card - 2) (fun _ _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨mem_univ v, hvA⟩)
  rw [hCenter, hA8] at hExtra
  have hPrivate := ordinary_private_card_add_degree_sum hA hDom
  change (∑ x ∈ A, G.degree x) + (oneContact G A (univ \ A)).card =
    2 * (67 - A.card) + (∑ x ∈ univ \ A, ((A.filter (G.Adj x)).card - 2)) at hPrivate
  omega

open Classical in
theorem Context.ten_bare_grade_le_nine_of_spokes_le_seven (c : Context G H)
    (hAlpha : G.indepNum = 10) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGradeSum : ∀ v ∈ H, bareDegree G v + spokes G H v ≤ 15)
    (hOrdinaryDegree : ∀ v ∈ H, 9 ≤ bareDegree G v → G.degree v ≤ 11)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≤ 9 := by
  by_contra! hBig
  have hTop := bare_degree_le_independence_number G u
  have hu10 : bareDegree G u = 10 := by omega
  let I := univ.filter (Bare G u)
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ u
  have hI10 : I.card = 10 := hu10
  have huI : u ∉ I := fun h => (mem_filter.mp h).2.1.ne rfl
  have hLocal := ordinary_local_of_maximum_independent hI (hI10.trans hAlpha.symm)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  simp [rankFloor, hI10] at hFloor
  have hChosen (v : Fin 67) (hv : v ∈ I ∩ H) : spokes G H v ≤ 6 := by
    obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
    by_contra! hMany
    have hv7 : spokes G H v = 7 := by have := hSpokes v hvH; omega
    have huv := (mem_filter.mp hvI).2
    have hvu : Bare G v u :=
      ⟨huv.1.symm, fun ⟨w, hwv, hwu⟩ => huv.2 ⟨w, hwu, hwv⟩⟩
    exact c.ten_no_seven_spoke_bare_to_grade_nine_or_more hAlpha hGradeSum
      hOrdinaryDegree hvH hu hv7 (by omega) hvu
  have hSum : (∑ v ∈ I ∩ H, spokes G H v) ≤ 6 * (I ∩ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := I ∩ H) hChosen)
  have hMarked := c.marked_spoke_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
  have hQ : bareContacts G (I \ H) u = (I \ H).card := by
    change ((I \ H).filter (Bare G u)).card = (I \ H).card
    rw [filter_eq_self.mpr (fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).2)]
  have hCut := card_sdiff_add_card_inter I H
  have hPart := c.high_partition I
  omega

#print axioms Context.ten_no_seven_spoke_bare_to_grade_nine_or_more
#print axioms Context.ten_bare_grade_le_nine_of_spokes_le_seven

end Erdos151.Order67.ElevenHighThirteen
