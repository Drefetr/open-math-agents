import Order67ElevenHighThirteenInitial
import Order67TenHighNineLedger

/-! The low private fibers of six bare spokes at eleven highs. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem independent_union_of_no_edges {A B : Finset (Fin 67)}
    (hA : G.IsIndepSet A) (hB : G.IsIndepSet B)
    (hMiss : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    G.IsIndepSet (A ∪ B : Finset (Fin 67)) := by
  intro x hx y hy hNe hAdj
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact hA hx hy hNe hAdj
  · exact hMiss x hx y hy hAdj
  · exact hMiss y hy x hx hAdj.symm
  · exact hB hx hy hNe hAdj

open Classical in
private theorem swap_private_pair_append_independent
    {C T : Finset (Fin 67)} {a x y : Fin 67}
    (hC : G.IsIndepSet C) (hC6 : C.card = 6) (hCL : C ⊆ lows H) (ha : a ∈ C)
    (hx : x ∈ fiber G C (lows H \ C) a)
    (hy : y ∈ fiber G C (lows H \ C) a) (hxy : x ≠ y) (hPair : ¬ G.Adj x y)
    (hT : G.IsIndepSet T) (hDisj : Disjoint T C) (hxT : x ∉ T) (hyT : y ∉ T)
    (hMiss : ∀ v ∈ T, (∀ w ∈ C, ¬ G.Adj v w) ∧ ¬ G.Adj v x ∧ ¬ G.Adj v y) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 7 + T.card ∧
      5 ≤ (C ∩ J).card ∧ J ⊆ lows H ∪ T ∧ (J ∩ H).card ≤ T.card := by
  obtain ⟨hxL, hxC⟩ := mem_sdiff.mp (mem_filter.mp hx).1
  obtain ⟨hyL, hyC⟩ := mem_sdiff.mp (mem_filter.mp hy).1
  let B := insert x (insert y (C.erase a))
  obtain ⟨hB, hBSize⟩ := swap_two hC ha (fiber_private hx hxC)
    (fiber_private hy hyC) hxy hPair
  have hBL : B ⊆ lows H := insert_subset hxL (insert_subset hyL ((erase_subset _ _).trans hCL))
  let J := B ∪ T
  have hBT : Disjoint B T := disjoint_left.mpr (by
    intro v hvB hvT
    rcases mem_insert.mp hvB with rfl | hvB
    · exact hxT hvT
    rcases mem_insert.mp hvB with rfl | hvC
    · exact hyT hvT
    · exact disjoint_left.mp hDisj hvT (mem_of_mem_erase hvC))
  have hBetween (v : Fin 67) (hv : v ∈ B) (w : Fin 67) (hw : w ∈ T) : ¬ G.Adj v w := by
    intro hadj
    rcases mem_insert.mp hv with rfl | hv
    · exact (hMiss w hw).2.1 hadj.symm
    rcases mem_insert.mp hv with rfl | hv
    · exact (hMiss w hw).2.2 hadj.symm
    · exact (hMiss w hw).1 v (mem_of_mem_erase hv) hadj.symm
  have hSize : J.card = 7 + T.card := by
    change B.card = C.card + 1 at hBSize
    rw [show J = B ∪ T from rfl, card_union_of_disjoint hBT, hBSize, hC6]
  have hRemain : C.erase a ⊆ C ∩ J := by
    intro v hv
    exact mem_inter.mpr ⟨mem_of_mem_erase hv,
      mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hv))⟩
  have hKeep := card_le_card hRemain
  rw [card_erase_of_mem ha, hC6] at hKeep
  have hWidth : J ∩ H ⊆ T := by
    intro v hv
    obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
    exact (mem_union.mp hvJ).elim
      (fun h => ((mem_sdiff.mp (hBL h)).2 hvH).elim) id
  exact ⟨J, independent_union_of_no_edges hB hT hBetween, hSize, hKeep,
    union_subset_union hBL Subset.rfl, card_le_card hWidth⟩

open Classical in
private theorem private_fiber_le_five_of_no_retained_low_eight
    (c : Context G H) {C : Finset (Fin 67)}
    (hC : G.IsIndepSet C) (hC6 : C.card = 6) (hCL : C ⊆ lows H)
    (hNo8 : ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card = 8 →
      J ⊆ lows H → 5 ≤ (C ∩ J).card → False)
    {a : Fin 67} (ha : a ∈ C) : (fiber G C (lows H \ C) a).card ≤ 5 := by
  let F := fiber G C (lows H \ C) a
  have hTri : G.CliqueFreeOn (F : Set (Fin 67)) 3 := by
    intro T hTF hTri
    exact c.fourFree _ (hTri.insert (a := a) fun x hx => (fiber_contact (hTF hx)).2.symm)
  apply triangleFree_independentTwo_card_le_five hTri
  intro T hTF hT
  by_contra! hLarge
  obtain ⟨R, hRT, hR3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
  have hRF := hRT.trans hTF
  have hR := hT.mono (coe_subset.mpr hRT)
  have hPrivate (z : Fin 67) (hz : z ∈ R) : OrdinaryPrivateAt G C a z :=
    fiber_private (hRF hz) (mem_sdiff.mp (mem_filter.mp (hRF hz)).1).2
  let J := C.erase a ∪ R
  have hErase : G.IsIndepSet (C.erase a : Finset (Fin 67)) :=
    hC.mono (coe_subset.mpr (erase_subset _ _))
  have hBetween (x : Fin 67) (hx : x ∈ C.erase a) (y : Fin 67) (hy : y ∈ R) :
      ¬ G.Adj x y := fun h =>
    (hPrivate y hy).2.2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx) h.symm
  have hJ : G.IsIndepSet J := independent_union_of_no_edges hErase hR hBetween
  have hDisj : Disjoint (C.erase a) R := disjoint_left.mpr fun x hxC hxR =>
    (hPrivate x hxR).1 (mem_of_mem_erase hxC)
  have hJ8 : J.card = 8 := by rw [show J = C.erase a ∪ R from rfl,
    card_union_of_disjoint hDisj, card_erase_of_mem ha, hC6, hR3]
  have hJL : J ⊆ lows H := union_subset ((erase_subset _ _).trans hCL)
    (fun x hx => (mem_sdiff.mp (mem_filter.mp (hRF hx)).1).1)
  have hRemain : C.erase a ⊆ C ∩ J := fun x hx =>
    mem_inter.mpr ⟨mem_of_mem_erase hx, mem_union_left _ hx⟩
  have hKeep := card_le_card hRemain
  rw [card_erase_of_mem ha, hC6] at hKeep
  exact hNo8 J hJ hJ8 hJL hKeep

open Classical in
private theorem positive_contacts_card_le_sum (C S : Finset (Fin 67)) :
    (S.filter (fun v => ordinaryContacts G C v ≠ 0)).card ≤
      ∑ v ∈ S, ordinaryContacts G C v := by
  have hAt (v : Fin 67) (_ : v ∈ S) :
      (if ordinaryContacts G C v ≠ 0 then 1 else 0) ≤ ordinaryContacts G C v := by
    split <;> omega
  have hSum := sum_le_sum hAt
  simpa [← sum_filter] using hSum

open Classical in
private theorem six_spoke_fiber_pair_lower_bound (c : Context G H)
    {C : Finset (Fin 67)} (hC : G.IsIndepSet C) (hC6 : C.card = 6) (hCL : C ⊆ lows H)
    (hNo9 : ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card = 9 →
      (J ∩ H).card ≤ 2 → 5 ≤ (C ∩ J).card → False)
    {v w a : Fin 67} (hv : v ∈ H) (hw : w ∈ H) (hvw : v ≠ w)
    (hNo : ¬ G.Adj v w) (hMissV : ∀ x ∈ C, ¬ G.Adj v x)
    (hMissW : ∀ x ∈ C, ¬ G.Adj w x) (ha : a ∈ C) :
    (fiber G C (lows H \ C) a).card ≤
      ordinaryContacts G (fiber G C (lows H \ C) a) v +
        ordinaryContacts G (fiber G C (lows H \ C) a) w + 2 := by
  let F := fiber G C (lows H \ C) a
  let M := F.filter fun x => ¬ G.Adj v x ∧ ¬ G.Adj w x
  let T : Finset (Fin 67) := {v, w}
  have hT : G.IsIndepSet T := by
    intro x hx y hy hxy hAdj
    simp only [T, mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy rfl
    · exact hNo hAdj
    · exact hNo hAdj.symm
    · exact hxy rfl
  have hTH : T ⊆ H := insert_subset hv (singleton_subset_iff.mpr hw)
  have hT2 : T.card = 2 := card_pair hvw
  have hDisj : Disjoint T C := disjoint_left.mpr fun x hxT hxC =>
    (mem_sdiff.mp (hCL hxC)).2 (hTH hxT)
  have hMCl : G.IsClique (M : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hxyNot
    obtain ⟨hxF, hxMiss⟩ := mem_filter.mp hx
    obtain ⟨hyF, hyMiss⟩ := mem_filter.mp hy
    have hxT : x ∉ T := fun h => (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hxF).1).1).2 (hTH h)
    have hyT : y ∉ T := fun h => (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hyF).1).1).2 (hTH h)
    have hMiss (z : Fin 67) (hz : z ∈ T) :
        (∀ t ∈ C, ¬ G.Adj z t) ∧ ¬ G.Adj z x ∧ ¬ G.Adj z y := by
      rcases mem_insert.mp hz with rfl | hz
      · exact ⟨hMissV, hxMiss.1, hyMiss.1⟩
      · rw [mem_singleton.mp hz]
        exact ⟨hMissW, hxMiss.2, hyMiss.2⟩
    obtain ⟨J, hJ, hSize, hKeep, _, hWidth⟩ := swap_private_pair_append_independent
      hC hC6 hCL ha hxF hyF hxy hxyNot hT hDisj hxT hyT hMiss
    exact hNo9 J hJ (by omega) (by omega) hKeep
  have hM2 : M.card ≤ 2 := by
    by_contra! hLarge
    obtain ⟨S, hSM, hS3⟩ := exists_subset_card_eq (show 3 ≤ M.card by omega)
    have hS : G.IsNClique 3 S :=
      ⟨fun x hx y hy hxy => hMCl (hSM hx) (hSM hy) hxy, hS3⟩
    exact c.fourFree _ (hS.insert (a := a) fun x hx =>
      (fiber_contact (mem_filter.mp (hSM hx)).1).2.symm)
  have hSub : F ⊆ (F.filter (G.Adj v) ∪ F.filter (G.Adj w)) ∪ M := by
    intro x hx
    by_cases hvx : G.Adj v x
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx, hvx⟩))
    by_cases hwx : G.Adj w x
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx, hwx⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, hvx, hwx⟩)
  have hCard := (card_le_card hSub).trans (card_union_le _ _)
  have hTop := card_union_le (F.filter (G.Adj v)) (F.filter (G.Adj w))
  change F.card ≤ ordinaryContacts G F v + ordinaryContacts G F w + 2
  change _ ≤ ordinaryContacts G F v + ordinaryContacts G F w at hTop
  omega

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 12000 in
open Classical in
theorem Context.ten_six_spoke_geometry (c : Context G H)
    {u : Fin 67} (hu : u ∈ H) {C : Finset (Fin 67)} (hC : G.IsIndepSet C)
    (hC6 : C.card = 6) (hCL : C ⊆ lows H) (hOld : ∀ x ∈ C, Bare G u x)
    (hNo8 : ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card = 8 →
      J ⊆ lows H → 5 ≤ (C ∩ J).card → False)
    (hNo9 : ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card = 9 →
      (J ∩ H).card ≤ 2 → 5 ≤ (C ∩ J).card → False)
    (hNo10 : ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card = 10 → C ⊆ J → False) :
    let X := (H.erase u).filter (fun v => ordinaryContacts G C v ≠ 0)
    let W := H.erase u \ X
    (∀ x ∈ lows H \ C, 0 < ordinaryContacts G C x) ∧
      28 ≤ (oneContact G C (lows H \ C)).card ∧ X.card ≤ 2 ∧ 8 ≤ W.card ∧
      (∀ x ∈ X, ¬ G.Adj u x) ∧
      (∀ I ⊆ W, G.IsIndepSet I → I.card ≤ 3) ∧
      (∀ v ∈ W, ∀ w ∈ W, v ≠ w → ¬ G.Adj v w →
        16 ≤ ordinaryContacts G (lows H) v + ordinaryContacts G (lows H) w) := by
  let O := lows H \ C
  let U := O.filter fun v => ordinaryContacts G C v = 0
  let P := oneContact G C O
  let X := (H.erase u).filter fun v => ordinaryContacts G C v ≠ 0
  let W := H.erase u \ X
  have hErase : (H.erase u).card = 10 := by rw [card_erase_of_mem hu, c.eleven]
  have hXSub : X ⊆ H.erase u := filter_subset _ _
  have hUL : U ⊆ lows H := (filter_subset _ _).trans sdiff_subset
  have hUC : Disjoint U C := disjoint_left.mpr fun x hx hxC =>
    (mem_sdiff.mp (mem_filter.mp hx).1).2 hxC
  have hZero (x : Fin 67) (hx : ordinaryContacts G C x = 0) (a : Fin 67) (ha : a ∈ C) :
      ¬ G.Adj x a := by
    intro h
    have hPos : 0 < ordinaryContacts G C x := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, h⟩⟩
    omega
  have hMiss (x : Fin 67) (hx : x ∈ U) : ∀ a ∈ C, ¬ G.Adj x a :=
    hZero x (mem_filter.mp hx).2
  have hUCl : G.IsClique (U : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hNot
    let J := insert x (insert y C)
    have hyC : y ∉ C := fun h => disjoint_left.mp hUC hy h
    have hxIns : x ∉ insert y C := fun h =>
      (mem_insert.mp h).elim hxy (fun hxC => disjoint_left.mp hUC hx hxC)
    have hyInd : G.IsIndepSet (insert y C : Finset (Fin 67)) :=
      indep_insert_of_misses hC (hMiss y hy)
    have hJ : G.IsIndepSet J := indep_insert_of_misses hyInd (fun z hz => by
      rcases mem_insert.mp hz with rfl | hz
      · exact hNot
      · exact hMiss x hx z hz)
    have hJ8 : J.card = 8 := by rw [show J = insert x (insert y C) from rfl,
      card_insert_of_notMem hxIns, card_insert_of_notMem hyC, hC6]
    have hJL : J ⊆ lows H := insert_subset (hUL hx) (insert_subset (hUL hy) hCL)
    have hSub : C ⊆ C ∩ J := fun z hz =>
      mem_inter.mpr ⟨hz, mem_insert_of_mem (mem_insert_of_mem hz)⟩
    have hKeep := card_le_card hSub
    exact hNo8 J hJ hJ8 hJL (by omega)
  have hU3 : U.card ≤ 3 := by
    by_contra! hLarge
    obtain ⟨Q, hQU, hQ4⟩ := exists_subset_card_eq (show 4 ≤ U.card by omega)
    exact c.fourFree Q ⟨fun x hx y hy hxy => hUCl (hQU hx) (hQU hy) hxy, hQ4⟩
  have hPrivate30 : P.card ≤ 30 := by
    have hSum := sum_le_sum (s := C) fun a ha =>
      private_fiber_le_five_of_no_retained_low_eight c hC hC6 hCL hNo8 ha
    rw [sum_fiber_sizes, sum_const, smul_eq_mul, hC6] at hSum
    exact hSum
  have hCountO : O.card = 50 := by
    rw [show O = lows H \ C from rfl, card_sdiff_of_subset hCL, c.low_size, hC6]
  have hRows : 100 ≤ (∑ x ∈ O, ordinaryContacts G C x) + 2 * U.card + P.card := by
    have hAt (x : Fin 67) (_ : x ∈ O) :
        2 ≤ ordinaryContacts G C x + (if ordinaryContacts G C x = 0 then 2 else 0) +
          (if ordinaryContacts G C x = 1 then 1 else 0) := by
      split <;> split <;> omega
    have hSum := sum_le_sum hAt
    simp only [sum_const, smul_eq_mul, sum_add_distrib, ← sum_filter, mul_one] at hSum
    change O.card * 2 ≤ (∑ x ∈ O, ordinaryContacts G C x) + U.card * 2 + P.card at hSum
    omega
  have hXC : (∑ x ∈ O, ordinaryContacts G C x) ≤
      ∑ x ∈ C, ordinaryContacts G (lows H) x := by
    rw [sum_ordinary_contacts_comm O C]
    exact sum_le_sum fun x _ => card_le_card (filter_subset_filter _ sdiff_subset)
  have hBudget : (∑ x ∈ C, ordinaryContacts G (lows H) x) +
      (∑ v ∈ H.erase u, ordinaryContacts G C v) ≤ 72 := by
    rw [sum_ordinary_contacts_comm (H.erase u) C, ← sum_add_distrib]
    have hAt (x : Fin 67) (hx : x ∈ C) :
        ordinaryContacts G (lows H) x + ordinaryContacts G (H.erase u) x ≤ 12 := by
      have hPart := ordinary_degree_high_low_partition G H x
      have hDeg := c.degree x
      have hU : u ∈ H.filter (G.Adj x) := mem_filter.mpr ⟨hu, (hOld x hx).1.symm⟩
      have hEq : (H.erase u).filter (G.Adj x) = (H.filter (G.Adj x)).erase u := by
        ext v
        simp [and_assoc]
      have hCount : ordinaryContacts G (H.erase u) x = ordinaryContacts G H x - 1 := by
        change ((H.erase u).filter (G.Adj x)).card = (H.filter (G.Adj x)).card - 1
        rw [hEq, card_erase_of_mem hU]
      have hPos : 0 < ordinaryContacts G H x := card_pos.mpr ⟨u, hU⟩
      change ordinaryContacts G (lows H) x + ordinaryContacts G H x = G.degree x at hPart
      omega
    simpa [hC6] using sum_le_sum hAt
  have hXCap : X.card ≤ ∑ v ∈ H.erase u, ordinaryContacts G C v :=
    positive_contacts_card_le_sum C (H.erase u)
  have hUEmpty : U = ∅ := by
    by_contra hUEmpty
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hUEmpty
    let Q := O.filter fun z => ¬ G.Adj x z
    let T : Finset (Fin 67) := {x}
    have hT : G.IsIndepSet T := by
      intro v hv w hw hNe _
      exact hNe ((mem_singleton.mp hv).trans (mem_singleton.mp hw).symm)
    have hDisjT : Disjoint T C := disjoint_left.mpr fun v hv hvC =>
      disjoint_left.mp hUC (by rw [mem_singleton.mp hv]; exact hx) hvC
    have hMissing (a : Fin 67) (ha : a ∈ C) :
        G.IsClique (fiber G C Q a : Set (Fin 67)) := by
      intro y hy z hz hyz
      by_contra hNot
      obtain ⟨hyO, hxy⟩ := mem_filter.mp (mem_filter.mp hy).1
      obtain ⟨hzO, hxz⟩ := mem_filter.mp (mem_filter.mp hz).1
      have hyF : y ∈ fiber G C O a := mem_filter.mpr ⟨hyO, (mem_filter.mp hy).2⟩
      have hzF : z ∈ fiber G C O a := mem_filter.mpr ⟨hzO, (mem_filter.mp hz).2⟩
      have hyT : y ∉ T := by
        intro h
        rw [mem_singleton.mp h] at hyF
        exact hMiss x hx a ha (fiber_contact hyF).2
      have hzT : z ∉ T := by
        intro h
        rw [mem_singleton.mp h] at hzF
        exact hMiss x hx a ha (fiber_contact hzF).2
      have hMeet (v : Fin 67) (hv : v ∈ T) :
          (∀ w ∈ C, ¬ G.Adj v w) ∧ ¬ G.Adj v y ∧ ¬ G.Adj v z := by
        rw [mem_singleton.mp hv]
        exact ⟨hMiss x hx, hxy, hxz⟩
      obtain ⟨J, hJ, hJSize, hKeep, hJL, _⟩ := swap_private_pair_append_independent
        hC hC6 hCL ha hyF hzF hyz hNot hT hDisjT hyT hzT hMeet
      have hTL : T ⊆ lows H := singleton_subset_iff.mpr (hUL hx)
      exact hNo8 J hJ (by simpa [T] using hJSize)
        (hJL.trans (union_subset Subset.rfl hTL)) hKeep
    have hMissing12 : (oneContact G C Q).card ≤ 12 := by
      rw [← sum_fiber_sizes]
      simpa [hC6] using
        (sum_le_sum (s := C) fun a ha => fiber_card_le_two c.fourFree (hMissing a ha))
    have hEq : P.filter (fun z => ¬ G.Adj x z) = oneContact G C Q := by
      ext z
      simp only [P, Q, oneContact, mem_filter]
      tauto
    have hPart := card_filter_add_card_filter_not (s := P) (G.Adj x)
    rw [hEq] at hPart
    have hDisj : Disjoint (P.filter (G.Adj x)) (U.erase x) := disjoint_left.mpr fun z hz₁ hz₂ => by
      have hOne := (mem_filter.mp (mem_filter.mp hz₁).1).2
      have hZero := (mem_filter.mp (mem_of_mem_erase hz₂)).2
      omega
    have hSub : P.filter (G.Adj x) ∪ U.erase x ⊆ (lows H).filter (G.Adj x) := by
      intro z hz
      rcases mem_union.mp hz with hz | hz
      · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp hz).1).1).1,
          (mem_filter.mp hz).2⟩
      · exact mem_filter.mpr ⟨hUL (mem_of_mem_erase hz),
          hUCl hx (mem_of_mem_erase hz) (ne_of_mem_erase hz).symm⟩
    have hBound := card_le_card hSub
    rw [card_union_of_disjoint hDisj, card_erase_of_mem hx] at hBound
    change _ ≤ ordinaryContacts G (lows H) x at hBound
    have hPos : 0 < U.card := card_pos.mpr ⟨x, hx⟩
    have hDeg := c.degree x
    have hSum := ordinary_degree_high_low_partition G H x
    change ordinaryContacts G (lows H) x + ordinaryContacts G H x = G.degree x at hSum
    let Y := (H.erase u).filter (G.Adj x)
    have hYSub : Y ⊆ H.erase u := filter_subset _ _
    have hYCap : Y.card ≤ ordinaryContacts G H x :=
      card_le_card (filter_subset_filter _ (erase_subset _ _))
    let D := H.erase u \ (X ∪ Y)
    have hExceptions : (X ∪ Y).card ≤ 1 := by
      have hUnion := card_union_le X Y
      omega
    have hD9 : 9 ≤ D.card := by
      rw [show D = H.erase u \ (X ∪ Y) from rfl,
        card_sdiff_of_subset (union_subset hXSub hYSub), hErase]
      omega
    obtain ⟨R, hRD, hR, hR3⟩ : ∃ R ⊆ D, G.IsIndepSet R ∧ R.card = 3 := by
      by_contra hAbsent
      have hTri : (Gᶜ).CliqueFreeOn (D : Finset (Fin 67)) 3 := by
        intro R hSub hCl
        exact hAbsent ⟨R, coe_subset.mp hSub, by simpa only [isClique_compl] using hCl.1, hCl.2⟩
      have hSmall := card_le_eight_of_triangle_free_on (G := Gᶜ) ramseyThreeFourOnNine
        (by simpa using c.fourFree) hTri
      omega
    let B := insert x C
    have hB : G.IsIndepSet B := indep_insert_of_misses hC (hMiss x hx)
    have hBL : B ⊆ lows H := insert_subset (hUL hx) hCL
    have hRH : R ⊆ H := fun v hv => mem_of_mem_erase (mem_sdiff.mp (hRD hv)).1
    have hBR : Disjoint B R := disjoint_left.mpr fun v hvB hvR =>
      (mem_sdiff.mp (hBL hvB)).2 (hRH hvR)
    have hBetween (v : Fin 67) (hv : v ∈ B) (w : Fin 67) (hw : w ∈ R) :
        ¬ G.Adj v w := by
      intro hadj
      obtain ⟨hwH, hwMiss⟩ := mem_sdiff.mp (hRD hw)
      rcases mem_insert.mp hv with rfl | hvC
      · exact hwMiss (mem_union_right _ (mem_filter.mpr ⟨hwH, hadj⟩))
      · have hHit : 0 < ordinaryContacts G C w := card_pos.mpr ⟨v, mem_filter.mpr ⟨hvC, hadj.symm⟩⟩
        exact hwMiss (mem_union_left _ (mem_filter.mpr ⟨hwH, by omega⟩))
    have hInd := independent_union_of_no_edges hB hR hBetween
    have hSize : (B ∪ R).card = 10 := by
      rw [card_union_of_disjoint hBR, show B = insert x C from rfl,
        card_insert_of_notMem (fun h => disjoint_left.mp hUC hx h), hC6, hR3]
    exact hNo10 (B ∪ R) hInd hSize
      (fun v hv => mem_union_left _ (mem_insert_of_mem hv))
  have hU0 : U.card = 0 := by simp [hUEmpty]
  have hP28 : 28 ≤ P.card := by omega
  have hX2 : X.card ≤ 2 := by omega
  have hW8 : 8 ≤ W.card := by
    rw [show W = H.erase u \ X from rfl, card_sdiff_of_subset hXSub, hErase]
    omega
  have hWH : W ⊆ H := fun w hw => mem_of_mem_erase (mem_sdiff.mp hw).1
  have hWmiss (w : Fin 67) (hw : w ∈ W) : ∀ a ∈ C, ¬ G.Adj w a := by
    obtain ⟨hwH, hwX⟩ := mem_sdiff.mp hw
    have h0 : ordinaryContacts G C w = 0 := by
      by_contra h
      exact hwX (mem_filter.mpr ⟨hwH, h⟩)
    exact hZero w h0
  have hWInd (I : Finset (Fin 67)) (hIW : I ⊆ W) (hI : G.IsIndepSet I) : I.card ≤ 3 := by
    by_contra! hLarge
    obtain ⟨R, hRI, hR4⟩ := exists_subset_card_eq (show 4 ≤ I.card by omega)
    have hRW := hRI.trans hIW
    have hR := hI.mono (coe_subset.mpr hRI)
    have hCR : Disjoint C R := disjoint_left.mpr fun v hvC hvR =>
      (mem_sdiff.mp (hCL hvC)).2 (hWH (hRW hvR))
    have hInd : G.IsIndepSet (C ∪ R : Finset (Fin 67)) :=
      independent_union_of_no_edges hC hR (fun a ha v hv hadj => hWmiss v (hRW hv) a ha hadj.symm)
    have hSize : (C ∪ R).card = 10 := by rw [card_union_of_disjoint hCR, hC6, hR4]
    exact hNo10 (C ∪ R) hInd hSize subset_union_left
  have hXMiss (x : Fin 67) (hx : x ∈ X) : ¬ G.Adj u x := by
    intro hux
    have hPos : 0 < (C.filter (G.Adj x)).card := by
      change 0 < ordinaryContacts G C x
      have hNonzero := (mem_filter.mp hx).2
      omega
    obtain ⟨a, ha⟩ := card_pos.mp hPos
    obtain ⟨haC, hxa⟩ := mem_filter.mp ha
    exact (hOld a haC).2 ⟨x, hux.symm, hxa⟩
  have hFiberSum (v : Fin 67) :
      (∑ a ∈ C, ordinaryContacts G (fiber G C O a) v) ≤ ordinaryContacts G (lows H) v := by
    let O' := O.filter (G.Adj v)
    have hEq (a : Fin 67) (_ : a ∈ C) : ordinaryContacts G (fiber G C O a) v =
        (fiber G C O' a).card := by
      apply congrArg card
      ext x
      simp only [O', fiber, mem_filter]
      tauto
    rw [sum_congr rfl hEq, sum_fiber_sizes]
    exact card_le_card ((filter_subset _ _).trans (filter_subset_filter _ sdiff_subset))
  have hPairs (v : Fin 67) (hv : v ∈ W) (w : Fin 67) (hw : w ∈ W)
      (hvw : v ≠ w) (hNo : ¬ G.Adj v w) :
      16 ≤ ordinaryContacts G (lows H) v + ordinaryContacts G (lows H) w := by
    have hSum := sum_le_sum (s := C) fun a ha => six_spoke_fiber_pair_lower_bound c
      hC hC6 hCL hNo9 (hWH hv) (hWH hw) hvw hNo (hWmiss v hv) (hWmiss w hw) ha
    rw [sum_fiber_sizes, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, hC6] at hSum
    change P.card ≤ (∑ a ∈ C, ordinaryContacts G (fiber G C O a) v) +
      (∑ a ∈ C, ordinaryContacts G (fiber G C O a) w) + 12 at hSum
    have hvCap := hFiberSum v
    have hwCap := hFiberSum w
    omega
  refine ⟨?_, hP28, hX2, hW8, hXMiss, hWInd, hPairs⟩
  intro x hx
  by_contra! hNot
  have hxU : x ∈ U := mem_filter.mpr ⟨hx, by omega⟩
  simp [hUEmpty] at hxU

#print axioms Context.ten_six_spoke_geometry

end Erdos151.Order67.ElevenHighThirteen
