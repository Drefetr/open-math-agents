import Order67TwelveHighTenSevenGeometry
import Order67ElevenHighTenSevenNeighbor

/-! The weighted private budget when grade ten is absent from the seven-spoke branch. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem ten_no_width_four_retaining_six_of_grade_le_nine
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (hKeep : 6 ≤ bareContacts G I u) : False := by
  have huI : u ∉ I := by
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (I.filter (Bare G u)).card by
      change 0 < bareContacts G I u
      omega)
    obtain ⟨hwI, huw⟩ := mem_filter.mp hw
    exact fun hu => hI hu hwI huw.1.ne huw.1
  have hFloor := ten_centered_bare_sum_lower hG hNo14 hAlpha hI hI10 huI hKeep
  have hCap := independent_bare_sum_high_low_cap (I := I) (r := 9) hLowGrade
    (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem ten_no_nine_width_two_retaining_seven_of_grade_le_nine
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9) {J : Finset (Fin 67)} {u : Fin 67}
    (hJ : G.IsIndepSet J) (hJ9 : J.card = 9)
    (hWidth : (J ∩ H).card ≤ 2) (hKeep : 7 ≤ bareContacts G J u) : False := by
  let C := J.filter (Bare G u)
  have hC7 : 7 ≤ C.card := hKeep
  have huJ : u ∉ J := by
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < C.card by omega)
    obtain ⟨hwJ, huw⟩ := mem_filter.mp hw
    exact fun hu => hJ hu hwJ huw.1.ne huw.1
  have hNoLocal : ¬ OrdinaryLocal G J := by
    intro hLocal
    have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLocal hJ9
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ v ∈ J, bareDegree G v) = effective G J + _ at hRaw
    have hCap := independent_bare_sum_high_low_cap (I := J) (r := 9) hLowGrade
      (fun v hv => hGrade v (mem_inter.mp hv).2)
    have hPart := card_sdiff_add_card_inter J H
    have hExcess := single_le_sum (s := univ \ J) (f := fun v => bareContacts G J v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huJ⟩)
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ hNoLocal
  have hI10 : I.card = 10 := by rw [hStep.size, hJ9]
  have hIWidth := step_high_bound (H := H) hStep
  have hLost : (C \ I).card ≤ 1 :=
    (card_le_card (sdiff_subset_sdiff_left I (filter_subset (Bare G u) J))).trans hStep.lost
  have hCut := card_sdiff_add_card_inter C I
  have hSub : C ∩ I ⊆ I.filter (Bare G u) := fun v hv =>
    mem_filter.mpr ⟨(mem_inter.mp hv).2, (mem_filter.mp (mem_inter.mp hv).1).2⟩
  have hKeepI : (C ∩ I).card ≤ bareContacts G I u := card_le_card hSub
  exact ten_no_width_four_retaining_six_of_grade_le_nine hG hNo14 hAlpha hLowGrade hGrade
    hI hI10 (by omega) (by omega : 6 ≤ bareContacts G I u)

open Classical in
theorem ten_grade_nine_ordinary_degree_le_eleven
    (hG : G.CliqueFree 4) (hAlpha : G.indepNum = 10)
    {u : Fin 67} (hu9 : bareDegree G u = 9) : G.degree u ≤ 11 := by
  let B := univ.filter (Bare G u)
  let N := G.neighborFinset u
  let E := N \ B
  have hB9 : B.card = 9 := hu9
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hBN : B ⊆ N := fun v hv => (G.mem_neighborFinset u v).mpr (mem_filter.mp hv).2.1
  have hAdj (v : Fin 67) (hv : v ∈ E) : G.Adj u v :=
    (G.mem_neighborFinset u v).mp (mem_sdiff.mp hv).1
  have hMiss (v : Fin 67) (hv : v ∈ E) (w : Fin 67) (hw : w ∈ B) : ¬ G.Adj v w :=
    fun h => (mem_filter.mp hw).2.2 ⟨v, (hAdj v hv).symm, h⟩
  have hClique : G.IsClique (E : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hNonedge
    have hY := indep_insert_of_misses hB (hMiss y hy)
    have hI : G.IsIndepSet (insert x (insert y B) : Finset (Fin 67)) :=
      indep_insert_of_misses hY (by
        intro w hw
        rcases mem_insert.mp hw with rfl | hwB
        · exact hNonedge
        · exact hMiss x hx w hwB)
    have hxOut : x ∉ insert y B := fun h => (mem_insert.mp h).elim hxy (mem_sdiff.mp hx).2
    have hCap := hI.card_le_indepNum
    rw [card_insert_of_notMem hxOut, card_insert_of_notMem (mem_sdiff.mp hy).2, hB9, hAlpha] at hCap
    omega
  have hE2 : E.card ≤ 2 := by
    by_contra! hMany
    obtain ⟨T, hTE, hT3⟩ := exists_subset_card_eq (show 3 ≤ E.card by omega)
    have hTri : G.IsNClique 3 T := ⟨hClique.subset (coe_subset.mpr hTE), hT3⟩
    exact hG _ (hTri.insert (a := u) (fun v hv => hAdj v (hTE hv)))
  have hPart := card_sdiff_add_card_eq_card hBN
  change E.card + B.card = N.card at hPart
  rw [hB9, show N.card = G.degree u from G.card_neighborFinset_eq_degree u] at hPart
  omega

open Classical in
theorem ten_twelve_high_seven_spoke_mate_grade_le_seven_of_degree_le_eleven
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H) (hv7 : spokes G H v = 7)
    (hvu : Bare G v u) (huOrd : G.degree u ≤ 11) : bareDegree G u ≤ 7 := by
  let C := (lows H).filter (Bare G v)
  let A := insert u C
  have hC7 : C.card = 7 := hv7
  have hCL : C ⊆ lows H := filter_subset _ _
  have huC : u ∉ C := fun hx => (mem_sdiff.mp (hCL hx)).2 hu
  have hA8 : A.card = 8 := by
    change (insert u C).card = 8
    rw [card_insert_of_notMem huC, hC7]
  have huA : u ∈ A := mem_insert_self _ _
  have hOld (x : Fin 67) (hx : x ∈ A) : Bare G v x := by
    rcases mem_insert.mp hx with rfl | hxC
    · exact hvu
    · exact (mem_filter.mp hxC).2
  have hvA : v ∉ A := fun h => (hOld v h).1.ne rfl
  have hASub : A ⊆ univ.filter (Bare G v) :=
    fun x hx => mem_filter.mpr ⟨mem_univ x, hOld x hx⟩
  have hV8 : bareDegree G v = 8 := by
    have hCap := ten_seven_spoke_grade_le_eight_of_twelve_highs hG hNo14 hAlpha hLowGrade hH hv hv7
    have hCount : A.card ≤ bareDegree G v := card_le_card hASub
    omega
  have hAEq : A = univ.filter (Bare G v) := by
    apply eq_of_subset_of_card_le hASub
    change bareDegree G v ≤ A.card
    omega
  have hAH : A ∩ H ⊆ {u} := by
    intro z hz
    obtain ⟨hzA, hzH⟩ := mem_inter.mp hz
    rcases mem_insert.mp hzA with rfl | hzC
    · exact mem_singleton_self _
    · exact ((mem_sdiff.mp (hCL hzC)).2 hzH).elim
  have hA : G.IsIndepSet A := (bareNeighbors_independent G univ v).mono (coe_subset.mpr hASub)
  have hDom : ∀ z ∉ A, ∃ a ∈ A, G.Adj z a := by
    rw [hAEq]
    exact ten_seven_spoke_bare_neighborhood_dominates hG hNo14 hAlpha hLowGrade hH
      hSpokes hv hV8 hv7
  have hPair (a : Fin 67) (ha : a ∈ A) (x y : Fin 67)
      (hx : OrdinaryPrivateAt G A a x) (hy : OrdinaryPrivateAt G A a y)
      (hxy : x ≠ y) (hCase : a = u ∨ x ∉ H) : G.Adj x y := by
    by_contra hMiss
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hSize⟩ := swap_two hA ha hx hy hxy hMiss
    change G.IsIndepSet J at hJ
    change J.card = A.card + 1 at hSize
    have hJ9 : J.card = 9 := by omega
    have hWidth : (J ∩ H).card ≤ 2 := by
      rcases hCase with rfl | hxLow
      · have hSub : J ∩ H ⊆ {x, y} := by
          intro z hz
          obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
          rcases mem_insert.mp hzJ with rfl | hzJ
          · exact mem_insert_self _ _
          rcases mem_insert.mp hzJ with rfl | hzA
          · exact mem_insert_of_mem (mem_singleton_self _)
          · have hzU := mem_singleton.mp
              (hAH (mem_inter.mpr ⟨mem_of_mem_erase hzA, hzH⟩))
            exact (ne_of_mem_erase hzA hzU).elim
        simpa [hxy] using card_le_card hSub
      · have hSub : J ∩ H ⊆ insert y ({u} : Finset (Fin 67)) := by
          intro z hz
          obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
          rcases mem_insert.mp hzJ with rfl | hzJ
          · exact (hxLow hzH).elim
          rcases mem_insert.mp hzJ with rfl | hzA
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (hAH (mem_inter.mpr ⟨mem_of_mem_erase hzA, hzH⟩))
        have hCard := (card_le_card hSub).trans (card_insert_le y ({u} : Finset (Fin 67)))
        simpa using hCard
    have hKeep : (A.erase a).card ≤ bareContacts G J v := by
      apply card_le_card
      intro z hz
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hz), hOld z (mem_of_mem_erase hz)⟩
    rw [card_erase_of_mem ha, hA8] at hKeep
    exact ten_no_nine_width_two_retaining_seven_of_grade_le_nine hG hNo14 hAlpha
      hLowGrade hGrade (u := v) hJ hJ9 hWidth (by omega)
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
      Finset.disjoint_left.mpr fun x hx hxT => (hPriv x hxT).1 (mem_of_mem_erase hx)
    have hI10 : I.card = 10 := by
      change (A.erase a ∪ T).card = 10
      rw [card_union_of_disjoint hDis, card_erase_of_mem ha, hA8, hT3]
    have hSub : I ∩ H ⊆ insert u T := by
      intro z hz
      obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
      rcases mem_union.mp hzI with hzA | hzT
      · have hzU := mem_singleton.mp (hAH (mem_inter.mpr ⟨mem_of_mem_erase hzA, hzH⟩))
        rw [hzU]
        exact mem_insert_self _ _
      · exact mem_insert_of_mem hzT
    have hWidth : (I ∩ H).card ≤ 4 := by
      have hCap := (card_le_card hSub).trans (card_insert_le u T)
      omega
    have hKeep : (A.erase a).card ≤ bareContacts G I v := by
      apply card_le_card
      intro z hz
      exact mem_filter.mpr ⟨mem_union_left _ hz, hOld z (mem_of_mem_erase hz)⟩
    rw [card_erase_of_mem ha, hA8] at hKeep
    exact ten_no_width_four_retaining_six_of_grade_le_nine hG hNo14 hAlpha hLowGrade
      hGrade (u := v) hI hI10 hWidth (by omega)

  let O := univ \ A
  let F (a : Fin 67) := fiber G A O a
  let L (a : Fin 67) := fiber G A (O \ H) a
  let U (a : Fin 67) := fiber G A (O ∩ H) a
  have hFPart (a : Fin 67) : (F a).card = (L a).card + (U a).card := by
    have hLEq : L a = (F a).filter (· ∉ H) := by
      ext z
      simp only [L, F, fiber, mem_filter, mem_sdiff]
      tauto
    have hUEq : U a = (F a).filter (· ∈ H) := by
      ext z
      simp only [U, F, fiber, mem_filter, mem_inter]
      tauto
    have h := card_filter_add_card_filter_not (s := F a) (fun z => z ∈ H)
    rw [← hUEq, ← hLEq] at h
    omega
  have hFPrivate {a z : Fin 67} (hz : z ∈ F a) : OrdinaryPrivateAt G A a z :=
    fiber_private hz (mem_sdiff.mp (mem_filter.mp hz).1).2
  have huCap : (F u).card ≤ 2 := by
    apply fiber_card_le_two hG
    intro x hx y hy hxy
    exact hPair u huA x y (hFPrivate hx) (hFPrivate hy) hxy (Or.inl rfl)
  have hWeight (a : Fin 67) (ha : a ∈ C) : 5 * (F a).card ≤ 10 + 3 * (U a).card := by
    rw [hFPart]
    exact ordinary_private_fiber_weight_bound hG
      (fun a ha x y hx hy hxL hxy => hPair a ha x y hx hy hxy (Or.inr hxL)) hNoTriple
      (mem_insert_of_mem ha)
  have hWeights := sum_le_sum (s := C) hWeight
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hC7] at hWeights
  let W := (H \ A).erase v
  have hW10 : W.card = 10 := by
    have hAHCard : (A ∩ H).card = 1 := by
      have hLow : A ∩ H = {u} :=
        Subset.antisymm hAH (singleton_subset_iff.mpr (mem_inter.mpr ⟨huA, hu⟩))
      rw [hLow, card_singleton]
    have hPart := card_sdiff_add_card_inter H A
    rw [inter_comm H A, hAHCard, hH] at hPart
    change ((H \ A).erase v).card = 10
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hv, hvA⟩)]
    omega
  let P := C.biUnion U
  have hDis (a : Fin 67) (_ : a ∈ C) (b : Fin 67) (_ : b ∈ C) (hNe : a ≠ b) :
      Disjoint (U a) (U b) := by
    apply Finset.disjoint_left.mpr
    intro z hza hzb
    exact hNe (singleton_inj.mp ((mem_filter.mp hza).2.symm.trans (mem_filter.mp hzb).2))
  have hPSub : P ⊆ W := by
    intro z hz
    obtain ⟨a, ha, hza⟩ := mem_biUnion.mp hz
    obtain ⟨hzO, hzH⟩ := mem_inter.mp (mem_filter.mp hza).1
    have hPriv := fiber_private hza (mem_sdiff.mp hzO).2
    have huNe : u ≠ a := fun h => huC (h.symm ▸ ha)
    have hzNe : z ≠ v := fun h => hPriv.2.2 u huA huNe (h.symm ▸ hvu.1)
    exact mem_erase.mpr ⟨hzNe, mem_sdiff.mpr ⟨hzH, (mem_sdiff.mp hzO).2⟩⟩
  have hPCount : (∑ a ∈ C, (U a).card) = P.card := (card_biUnion hDis).symm
  have hUSum : (∑ a ∈ C, (U a).card) ≤ 10 := hPCount.le.trans ((card_le_card hPSub).trans_eq hW10)
  have hFSum : (oneContact G A O).card = (F u).card + ∑ a ∈ C, (F a).card := by
    rw [← sum_fiber_sizes G A O]
    change (∑ a ∈ insert u C, (F a).card) = _
    rw [sum_insert huC]
  have hDegreeCap (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hDegree := sum_le_sum (s := C) (fun x _ => hDegreeCap x)
  simp only [sum_const, smul_eq_mul, hC7] at hDegree
  have hAdegree : (∑ x ∈ A, G.degree x) ≤ 91 + G.degree u := by
    change (∑ x ∈ insert u C, G.degree x) ≤ 91 + G.degree u
    rw [sum_insert huC]
    omega
  have hLedger := ordinary_private_card_add_degree_sum hA hDom
  change (∑ x ∈ A, G.degree x) + (oneContact G A O).card =
    2 * (67 - A.card) + ∑ x ∈ O, ((A.filter (G.Adj x)).card - 2) at hLedger
  have hCharge := single_le_sum (s := O) (f := fun x => (A.filter (G.Adj x)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvA⟩)
  rw [filter_eq_self.mpr (fun x hx => (hOld x hx).1), hA8] at hCharge
  have hPEq : P = W := by
    apply eq_of_subset_of_card_le hPSub
    omega
  have hOnly (w : Fin 67) (hw : w ∈ H) (hEdge : G.Adj w u) : w = v := by
    by_contra hNe
    have hwA : w ∉ A := by
      intro hm
      exact hEdge.ne (mem_singleton.mp (hAH (mem_inter.mpr ⟨hm, hw⟩)))
    have hwW : w ∈ W := mem_erase.mpr ⟨hNe, mem_sdiff.mpr ⟨hw, hwA⟩⟩
    have hwP : w ∈ P := hPEq.symm ▸ hwW
    obtain ⟨a, ha, hwa⟩ := mem_biUnion.mp hwP
    have hwOut := (mem_sdiff.mp (mem_inter.mp (mem_filter.mp hwa).1).1).2
    have huNe : u ≠ a := fun h => huC (h.symm ▸ ha)
    exact (fiber_private hwa hwOut).2.2 u huA huNe hEdge
  have hHighCap : bareContacts G H u ≤ 1 := by
    have hSub : H.filter (Bare G u) ⊆ {v} := fun w hw =>
      mem_singleton.mpr (hOnly w (mem_filter.mp hw).1 (mem_filter.mp hw).2.1.symm)
    change (H.filter (Bare G u)).card ≤ 1
    simpa using card_le_card hSub
  by_contra! hLarge
  have hSplit := bareContacts_partition (G := G) (I := univ) (H := H) u
  rw [univ_inter] at hSplit
  change spokes G H u + bareContacts G H u = bareDegree G u at hSplit
  have hU7 : spokes G H u = 7 := by have := hSpokes u hu; omega
  have hU8 : bareDegree G u = 8 := by omega
  have hPure (w : Fin 67) (hw : G.Adj u w) : Bare G u w :=
    ten_seven_spoke_grade_eight_neighbors_bare hG hNo14 hAlpha hLowGrade hH hSpokes hu hU8 hU7 hw
  have hUOrd : G.degree u = 8 := by
    rw [← G.card_neighborFinset_eq_degree, ← hU8]
    apply congrArg card
    ext w
    simp only [mem_neighborFinset, mem_filter, mem_univ, true_and]
    exact ⟨hPure w, And.left⟩
  omega

open Classical in
theorem ten_twelve_high_seven_spoke_no_grade_nine_mate
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H) (hv7 : spokes G H v = 7)
    (hvu : Bare G v u) (hu9 : bareDegree G u = 9) : False := by
  have huOrd := ten_grade_nine_ordinary_degree_le_eleven hG hAlpha hu9
  have hCap := ten_twelve_high_seven_spoke_mate_grade_le_seven_of_degree_le_eleven
    hG hNo14 hAlpha hLowGrade hH hSpokes hGrade hv hu hv7 hvu huOrd
  omega

open Classical in
theorem ten_twelve_high_no_bare_pair_of_seven_spoke_highs
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H) (hv7 : spokes G H v = 7)
    (hu7 : spokes G H u = 7) : ¬ Bare G v u := by
  intro hvu
  have huv : Bare G u v :=
    ⟨hvu.1.symm, fun ⟨w, hwu, hwv⟩ => hvu.2 ⟨w, hwv, hwu⟩⟩
  have hHigh : 0 < bareContacts G H u := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, huv⟩⟩
  have hSplit := bareContacts_partition (G := G) (I := univ) (H := H) u
  rw [univ_inter] at hSplit
  change spokes G H u + bareContacts G H u = bareDegree G u at hSplit
  have huCap := ten_seven_spoke_grade_le_eight_of_twelve_highs hG hNo14 hAlpha hLowGrade hH hu hu7
  have hu8 : bareDegree G u = 8 := by omega
  have hPure (w : Fin 67) (hw : G.Adj u w) : Bare G u w :=
    ten_seven_spoke_grade_eight_neighbors_bare hG hNo14 hAlpha hLowGrade hH
      hSpokes hu hu8 hu7 hw
  have hOrd : G.degree u ≤ 11 := by
    have hEq : G.degree u = 8 := by
      rw [← G.card_neighborFinset_eq_degree, ← hu8]
      apply congrArg card
      ext w
      simp only [mem_neighborFinset, mem_filter, mem_univ, true_and]
      exact ⟨hPure w, And.left⟩
    omega
  have hCap := ten_twelve_high_seven_spoke_mate_grade_le_seven_of_degree_le_eleven
    hG hNo14 hAlpha hLowGrade hH hSpokes hGrade hv hu hv7 hvu hOrd
  omega

#print axioms ten_twelve_high_seven_spoke_mate_grade_le_seven_of_degree_le_eleven
#print axioms ten_twelve_high_seven_spoke_no_grade_nine_mate
#print axioms ten_twelve_high_no_bare_pair_of_seven_spoke_highs

end
end Erdos151.Order67.ElevenHighThirteen
