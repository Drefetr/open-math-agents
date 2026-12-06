import Order67TwelveHighTenSevenMultipleMate

/-! The mate of the unique seven-spoke high has low bare grade. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem ten_twelve_high_seven_spoke_mate_ordinary_cost
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H) (hv7 : spokes G H v = 7)
    (hvu : Bare G v u) :
    5 * (33 - G.degree u) + 3 * ordinaryContacts G H u ≤ 113 := by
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
  have hFSum : (oneContact G A O).card = (F u).card + ∑ a ∈ C, (F a).card := by
    rw [← sum_fiber_sizes G A O]
    change (∑ a ∈ insert u C, (F a).card) = _
    rw [sum_insert huC]
  let N := W.filter (G.Adj u)
  have hDisjoint : Disjoint P N := by
    apply Finset.disjoint_left.mpr
    intro z hzP hzN
    obtain ⟨a, ha, hza⟩ := mem_biUnion.mp hzP
    have hzO := (mem_inter.mp (mem_filter.mp hza).1).1
    have hPrivate := fiber_private hza (mem_sdiff.mp hzO).2
    have huNe : u ≠ a := fun h => huC (h.symm ▸ ha)
    exact hPrivate.2.2 u huA huNe (mem_filter.mp hzN).2.symm
  have hUnion := card_le_card (union_subset hPSub (filter_subset (G.Adj u) W))
  change (P ∪ N).card ≤ W.card at hUnion
  rw [card_union_of_disjoint hDisjoint, hW10] at hUnion
  have hHighEq : H.filter (G.Adj u) = insert v N := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzH, hEdge⟩ := mem_filter.mp hz
      by_cases heq : z = v
      · exact mem_insert.mpr (Or.inl heq)
      · have hzA : z ∉ A := by
          intro h
          rcases mem_insert.mp h with rfl | hzC
          · exact hEdge.ne rfl
          · exact ((mem_sdiff.mp (hCL hzC)).2 hzH).elim
        exact mem_insert_of_mem (mem_filter.mpr
          ⟨mem_erase.mpr ⟨heq, mem_sdiff.mpr ⟨hzH, hzA⟩⟩, hEdge⟩)
    · intro hz
      rcases mem_insert.mp hz with rfl | hzN
      · exact mem_filter.mpr ⟨hv, hvu.1.symm⟩
      · obtain ⟨hzW, hEdge⟩ := mem_filter.mp hzN
        exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_of_mem_erase hzW)).1, hEdge⟩
  have hvN : v ∉ N := fun h => (ne_of_mem_erase (mem_filter.mp h).1) rfl
  have hHigh : ordinaryContacts G H u = N.card + 1 := by
    change (H.filter (G.Adj u)).card = N.card + 1
    rw [hHighEq, card_insert_of_notMem hvN]
  have hUH : (∑ a ∈ C, (U a).card) + ordinaryContacts G H u ≤ 11 := by omega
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
  omega

open Classical in
theorem ten_six_spoke_grade_eight_low_neighbors_bare_of_grade_le_nine
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {u x : Fin 67} (hu8 : bareDegree G u = 8) (hu6 : spokes G H u = 6)
    (hxLow : x ∉ H) (hx : G.Adj u x) : Bare G u x := by
  by_contra hxExtra
  let A := univ.filter (Bare G u)
  let J := insert x A
  have hA8 : A.card = 8 := hu8
  have hEq : A \ H = (lows H).filter (Bare G u) := by ext w; simp [A, lows, and_comm]
  have hA6 : (A \ H).card = 6 := by rw [hEq]; exact hu6
  have hA2 : (A ∩ H).card = 2 := by
    have hPart := card_sdiff_add_card_inter A H
    omega
  have hxA : x ∉ A := fun h => hxExtra (mem_filter.mp h).2
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ u
  have hJ : G.IsIndepSet J := indep_insert_of_misses hA
    (fun w hw hEdge => (mem_filter.mp hw).2.2 ⟨x, hx.symm, hEdge⟩)
  have hJ9 : J.card = 9 := by
    change (insert x A).card = 9
    rw [card_insert_of_notMem hxA, hA8]
  have hSub : J ∩ H ⊆ A ∩ H := by
    intro w hw
    obtain ⟨hwJ, hwH⟩ := mem_inter.mp hw
    rcases mem_insert.mp hwJ with rfl | hwA
    · exact (hxLow hwH).elim
    · exact mem_inter.mpr ⟨hwA, hwH⟩
  have hKeep : A.card ≤ bareContacts G J u := card_le_card
    (show A ⊆ J.filter (Bare G u) from fun w hw =>
      mem_filter.mpr ⟨mem_insert_of_mem hw, (mem_filter.mp hw).2⟩)
  exact ten_no_nine_width_two_retaining_seven_of_grade_le_nine hG hNo14 hAlpha hLowGrade hGrade
    (u := u) hJ hJ9 ((card_le_card hSub).trans_eq hA2) (by omega)

open Classical in
private theorem ten_four_spoke_grade_eight_ordinary_low_cap_of_grade_le_nine
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {u : Fin 67} (hu8 : bareDegree G u = 8) (hu4 : 4 ≤ spokes G H u) :
    ordinaryContacts G (lows H) u ≤ spokes G H u + 2 := by
  let A := univ.filter (Bare G u)
  let N := (lows H).filter (G.Adj u)
  let E := N.filter (fun w => ¬ Bare G u w)
  have hA8 : A.card = 8 := hu8
  have hEq : A \ H = (lows H).filter (Bare G u) := by ext w; simp [A, lows, and_comm]
  have hPart := card_sdiff_add_card_inter A H
  rw [hEq] at hPart
  change spokes G H u + (A ∩ H).card = A.card at hPart
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ u
  have hExtra {w : Fin 67} (hw : w ∈ E) : G.Adj u w ∧ ¬ Bare G u w ∧ w ∉ H := by
    obtain ⟨hwN, hwNot⟩ := mem_filter.mp hw
    obtain ⟨hwL, hwAdj⟩ := mem_filter.mp hwN
    exact ⟨hwAdj, hwNot, (mem_sdiff.mp hwL).2⟩
  have hMiss {w : Fin 67} (hw : w ∈ E) {z : Fin 67} (hz : z ∈ A) : ¬ G.Adj w z :=
    fun hEdge => (mem_filter.mp hz).2.2 ⟨w, (hExtra hw).1.symm, hEdge⟩
  have hEClique : G.IsClique (E : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hNot
    let I := insert x (insert y A)
    have hI : G.IsIndepSet I := indep_insert_of_misses
      (indep_insert_of_misses hA (fun _ hw => hMiss hy hw)) (by
        intro w hw
        rcases mem_insert.mp hw with rfl | hwA
        · exact hNot
        · exact hMiss hx hwA)
    have hxA : x ∉ A := fun h => (hExtra hx).2.1 (mem_filter.mp h).2
    have hyA : y ∉ A := fun h => (hExtra hy).2.1 (mem_filter.mp h).2
    have hxOut : x ∉ insert y A := fun h => (mem_insert.mp h).elim hxy hxA
    have hI10 : I.card = 10 := by
      change (insert x (insert y A)).card = 10
      rw [card_insert_of_notMem hxOut, card_insert_of_notMem hyA, hA8]
    have hSub : I ∩ H ⊆ A ∩ H := by
      intro w hw
      obtain ⟨hwI, hwH⟩ := mem_inter.mp hw
      rcases mem_insert.mp hwI with rfl | hwI
      · exact ((hExtra hx).2.2 hwH).elim
      rcases mem_insert.mp hwI with rfl | hwA
      · exact ((hExtra hy).2.2 hwH).elim
      · exact mem_inter.mpr ⟨hwA, hwH⟩
    have hWidth := card_le_card hSub
    have hKeep : A.card ≤ bareContacts G I u := card_le_card
      (show A ⊆ I.filter (Bare G u) from fun w hw =>
        mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hw), (mem_filter.mp hw).2⟩)
    exact ten_no_width_four_retaining_six_of_grade_le_nine hG hNo14 hAlpha hLowGrade
      hGrade (u := u) hI hI10 (by omega) (by omega)
  have hE2 : E.card ≤ 2 := by
    by_contra! hMany
    obtain ⟨T, hTE, hT3⟩ := exists_subset_card_eq (show 3 ≤ E.card by omega)
    have hTC : G.IsNClique 3 T := ⟨hEClique.subset (coe_subset.mpr hTE), hT3⟩
    exact hG _ (hTC.insert (a := u) fun w hw => (hExtra (hTE hw)).1)
  have hBare : N.filter (Bare G u) = (lows H).filter (Bare G u) := by
    ext w
    simp only [N, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2⟩⟩
  have hTally := card_filter_add_card_filter_not (s := N) (Bare G u)
  rw [hBare] at hTally
  change spokes G H u + E.card = ordinaryContacts G (lows H) u at hTally
  omega

open Classical in
theorem ten_twelve_high_sole_seven_spoke_mate_grade_le_seven
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H) (hv7 : spokes G H v = 7)
    (hUnique : ∀ w ∈ H, spokes G H w = 7 → w = v) (hvu : Bare G v u) :
    bareDegree G u ≤ 7 := by
  by_contra! hLarge
  have hUGrade := hGrade u hu
  have huNotNine : bareDegree G u ≠ 9 := fun h =>
    ten_twelve_high_seven_spoke_no_grade_nine_mate hG hNo14 hAlpha hLowGrade
      hH hSpokes hGrade hv hu hv7 hvu h
  have hu8 : bareDegree G u = 8 := by omega
  have huHighSpoke := hSpokes u hu
  have huNotSeven : spokes G H u ≠ 7 := fun hu7 => hvu.1.ne (hUnique u hu hu7).symm
  have hu6 : spokes G H u ≤ 6 := by omega
  have hWeighted := ten_twelve_high_seven_spoke_mate_ordinary_cost
    hG hNo14 hAlpha hLowGrade hH hSpokes hGrade hv hu hv7 hvu
  have hOrd : G.degree u ≤ 13 := by
    simpa using hNo14 (G.neighborFinset u)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG u)
  have hTogether := ordinary_degree_high_low_partition G H u
  change ordinaryContacts G (lows H) u + ordinaryContacts G H u = G.degree u at hTogether
  have hHigh : ordinaryContacts G H u ≤ 4 := by omega
  have hLow : 9 ≤ ordinaryContacts G (lows H) u := by omega
  have hBare : bareContacts G H u ≤ ordinaryContacts G H u := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
  have hSplit := bareContacts_partition (G := G) (I := univ) (H := H) u
  rw [univ_inter] at hSplit
  change spokes G H u + bareContacts G H u = bareDegree G u at hSplit
  have hu4 : 4 ≤ spokes G H u := by omega
  have hLowCap := ten_four_spoke_grade_eight_ordinary_low_cap_of_grade_le_nine
    hG hNo14 hAlpha hLowGrade hGrade hu8 hu4
  omega

#print axioms ten_twelve_high_seven_spoke_mate_ordinary_cost
#print axioms ten_six_spoke_grade_eight_low_neighbors_bare_of_grade_le_nine
#print axioms ten_twelve_high_sole_seven_spoke_mate_grade_le_seven

end
end Erdos151.Order67.ElevenHighThirteen
