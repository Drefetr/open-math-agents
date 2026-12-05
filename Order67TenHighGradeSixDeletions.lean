import Order67TenHighGradeSevenCenters

/-! Deletion obstructions at ordinary independence nine when all grades are six. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.nine_width_at_least_seven_of_grade_six (c : Context G H)
    (hAlpha : G.indepNum = 9) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 6)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9) :
    7 ≤ (I ∩ H).card := by
  have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)) hI9
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I)
    (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
private theorem inserted_high_width_le {I : Finset (Fin 67)} (v : Fin 67) :
    (insert v I ∩ H).card ≤ (I ∩ H).card + 1 := by
  have hSub : insert v I ∩ H ⊆ insert v (I ∩ H) := by
    intro x hx
    obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
    rcases mem_insert.mp hxI with rfl | hxI
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hxI, hxH⟩)
  exact (card_le_card hSub).trans (card_insert_le _ _)

open Classical in
private theorem ordinary_contact_zero_misses {I : Finset (Fin 67)} {v : Fin 67}
    (hZero : ordinaryContacts G I v = 0) : ∀ x ∈ I, ¬ G.Adj v x := by
  intro x hx hEdge
  have hPos : 0 < ordinaryContacts G I v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hEdge⟩⟩
  omega

open Classical in
private theorem Context.high_meets_narrow_eight_of_grade_six (c : Context G H)
    (hAlpha : G.indepNum = 9) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 6)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI8 : I.card = 8)
    (hWidth : (I ∩ H).card ≤ 5) {v : Fin 67} (hv : v ∉ I) :
    0 < ordinaryContacts G I v := by
  by_contra! hZero
  have hP := indep_insert_of_misses hI (ordinary_contact_zero_misses (by omega : ordinaryContacts G I v = 0))
  have hP9 : (insert v I).card = 9 := by rw [card_insert_of_notMem hv, hI8]
  have hMin := c.nine_width_at_least_seven_of_grade_six hAlpha hGrade hP hP9
  have hMax := inserted_high_width_le (H := H) (I := I) v
  omega

open Classical in
private theorem Context.marked_eight_meets_second_high_of_grade_six (c : Context G H)
    (hAlpha : G.indepNum = 9) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 6)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI8 : I.card = 8)
    (hWidth : (I ∩ H).card ≤ 7)
    {u v : Fin 67} (hu : u ∉ I) (hv : v ∉ I) (huv : u ≠ v)
    (hKeep : 4 ≤ bareContacts G I u) : 0 < ordinaryContacts G I v := by
  by_contra! hZero
  let P := insert v I
  have hP : G.IsIndepSet P :=
    indep_insert_of_misses hI (ordinary_contact_zero_misses (by omega : ordinaryContacts G I v = 0))
  have hP9 : P.card = 9 := by simp [P, hv, hI8]
  have hPWidth := inserted_high_width_le (H := H) (I := I) v
  have hMeet := bareContacts_mono_of_subset (G := G) (subset_insert v I) u
  have huP : u ∉ P := by simp [P, huv, hu]
  have hCharge := single_le_sum (s := univ \ P) (f := fun x => bareContacts G P x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huP⟩)
  have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hP
    (ordinary_local_of_maximum_independent hP (hP9.trans hAlpha.symm)) hP9
  have hRaw := bareDegree_sum_eq_effective_add_excess hP
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := P)
    (fun x hx => hGrade x (mem_inter.mp hx).2)
  have hPart := card_sdiff_add_card_inter P H
  change (P ∩ H).card ≤ (I ∩ H).card + 1 at hPWidth
  change bareContacts G I u ≤ bareContacts G P u at hMeet
  omega

open Classical in
theorem Context.six_grade_pair_delete_near_eight_impossible (c : Context G H)
    (hAlpha : G.indepNum = 9) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 6)
    {u v : Fin 67} (huv : u ≠ v)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ8 : J.card = 8)
    (hJK : J ⊆ univ \ {u, v}) (hMax : ∀ I ⊆ univ \ {u, v}, G.IsIndepSet I → I.card ≤ 8)
    (hWidth : (J ∩ H).card ≤ 6) (hKeep : 5 ≤ bareContacts G J u) : False := by
  let K : Finset (Fin 67) := univ \ {u, v}
  let W : Finset (Fin 67) := {v}
  have hU (I : Finset (Fin 67)) (hIK : I ⊆ K) : u ∉ I := fun h =>
    (mem_sdiff.mp (hIK h)).2 (mem_insert_self _ _)
  have hV (I : Finset (Fin 67)) (hIK : I ⊆ K) : v ∉ I := fun h =>
    (mem_sdiff.mp (hIK h)).2 (mem_insert_of_mem (mem_singleton_self _))
  have hMeet : 0 < ordinaryContacts G J v :=
    c.marked_eight_meets_second_high_of_grade_six hAlpha hGrade hJ hJ8 (by omega)
      (hU J hJK) (hV J hJK) huv (by omega)
  have hProtected : 5 ≤ ordinaryContacts G J u := by
    have hCmp : bareContacts G J u ≤ ordinaryContacts G J u := by
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
    omega
  have hCross (a : Fin 67) (ha : a ∈ J) (x : Fin 67) (hx : x ∈ fiber G J (K \ J) a)
      (y : Fin 67) (hy : y ∈ fiber G J W a) : G.Adj x y := by
    have hyEq : y = v := mem_singleton.mp (mem_filter.mp hy).1
    subst y
    let I := insert x (J.erase a)
    obtain ⟨hxK, hxJ⟩ := mem_sdiff.mp (mem_filter.mp hx).1
    obtain ⟨hI, hI8⟩ := swap_one hJ ha (fiber_private hx hxJ)
    have hIK : I ⊆ K := insert_subset hxK ((erase_subset _ _).trans hJK)
    have hBelow := inserted_high_width_le (H := H) (I := J.erase a) x
    have hErase : ((J.erase a) ∩ H).card ≤ (J ∩ H).card :=
      card_le_card (inter_subset_inter (erase_subset _ _) (Subset.refl H))
    have hBare : 4 ≤ bareContacts G I u := by
      have hSub : J.filter (Bare G u) ⊆ insert a (I.filter (Bare G u)) := by
        intro z hz
        obtain ⟨hzJ, huz⟩ := mem_filter.mp hz
        by_cases hza : z = a
        · exact mem_insert.mpr (Or.inl hza)
        · exact mem_insert_of_mem
            (mem_filter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hza, hzJ⟩), huz⟩)
      have hCount := (card_le_card hSub).trans (card_insert_le a (I.filter (Bare G u)))
      change bareContacts G J u ≤ bareContacts G I u + 1 at hCount
      omega
    have hIWidth : (I ∩ H).card ≤ 7 := by change (I ∩ H).card ≤ _ at hBelow; omega
    obtain ⟨z, hz⟩ := card_pos.mp
      (c.marked_eight_meets_second_high_of_grade_six hAlpha hGrade hI (hI8.trans hJ8)
        hIWidth (hU I hIK) (hV I hIK) huv hBare)
    obtain ⟨hzI, hvz⟩ := mem_filter.mp hz
    rcases mem_insert.mp hzI with rfl | hzJ
    · exact hvz.symm
    · exact ((fiber_private hy (hV J hJK)).2.2 z (mem_of_mem_erase hzJ)
        (ne_of_mem_erase hzJ) hvz).elim
  exact induced_eight_five_center_contacts_impossible_of_complete_slots c.fourFree
    (fun x _ => c.degree x) hJ hJK hJ8 hMax (by simp [huv]) rfl hProtected
    (fun x hx => (mem_singleton.mp hx).symm ▸ hMeet)
    (fun a ha x hx y hy hxy => (hxy ((mem_singleton.mp (mem_filter.mp hx).1).trans
      (mem_singleton.mp (mem_filter.mp hy).1).symm)).elim) hCross

open Classical in
theorem Context.six_grade_independent_deletions_near_low_eight_impossible (c : Context G H)
    (hAlpha : G.indepNum = 9) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 6)
    {u : Fin 67} (hu : u ∈ H) {W : Finset (Fin 67)} (hWH : W ⊆ H)
    (huW : u ∉ W) (hW : G.IsIndepSet W) {m : Nat} (hEnough : m + 2 ≤ W.card)
    (hMax : ∀ T ⊆ W, T.card = m → ∀ I ⊆ univ \ insert u T, G.IsIndepSet I → I.card ≤ 8)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ8 : J.card = 8)
    (hJL : J ⊆ lows H) (hKeep : 5 ≤ ordinaryContacts G J u) : False := by
  obtain ⟨T, hTW, hTCard⟩ := exists_subset_card_eq (show m ≤ W.card by omega)
  let K : Finset (Fin 67) := univ \ insert u T
  have hJK (A : Finset (Fin 67)) (hAW : A ⊆ W) : J ⊆ univ \ insert u A := by
    intro v hv
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hBad
    rcases mem_insert.mp hBad with rfl | hBad
    · exact (mem_sdiff.mp (hJL hv)).2 hu
    · exact (mem_sdiff.mp (hJL hv)).2 (hWH (hAW hBad))
  have hCross (a : Fin 67) (ha : a ∈ J) (x : Fin 67) (hx : x ∈ fiber G J (K \ J) a)
      (y : Fin 67) (hy : y ∈ fiber G J T a) : G.Adj x y := by
    let I := insert x (J.erase a)
    have hxJ := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have hyT := (mem_filter.mp hy).1
    have hyJ : y ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 (hWH (hTW hyT))
    obtain ⟨hI, hI8⟩ := swap_one hJ ha (fiber_private hx hxJ)
    have hIK : I ⊆ K :=
      insert_subset (mem_sdiff.mp (mem_filter.mp hx).1).1 ((erase_subset _ _).trans (hJK T hTW))
    have hyI : y ∉ I := fun h => (mem_sdiff.mp (hIK h)).2 (mem_insert_of_mem hyT)
    have hIWidth := inserted_high_width_le (H := H) (I := J.erase a) x
    rw [low_inter_empty ((erase_subset _ _).trans hJL)] at hIWidth
    obtain ⟨v, hv⟩ := card_pos.mp
      (c.high_meets_narrow_eight_of_grade_six hAlpha hGrade hI (hI8.trans hJ8) (by
        simpa [I] using hIWidth.trans (by decide : (∅ : Finset (Fin 67)).card + 1 ≤ 5))
        hyI)
    obtain ⟨hvI, hyv⟩ := mem_filter.mp hv
    rcases mem_insert.mp hvI with rfl | hvJ
    · exact hyv.symm
    · exact ((fiber_private hy hyJ).2.2 v (mem_of_mem_erase hvJ) (ne_of_mem_erase hvJ) hyv).elim
  obtain ⟨a, ha, x, hx, y, hy, hxy⟩ :
      ∃ a ∈ J, ∃ x ∈ fiber G J T a, ∃ y ∈ fiber G J T a, x ≠ y := by
    by_contra! hNo
    have hClique (a : Fin 67) (ha : a ∈ J) :
        G.IsClique (fiber G J T a : Set (Fin 67)) := fun x hx y hy hne =>
      (hne (hNo a ha x hx y hy)).elim
    have hMeet (v : Fin 67) (hv : v ∈ T) : 0 < ordinaryContacts G J v :=
      c.high_meets_narrow_eight_of_grade_six hAlpha hGrade hJ hJ8
        (by rw [low_inter_empty hJL]; decide)
        (fun h => (mem_sdiff.mp (hJL h)).2 (hWH (hTW hv)))
    exact induced_eight_five_center_contacts_impossible_of_complete_slots c.fourFree
      (fun v _ => c.degree v) hJ (hJK T hTW) hJ8 (hMax T hTW hTCard)
      (fun h => huW (hTW h)) rfl hKeep hMeet hClique hCross
  have hxW := hTW (mem_filter.mp hx).1
  have hyW := hTW (mem_filter.mp hy).1
  have hEraseSize : ((W.erase x).erase y).card = W.card - 1 - 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hyW⟩), card_erase_of_mem hxW]
  obtain ⟨T', hT', hTCard'⟩ := exists_subset_card_eq
    (show m ≤ ((W.erase x).erase y).card by omega)
  have hT'W : T' ⊆ W := hT'.trans ((erase_subset _ _).trans (erase_subset _ _))
  have hxJ : x ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 (hWH hxW)
  have hyJ : y ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 (hWH hyW)
  let P := insert x (insert y (J.erase a))
  obtain ⟨hP, hPSize⟩ := swap_two hJ ha (fiber_private hx hxJ) (fiber_private hy hyJ)
    hxy (hW hxW hyW hxy)
  have hxK : x ∈ (univ : Finset (Fin 67)) \ insert u T' := by
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hBad
    rcases mem_insert.mp hBad with rfl | hBad
    · exact huW hxW
    · exact ne_of_mem_erase (mem_of_mem_erase (hT' hBad)) rfl
  have hyK : y ∈ (univ : Finset (Fin 67)) \ insert u T' := by
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hBad
    rcases mem_insert.mp hBad with rfl | hBad
    · exact huW hyW
    · exact ne_of_mem_erase (hT' hBad) rfl
  have hPK : P ⊆ univ \ insert u T' := insert_subset hxK
    (insert_subset hyK ((erase_subset _ _).trans (hJK T' hT'W)))
  have hBound := hMax T' hT'W hTCard' P hPK hP
  change P.card = J.card + 1 at hPSize
  omega

#print axioms Context.six_grade_pair_delete_near_eight_impossible
#print axioms Context.six_grade_independent_deletions_near_low_eight_impossible

end

end Erdos151.Order67.TenHighThirteen
