import Order67TenHighTenGeometryPure
import Order67TenAnchorResidueBudget
import Order67TenAnchorLinkCaps

/-! Private-fiber geometry around a six-spoke high at independence ten. -/
namespace Erdos151.Order67.TenHighThirteen
open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts oneContact fiber fiber_contact fiber_private
  sum_fiber_sizes induced_local_of_no_enlargement induced_incidence_bound
  low_holder_seen swap_two four_clique_absurd fiber_card_le_two)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem keep_through_step {C I J : Finset (Fin 67)}
    (hStep : OrdinaryEnlargementStep G I J) : (C ∩ I).card ≤ (C ∩ J).card + 1 := by
  let S := C ∩ I
  have hLost : (S \ J).card ≤ 1 := by
    apply (card_le_card ?_).trans hStep.lost
    intro x hx
    obtain ⟨hxS, hxJ⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp hxS).2, hxJ⟩
  have hKeep : (S ∩ J).card ≤ (C ∩ J).card := by
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩
  have hCount := card_sdiff_add_card_inter S J
  change (S \ J).card + (S ∩ J).card = (C ∩ I).card at hCount
  omega

open Classical in
/-- Two nonadjacent singleton high holders near a six-spoke center must
both have bare grade nine. -/
theorem Context.ten_low_eight_holder_pair_grades (c : Context G H)
    (hAlpha : G.indepNum = 10) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {C J : Finset (Fin 67)} {u a x y : Fin 67}
    (hu : u ∈ H) (hCLow : C ⊆ lows H) (hOld : ∀ z ∈ C, Bare G u z)
    (hJ : G.IsIndepSet J) (hJLow : J ⊆ lows H) (hJ8 : J.card = 8)
    (hKeep : 5 ≤ (C ∩ J).card) (ha : a ∈ J)
    (hx : x ∈ fiber G J H a) (hy : y ∈ fiber G J H a)
    (hxy : x ≠ y) (hNonedge : ¬ G.Adj x y) :
    bareDegree G x = 9 ∧ bareDegree G y = 9 := by
  have hxH := (mem_filter.mp hx).1
  have hyH := (mem_filter.mp hy).1
  have hxOut : x ∉ J := fun h => (mem_sdiff.mp (hJLow h)).2 hxH
  have hyOut : y ∉ J := fun h => (mem_sdiff.mp (hJLow h)).2 hyH
  let I := insert x (insert y (J.erase a))
  obtain ⟨hI, hSize⟩ := swap_two hJ ha (fiber_private hx hxOut) (fiber_private hy hyOut) hxy hNonedge
  have hI9 : I.card = 9 := by change I.card = J.card + 1 at hSize; omega
  have hWidth : (I ∩ H).card ≤ 2 := by
    have hSub : I ∩ H ⊆ {x, y} := by
      intro z hz
      obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
      rcases mem_insert.mp hzI with rfl | hzI
      · exact mem_insert_self _ _
      · rcases mem_insert.mp hzI with rfl | hzJ
        · exact mem_insert_of_mem (mem_singleton_self _)
        · exact ((mem_sdiff.mp (hJLow (mem_of_mem_erase hzJ))).2 hzH).elim
    exact (card_le_card hSub).trans card_le_two
  have hRetain : 4 ≤ (C ∩ I).card := by
    have hSub : (C ∩ J).erase a ⊆ C ∩ I := by
      intro z hz
      have hzCJ := mem_of_mem_erase hz
      exact mem_inter.mpr ⟨(mem_inter.mp hzCJ).1,
        mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hz).1, (mem_inter.mp hzCJ).2⟩))⟩
    have h := card_le_card hSub
    have hOldCard : (C ∩ J).card ≤ ((C ∩ J).erase a).card + 1 := by
      by_cases haCJ : a ∈ C ∩ J
      · rw [card_erase_of_mem haCJ]; have := card_pos.mpr ⟨a, haCJ⟩; omega
      · simp [haCJ]
    omega
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (C ∩ I).card by omega)
  have huI : u ∉ I := by
    intro huI
    have huw := hOld w (mem_inter.mp hw).1
    exact hI huI (mem_inter.mp hw).2 huw.1.ne huw.1
  have hContact : 4 ≤ bareContacts G I u := by
    apply hRetain.trans
    apply card_le_card
    intro z hz
    exact mem_filter.mpr ⟨(mem_inter.mp hz).2, hOld z (mem_inter.mp hz).1⟩
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hK10 : K.card = 10 := by have := hStep.size; omega
    have hKeepK := keep_through_step (C := C) hStep
    have hSub : C ∩ K ⊆ (K \ H).filter (Bare G u) := by
      intro z hz
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hz).2,
        (mem_sdiff.mp (hCLow (mem_inter.mp hz).1)).2⟩, hOld z (mem_inter.mp hz).1⟩
    have hContactK := card_le_card hSub
    have hMax := c.ten_maximum_retained_low_le_two hAlpha hSpokes hK hK10 hu
    change (C ∩ I).card ≤ (C ∩ K).card + 1 at hKeepK
    change (C ∩ K).card ≤ bareContacts G (K \ H) u at hContactK
    omega
  have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
  change 52 ≤ effective G I at hFloor
  have hCharge := single_le_sum (f := fun z => bareContacts G I z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ z ∈ I, bareDegree G z) = effective G I + _ at hRaw
  have hLowSum : (∑ z ∈ J.erase a, bareDegree G z) ≤ 5 * (J.erase a).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := J.erase a)
      (fun z hz => c.lowGrade z (mem_sdiff.mp (hJLow (mem_of_mem_erase hz))).2)
  have hxNew : x ∉ insert y (J.erase a) := by simp [hxy, hxOut]
  have hyNew : y ∉ J.erase a := fun h => hyOut (mem_of_mem_erase h)
  have hSum : (∑ z ∈ I, bareDegree G z) =
      bareDegree G x + bareDegree G y + ∑ z ∈ J.erase a, bareDegree G z := by
    simp [I, sum_insert hxNew, sum_insert hyNew, Nat.add_assoc]
  have hErase : (J.erase a).card = 7 := by rw [card_erase_of_mem ha, hJ8]
  have hGradeX := c.ten_bare_grade_le_nine hAlpha hSpokes x
  have hGradeY := c.ten_bare_grade_le_nine hAlpha hSpokes y
  dsimp [I] at hContact hFloor hCharge hRaw hSum
  omega

open Classical in
/-- A low independent nine is impossible. -/
theorem Context.ten_no_low_nine (c : Context G H)
    (hAlpha : G.indepNum = 10) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJL : J ⊆ lows H) (hJ9 : J.card = 9) :
    False := by
  have hLocal : OrdinaryLocal G J := by
    by_contra hNot
    obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hJ hNot
    have hK10 : K.card = 10 := by have := hStep.size; omega
    have hWidth := step_high_bound (H := H) hStep
    rw [low_inter_empty hJL, card_empty, zero_add] at hWidth
    have hWide := c.ten_maximum_high_width hAlpha hSpokes hK hK10
    omega
  have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hJ hLocal hJ9
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  have hCap := c.low_raw_cap hJL
  omega

open Classical in
/-- Three independent high holders at one low-eight anchor would make a
maximum ten with only three highs. -/
theorem Context.ten_low_eight_high_fiber_independent_le_two (c : Context G H)
    (hAlpha : G.indepNum = 10) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {J T : Finset (Fin 67)} {a : Fin 67}
    (hJ : G.IsIndepSet J) (hJL : J ⊆ lows H) (hJ8 : J.card = 8) (ha : a ∈ J)
    (hT : T ⊆ fiber G J H a) (hTInd : G.IsIndepSet T) : T.card ≤ 2 := by
  by_contra! hLarge
  obtain ⟨R, hRT, hR3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
  have hRQ := hRT.trans hT
  have hRInd := hTInd.mono (coe_subset.mpr hRT)
  have hRH : R ⊆ H := fun x hx => (mem_filter.mp (hRQ hx)).1
  have hRJ : Disjoint (J.erase a) R := Finset.disjoint_left.mpr (by
    intro x hxJ hxR
    exact (mem_sdiff.mp (hJL (mem_of_mem_erase hxJ))).2 (hRH hxR))
  let I := J.erase a ∪ R
  have hI : G.IsIndepSet I := by
    intro x hx y hy hxy hEdge
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hJ (mem_of_mem_erase hx) (mem_of_mem_erase hy) hxy hEdge
    · have hyQ := hRQ hy
      have hyOut : y ∉ J := fun hyJ => (mem_sdiff.mp (hJL hyJ)).2 (hRH hy)
      exact (fiber_private hyQ hyOut).2.2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx) hEdge.symm
    · have hxQ := hRQ hx
      have hxOut : x ∉ J := fun hxJ => (mem_sdiff.mp (hJL hxJ)).2 (hRH hx)
      exact (fiber_private hxQ hxOut).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy) hEdge
    · exact hRInd hx hy hxy hEdge
  have hI10 : I.card = 10 := by
    rw [show I = J.erase a ∪ R by rfl, card_union_of_disjoint hRJ,
      card_erase_of_mem ha, hJ8, hR3]
  have hWidth : (I ∩ H).card ≤ 3 := by
    have hSub : I ∩ H ⊆ R := by
      intro x hx
      obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
      rcases mem_union.mp hxI with hxJ | hxR
      · exact ((mem_sdiff.mp (hJL (mem_of_mem_erase hxJ))).2 hxH).elim
      · exact hxR
    exact (card_le_card hSub).trans_eq hR3
  have hWide := c.ten_maximum_high_width hAlpha hSpokes hI hI10
  omega

open Classical in
/-- Each anchor's low-private and high-singleton fibers together have size
at most two, when the low row retains five spokes of the center. -/
theorem Context.ten_low_eight_mixed_fiber_le_two (c : Context G H)
    (hAlpha : G.indepNum = 10) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {C J : Finset (Fin 67)} {u a : Fin 67}
    (hu : u ∈ H) (hCLow : C ⊆ lows H) (hOld : ∀ z ∈ C, Bare G u z)
    (hJ : G.IsIndepSet J) (hJLow : J ⊆ lows H) (hJ8 : J.card = 8)
    (hKeep : 5 ≤ (C ∩ J).card) (ha : a ∈ J) :
    (fiber G J (lows H \ J) a).card + (fiber G J H a).card ≤ 2 := by
  let P := fiber G J (lows H \ J) a
  let Q := fiber G J H a
  have hNo : ¬ AtMostFiveHigh.enlargesIn G J (lows H) := by
    rintro ⟨K, hKL, hK, hSize, _⟩
    exact c.ten_no_low_nine hAlpha hSpokes hK hKL (by omega)
  obtain ⟨_, hFib⟩ := induced_local_of_no_enlargement hJ hJLow hNo
  have hPCap : P.card ≤ 2 := fiber_card_le_two c.fourFree (hFib a ha)
  have hSee (v : Fin 67) (hv : v ∈ Q) (x : Fin 67) (hx : x ∈ P) : G.Adj v x :=
    low_holder_seen hJ hJLow hJ8 ha hv hx (fun K hKL hK hK8 _ =>
      c.ten_low_eight_meets_high hAlpha hSpokes hK hKL hK8 (mem_filter.mp hv).1)
  have hQSmall {T : Finset (Fin 67)} (hT : T ⊆ Q) (hTInd : G.IsIndepSet T) : T.card ≤ 2 :=
    c.ten_low_eight_high_fiber_independent_le_two hAlpha hSpokes hJ hJLow hJ8 ha hT hTInd
  have hPair (x : Fin 67) (hx : x ∈ Q) (y : Fin 67) (hy : y ∈ Q)
      (hxy : x ≠ y) (hNonedge : ¬ G.Adj x y) :
      bareDegree G x = 9 ∧ bareDegree G y = 9 :=
    c.ten_low_eight_holder_pair_grades hAlpha hSpokes hu hCLow hOld hJ hJLow hJ8 hKeep
      ha hx hy hxy hNonedge
  have hQIndOfP (hPos : 0 < P.card) : G.IsIndepSet Q := by
    obtain ⟨z, hz⟩ := card_pos.mp hPos
    intro x hx y hy hxy hEdge
    exact four_clique_absurd c.fourFree (fiber_contact hx).2.symm (fiber_contact hy).2.symm
      hEdge (fiber_contact hz).2 (hSee x hx z hz).symm (hSee y hy z hz).symm
  have hQNoNineOfP (hPos : 0 < P.card) (x : Fin 67) (hx : x ∈ Q) :
      bareDegree G x ≠ 9 := by
    intro hxNine
    obtain ⟨z, hz⟩ := card_pos.mp hPos
    have hxH := (mem_filter.mp hx).1
    have hBare := (c.ten_grade_nine_pure hAlpha hSpokes hxH hxNine).1 a (fiber_contact hx).2
    exact hBare.2 ⟨z, (hSee x hx z hz).symm, (fiber_contact hz).2⟩
  have hQZeroOfTwo (hTwo : P.card = 2) : Q.card = 0 := by
    by_contra! hPositive
    obtain ⟨v, hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hPositive)
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < P.card by omega)
    exact four_clique_absurd c.fourFree (fiber_contact hx).2.symm (fiber_contact hy).2.symm
      (hFib a ha hx hy hxy) (fiber_contact hv).2 (hSee v hv x hx) (hSee v hv y hy)
  change P.card + Q.card ≤ 2
  by_cases hZero : P.card = 0
  · have hQCap : Q.card ≤ 2 := by
      by_cases hHas : ∃ x ∈ Q, bareDegree G x = 9
      · obtain ⟨p, hpQ, hpNine⟩ := hHas
        have hpPure := (c.ten_grade_nine_pure hAlpha hSpokes (mem_filter.mp hpQ).1 hpNine).1
        have hpMiss (x : Fin 67) (hx : x ∈ Q) : ¬ G.Adj p x := by
          intro hpx
          have hBare := hpPure a (fiber_contact hpQ).2
          exact hBare.2 ⟨x, hpx.symm, (fiber_contact hx).2⟩
        have hAllNine (x : Fin 67) (hx : x ∈ Q) : bareDegree G x = 9 := by
          by_cases hxp : x = p
          · simpa [hxp] using hpNine
          · exact (hPair p hpQ x hx (Ne.symm hxp) (hpMiss x hx)).2
        have hQInd : G.IsIndepSet Q := by
          intro x hx y hy hxy hEdge
          have hBare := (c.ten_grade_nine_pure hAlpha hSpokes (mem_filter.mp hx).1
            (hAllNine x hx)).1 a (fiber_contact hx).2
          exact hBare.2 ⟨y, hEdge.symm, (fiber_contact hy).2⟩
        exact hQSmall Subset.rfl hQInd
      · have hClique : G.IsClique (Q : Set (Fin 67)) := by
          intro x hx y hy hxy
          by_contra hNonedge
          have h := hPair x hx y hy hxy hNonedge
          exact hHas ⟨x, hx, h.1⟩
        exact fiber_card_le_two c.fourFree hClique
    omega
  · have hPos : 0 < P.card := Nat.pos_of_ne_zero hZero
    by_cases hTwo : P.card = 2
    · have := hQZeroOfTwo hTwo
      omega
    · have hQInd := hQIndOfP hPos
      have hQCap : Q.card ≤ 1 := by
        by_contra! hLarge
        obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hLarge
        have hNonedge : ¬ G.Adj x y := fun h => hQInd hx hy hxy h
        have h := hPair x hx y hy hxy hNonedge
        exact hQNoNineOfP hPos x hx h.1
      omega

open Classical in
/-- No low independent eight retains five bare lows of a high center. -/
theorem Context.ten_no_low_eight_retaining_five (c : Context G H)
    (hAlpha : G.indepNum = 10) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {C J : Finset (Fin 67)} {u : Fin 67}
    (hu : u ∈ H) (hCLow : C ⊆ lows H) (hOld : ∀ z ∈ C, Bare G u z)
    (hJ : G.IsIndepSet J) (hJLow : J ⊆ lows H) (hJ8 : J.card = 8)
    (hKeep : 5 ≤ (C ∩ J).card) : False := by
  have hNo : ¬ AtMostFiveHigh.enlargesIn G J (lows H) := by
    rintro ⟨K, hKL, hK, hSize, _⟩
    exact c.ten_no_low_nine hAlpha hSpokes hK hKL (by omega)
  obtain ⟨hDom, _⟩ := induced_local_of_no_enlargement hJ hJLow hNo
  let q := (oneContact G J (lows H \ J)).card
  let s := (oneContact G J H).card
  let d := ordinaryContacts G J
  have hBoth (a : Fin 67) (ha : a ∈ J) :
      (fiber G J (lows H \ J) a).card + (fiber G J H a).card ≤ 2 :=
    c.ten_low_eight_mixed_fiber_le_two hAlpha hSpokes hu hCLow hOld hJ hJLow hJ8 hKeep ha
  have hQS : q + s ≤ 16 := by
    have h := sum_le_sum (s := J) hBoth
    rw [sum_add_distrib, sum_fiber_sizes G J (lows H \ J), sum_fiber_sizes G J H,
      sum_const, smul_eq_mul, hJ8] at h
    exact h
  have hLowInc := induced_incidence_bound hJ hJLow hDom
  change 2 * ((lows H).card - J.card) ≤ (∑ x ∈ J, ordinaryContacts G (lows H) x) + q at hLowInc
  rw [c.low_size, hJ8] at hLowInc
  have hTotal : (∑ x ∈ J, G.degree x) ≤ 104 := by
    simpa [hJ8] using (sum_le_sum (s := J) fun x _ => c.degree x)
  have hSplit : (∑ x ∈ J, ordinaryContacts G (lows H) x) + (∑ v ∈ H, d v) =
      ∑ x ∈ J, G.degree x := by
    have hCross : (∑ v ∈ H, d v) = ∑ x ∈ J, ordinaryContacts G H x :=
      sum_induced_cross_contacts_comm J H
    rw [hCross, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => ordinary_degree_high_low_partition G H x
  have hCenter : 5 ≤ d u := by
    apply hKeep.trans
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨(mem_inter.mp hx).2, (hOld x (mem_inter.mp hx).1).1⟩
  have hPeer9 : (H.erase u).card = 9 := by rw [card_erase_of_mem hu, c.ten]
  have hEach (x : Fin 67) (hx : x ∈ H.erase u) : 0 < d x :=
    c.ten_low_eight_meets_high hAlpha hSpokes hJ hJLow hJ8 (mem_of_mem_erase hx)
  have hTerm (x : Fin 67) (hx : x ∈ H.erase u) :
      2 ≤ d x + (if d x = 1 then 1 else 0) := by
    have := hEach x hx
    split <;> omega
  have hPeerSum := sum_le_sum (s := H.erase u) hTerm
  simp only [sum_const, smul_eq_mul, sum_add_distrib, ← sum_filter, mul_one, hPeer9] at hPeerSum
  have hSingle : ((H.erase u).filter (fun x => d x = 1)).card ≤ s :=
    card_le_card (filter_subset_filter (fun x => d x = 1) (erase_subset _ _))
  have hUnsplit := sum_erase_add H d hu
  omega

open Classical in
/-- A private low fiber at a six-spoke center has independence at most two. -/
theorem Context.ten_six_fiber_independent_le_two (c : Context G H)
    (hAlpha : G.indepNum = 10) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {C T : Finset (Fin 67)} {u a : Fin 67}
    (hu : u ∈ H) (hC : G.IsIndepSet C) (hC6 : C.card = 6) (hCLow : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (ha : a ∈ C)
    (hT : T ⊆ fiber G C (lows H \ C) a) (hTInd : G.IsIndepSet T) :
    T.card ≤ 2 := by
  by_contra! hLarge
  obtain ⟨R, hRT, hR3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
  have hRQ := hRT.trans hT
  have hRInd := hTInd.mono (coe_subset.mpr hRT)
  have hRL : R ⊆ lows H := fun x hx => (mem_sdiff.mp (mem_filter.mp (hRQ hx)).1).1
  have hRC : Disjoint (C.erase a) R := Finset.disjoint_left.mpr (by
    intro x hxC hxR
    exact (mem_sdiff.mp (mem_filter.mp (hRQ hxR)).1).2 (mem_of_mem_erase hxC))
  let J := C.erase a ∪ R
  have hJ : G.IsIndepSet J := by
    intro x hx y hy hxy hEdge
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hC (mem_of_mem_erase hx) (mem_of_mem_erase hy) hxy hEdge
    · have hyQ := hRQ hy
      have hyOut : y ∉ C := (mem_sdiff.mp (mem_filter.mp hyQ).1).2
      exact (fiber_private hyQ hyOut).2.2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx) hEdge.symm
    · have hxQ := hRQ hx
      have hxOut : x ∉ C := (mem_sdiff.mp (mem_filter.mp hxQ).1).2
      exact (fiber_private hxQ hxOut).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy) hEdge
    · exact hRInd hx hy hxy hEdge
  have hJ8 : J.card = 8 := by
    rw [show J = C.erase a ∪ R by rfl, card_union_of_disjoint hRC,
      card_erase_of_mem ha, hC6, hR3]
  have hJLow : J ⊆ lows H := union_subset ((erase_subset _ _).trans hCLow) hRL
  have hKeep : 5 ≤ (C ∩ J).card := by
    have hSub : C.erase a ⊆ C ∩ J := by
      intro x hx
      exact mem_inter.mpr ⟨mem_of_mem_erase hx, mem_union_left _ hx⟩
    have h := card_le_card hSub
    rw [card_erase_of_mem ha, hC6] at h
    exact h
  exact c.ten_no_low_eight_retaining_five hAlpha hSpokes hu hCLow hOld hJ hJLow hJ8 hKeep

open Classical in
/-- Each private low fiber at a six-spoke high has at most five vertices. -/
theorem Context.ten_six_fiber_card_le_five (c : Context G H)
    (hAlpha : G.indepNum = 10) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {C : Finset (Fin 67)} {u a : Fin 67}
    (hu : u ∈ H) (hC : G.IsIndepSet C) (hC6 : C.card = 6) (hCLow : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (ha : a ∈ C) :
    (fiber G C (lows H \ C) a).card ≤ 5 := by
  let P := fiber G C (lows H \ C) a
  have hTri : G.CliqueFreeOn (P : Set (Fin 67)) 3 := by
    intro T hTP hTri
    exact c.fourFree _ (hTri.insert (a := a) fun x hx => (fiber_contact (hTP hx)).2.symm)
  have hSmall (T : Finset (Fin 67)) (hT : T ⊆ P) (hTInd : G.IsIndepSet T) : T.card ≤ 2 :=
    c.ten_six_fiber_independent_le_two hAlpha hSpokes hu hC hC6 hCLow hOld ha hT hTInd
  exact triangleFree_independentTwo_card_le_five hTri hSmall

end
end Erdos151.Order67.TenHighThirteen

#print axioms Erdos151.Order67.TenHighThirteen.Context.ten_low_eight_holder_pair_grades
#print axioms Erdos151.Order67.TenHighThirteen.Context.ten_low_eight_high_fiber_independent_le_two
#print axioms Erdos151.Order67.TenHighThirteen.Context.ten_low_eight_mixed_fiber_le_two
#print axioms Erdos151.Order67.TenHighThirteen.Context.ten_no_low_eight_retaining_five
#print axioms Erdos151.Order67.TenHighThirteen.Context.ten_six_fiber_card_le_five
