import Order67TwelveHighTenInitialRows
import Order67AtMostFiveHighCommon

/-! Eight-spoke exclusion at ordinary independence ten with twelve highs. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh
open TwelveHighUpper (low_contacts_drop_at_most_one omitted_of_positive_low_contacts)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem ten_low_eight_retaining_seven_meets_high
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    {J : Finset (Fin 67)} {u x : Fin 67} (hJ : G.IsIndepSet J) (hJ8 : J.card = 8)
    (hJL : J ⊆ lows H) (hKeep : 7 ≤ bareContacts G J u) (hxH : x ∈ H) :
    ∃ a ∈ J, G.Adj x a := by
  by_contra! hMiss
  let I := insert x J
  have hxJ : x ∉ J := fun hx => (mem_sdiff.mp (hJL hx)).2 hxH
  have hI : G.IsIndepSet I := indep_insert_of_misses hJ hMiss
  have hI9 : I.card = 9 := by
    change (insert x J).card = 9
    rw [card_insert_of_notMem hxJ, hJ8]
  have hSub : I ∩ H ⊆ {x} := by
    intro v hv
    obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
    rcases mem_insert.mp hvI with rfl | hvJ
    · exact mem_singleton_self _
    · exact ((mem_sdiff.mp (hJL hvJ)).2 hvH).elim
  have hWidth : (I ∩ H).card ≤ 1 := by simpa using card_le_card hSub
  have hKeepI : bareContacts G J u ≤ bareContacts G (I \ H) u := by
    apply card_le_card
    intro v hv
    obtain ⟨hvJ, hvBare⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hvJ, (mem_sdiff.mp (hJL hvJ)).2⟩,
      hvBare⟩
  exact ten_no_nine_width_one_retaining_six_lows hG hNo14 hAlpha hLowGrade (u := u) hI hI9 hWidth
    (by omega)

open Classical in
private theorem ten_high_private_pair_has_pure_member
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    {C : Finset (Fin 67)} {u a x y : Fin 67} (hu : u ∈ H)
    (hC : G.IsIndepSet C) (hC8 : C.card = 8) (hCL : C ⊆ lows H) (hOld : ∀ v ∈ C, Bare G u v)
    (ha : a ∈ C) (hxH : x ∈ H) (hyH : y ∈ H)
    (hx : OrdinaryPrivateAt G C a x) (hy : OrdinaryPrivateAt G C a y)
    (hxy : x ≠ y) (hMiss : ¬ G.Adj x y) :
    (∀ v, G.Adj x v → Bare G x v) ∨ (∀ v, G.Adj y v → Bare G y v) := by
  let J := insert x (insert y (C.erase a))
  obtain ⟨hJ, hSize⟩ := swap_two hC ha hx hy hxy hMiss
  change G.IsIndepSet J at hJ
  change J.card = C.card + 1 at hSize
  have hJ9 : J.card = 9 := by omega
  have hJSub : J ∩ H ⊆ {x, y} := by
    intro v hv
    obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
    rcases mem_insert.mp hvJ with rfl | hvJ
    · exact mem_insert_self _ _
    rcases mem_insert.mp hvJ with rfl | hvJ
    · exact mem_insert_of_mem (mem_singleton_self _)
    · exact ((mem_sdiff.mp (hCL (mem_of_mem_erase hvJ))).2 hvH).elim
  have hJWidth : (J ∩ H).card ≤ 2 := by simpa [hxy] using card_le_card hJSub
  have hRetainSub : C.erase a ⊆ (J \ H).filter (Bare G u) := by
    intro v hv
    have hvC := mem_of_mem_erase hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hv),
      (mem_sdiff.mp (hCL hvC)).2⟩, hOld v hvC⟩
  have hKeepJ : 7 ≤ bareContacts G (J \ H) u := by
    have hCard : (C.erase a).card ≤ bareContacts G (J \ H) u := card_le_card hRetainSub
    rwa [card_erase_of_mem ha, hC8] at hCard
  have huJ := omitted_of_positive_low_contacts hJ
    (by omega : 0 < bareContacts G (J \ H) u)
  have hNotLocal : ¬ OrdinaryLocal G J := by
    intro hLoc
    have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLoc hJ9
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ v ∈ J, bareDegree G v) = effective G J + _ at hRaw
    have hCap := ten_bare_sum_cap_of_low_grades hAlpha hLowGrade J
    have hCharge := single_le_sum (s := univ \ J) (f := fun v => bareContacts G J v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huJ⟩)
    have hPart := bareContacts_partition (I := J) (H := H) (G := G) u
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ hNotLocal
  have hI10 : I.card = 10 := by rw [hStep.size, hJ9]
  have hLoss := low_contacts_drop_at_most_one (H := H) u hStep
  have hKeep : 6 ≤ bareContacts G (I \ H) u := by omega
  have hWidth : 4 ≤ (I ∩ H).card := by
    by_contra! hSmall
    exact ten_no_width_three_retaining_five_lows hG hNo14 hAlpha hLowGrade hI hI10 (by omega)
      (by omega : 5 ≤ bareContacts G (I \ H) u)
  have hChain : EnlargementChain J I 1 := .step hStep.size hStep.lost (.refl I)
  have hCount := enlargement_chain_high_count (H := H) hChain
  have hCap : ((J ∩ H) \ I).card = 0 := by omega
  have hKeepHigh : J ∩ H ⊆ I := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hCap)
  have hxI : x ∈ I ∩ H := mem_inter.mpr
    ⟨hKeepHigh (mem_inter.mpr ⟨mem_insert_self _ _, hxH⟩), hxH⟩
  have hyI : y ∈ I ∩ H := mem_inter.mpr
    ⟨hKeepHigh (mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), hyH⟩), hyH⟩
  exact ten_twelve_high_retained_four_one_impure hG hNo14 hAlpha hLowGrade hH
    hI hI10 hu (by omega) hKeep hxI hyI hxy

open Classical in
private theorem ten_no_private_high_triple (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 10)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    {C : Finset (Fin 67)} {u a : Fin 67}
    (hC : G.IsIndepSet C) (hC8 : C.card = 8) (hCL : C ⊆ lows H)
    (hOld : ∀ v ∈ C, Bare G u v) (ha : a ∈ C)
    {T : Finset (Fin 67)} (hT3 : T.card = 3)
    (hPriv : ∀ v ∈ T, OrdinaryPrivateAt G C a v) : ¬ G.IsIndepSet T := by
  intro hT
  let I := C.erase a ∪ T
  have hI : G.IsIndepSet I := by
    intro x hx y hy hxy hEdge
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hC (mem_of_mem_erase hx) (mem_of_mem_erase hy) hxy hEdge
    · exact (hPriv y hy).2.2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx) hEdge.symm
    · exact (hPriv x hx).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy) hEdge
    · exact hT hx hy hxy hEdge
  have hDis : Disjoint (C.erase a) T :=
    disjoint_left.mpr fun x hx hxT => (hPriv x hxT).1 (mem_of_mem_erase hx)
  have hI10 : I.card = 10 := by
    change (C.erase a ∪ T).card = 10
    rw [card_union_of_disjoint hDis, card_erase_of_mem ha, hC8, hT3]
  have hISub : I ∩ H ⊆ T := by
    intro v hv
    obtain ⟨hvI, hvH⟩ := mem_inter.mp hv
    rcases mem_union.mp hvI with hvC | hvT
    · exact ((mem_sdiff.mp (hCL (mem_of_mem_erase hvC))).2 hvH).elim
    · exact hvT
  have hKeepSub : C.erase a ⊆ (I \ H).filter (Bare G u) := by
    intro v hv
    have hvC := mem_of_mem_erase hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ hv, (mem_sdiff.mp (hCL hvC)).2⟩,
      hOld v hvC⟩
  have hWidth := card_le_card hISub
  have hKeep : (C.erase a).card ≤ bareContacts G (I \ H) u := card_le_card hKeepSub
  rw [card_erase_of_mem ha, hC8] at hKeep
  exact ten_no_width_three_retaining_five_lows hG hNo14 hAlpha hLowGrade hI hI10
    (by omega) (by omega : 5 ≤ bareContacts G (I \ H) u)

open Classical in
/-- Twelve highs at ordinary independence ten have at most seven bare low spokes each. -/
theorem ten_spokes_le_seven_of_twelve_highs
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    {u : Fin 67} (hu : u ∈ H) : spokes G H u ≤ 7 := by
  by_contra! hLarge
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := by
    have hCap := ten_spokes_le_eight_of_low_grades hG hNo14 hAlpha hLowGrade u
    change C.card ≤ 8 at hCap
    change 7 < C.card at hLarge
    omega
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hCL : C ⊆ lows H := filter_subset _ _
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  have huC : u ∉ C := fun hv => (mem_sdiff.mp (hCL hv)).2 hu
  have hMeet {J : Finset (Fin 67)} (hJL : J ⊆ lows H)
      (hJ : G.IsIndepSet J) (hJ8 : J.card = 8) (hNear : 7 ≤ (C ∩ J).card)
      {x : Fin 67} (hxH : x ∈ H) : 0 < ordinaryContacts G J x := by
    have hSub : C ∩ J ⊆ J.filter (Bare G u) := fun v hv =>
      mem_filter.mpr ⟨(mem_inter.mp hv).2, hOld v (mem_inter.mp hv).1⟩
    have hKeep : 7 ≤ bareContacts G J u := hNear.trans (card_le_card hSub)
    obtain ⟨v, hv, hEdge⟩ := ten_low_eight_retaining_seven_meets_high hG hNo14 hAlpha
      hLowGrade hJ hJ8 hJL hKeep hxH
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hEdge⟩⟩
  have hDom : ∀ x ∉ C, ∃ a ∈ C, G.Adj x a := by
    by_contra! hMiss
    obtain ⟨x, hxC, hNo⟩ := hMiss
    by_cases hxH : x ∈ H
    · have hNear : 7 ≤ (C ∩ C).card := by simp [hC8]
      obtain ⟨v, hv⟩ := card_pos.mp (hMeet hCL hC hC8 hNear hxH)
      exact hNo v (mem_filter.mp hv).1 (mem_filter.mp hv).2
    · have hIL : insert x C ⊆ lows H := insert_subset (mem_sdiff.mpr ⟨mem_univ x, hxH⟩) hCL
      have hI : G.IsIndepSet (insert x C : Finset (Fin 67)) := indep_insert_of_misses hC hNo
      have hCap := ten_low_independence_le_eight_of_low_grades hG hNo14 hAlpha hLowGrade hI hIL
      rw [card_insert_of_notMem hxC, hC8] at hCap
      omega
  let O := univ \ C
  let F (a : Fin 67) := fiber G C O a
  let L (a : Fin 67) := fiber G C (lows H \ C) a
  let U (a : Fin 67) := fiber G C (H \ C) a
  have hFPart (a : Fin 67) : (F a).card = (L a).card + (U a).card := by
    have hLEq : L a = (F a).filter (· ∉ H) := by
      ext x
      simp only [L, F, O, lows, fiber, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    have hUEq : U a = (F a).filter (· ∈ H) := by
      ext x
      simp only [U, F, O, fiber, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    have h := card_filter_add_card_filter_not (s := F a) (fun x => x ∈ H)
    rw [← hUEq, ← hLEq] at h
    omega
  have hPL {a x : Fin 67} (hx : x ∈ L a) : OrdinaryPrivateAt G C a x :=
    fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hPU {a x : Fin 67} (hx : x ∈ U a) : OrdinaryPrivateAt G C a x :=
    fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hUH {a x : Fin 67} (hx : x ∈ U a) : x ∈ H :=
    (mem_sdiff.mp (mem_filter.mp hx).1).1
  have hSeen {a p z : Fin 67} (ha : a ∈ C) (hp : p ∈ U a) (hz : z ∈ L a) :
      G.Adj p z := by
    have hpHolder : p ∈ fiber G C H a := mem_filter.mpr ⟨hUH hp, (mem_filter.mp hp).2⟩
    exact low_holder_seen hC hCL hC8 ha hpHolder hz (fun _ hJL hJ hJ8 hNear =>
      hMeet hJL hJ hJ8 hNear (hUH hp))
  have hLClique (a : Fin 67) (ha : a ∈ C) : G.IsClique (L a : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hMiss
    obtain ⟨hJ, hSize⟩ := swap_two hC ha (hPL hx) (hPL hy) hxy hMiss
    have hJL : insert x (insert y (C.erase a)) ⊆ lows H :=
      insert_subset (mem_sdiff.mp (mem_filter.mp hx).1).1
        (insert_subset (mem_sdiff.mp (mem_filter.mp hy).1).1 ((erase_subset _ _).trans hCL))
    have hCap := ten_low_independence_le_eight_of_low_grades hG hNo14 hAlpha hLowGrade hJ hJL
    omega
  have hPurePair {a x y : Fin 67} (ha : a ∈ C) (hx : x ∈ U a) (hy : y ∈ U a)
      (hxy : x ≠ y) (hMiss : ¬ G.Adj x y) :
      (∀ v, G.Adj x v → Bare G x v) ∨ (∀ v, G.Adj y v → Bare G y v) :=
    ten_high_private_pair_has_pure_member hG hNo14 hAlpha hLowGrade hH hu
      hC hC8 hCL hOld ha (hUH hx) (hUH hy) (hPU hx) (hPU hy) hxy hMiss
  have hPureMiss {a x y : Fin 67} (hx : x ∈ U a) (hy : y ∈ U a)
      (hPure : ∀ v, G.Adj x v → Bare G x v) : ¬ G.Adj x y := by
    intro hxy
    exact (hPure a (hPU hx).2.1).2 ⟨y, hxy.symm, (hPU hy).2.1⟩
  have hNonedge {a : Fin 67} {T : Finset (Fin 67)} (hSub : T ⊆ U a) (hT3 : 3 ≤ T.card) :
      ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! hClique
    obtain ⟨R, hRT, hR3⟩ := exists_subset_card_eq hT3
    have hR : G.IsNClique 3 R := ⟨fun x hx y hy hne => hClique x (hRT hx) y (hRT hy) hne, hR3⟩
    exact hG _ (hR.insert (a := a) fun v hv => (hPU (hSub (hRT hv))).2.1.symm)
  have hU3 (a : Fin 67) (ha : a ∈ C) : (U a).card ≤ 3 := by
    by_contra! hMany
    obtain ⟨x, hx, y, hy, hxy, hMiss⟩ := hNonedge (Subset.rfl : U a ⊆ U a) (by omega)
    obtain ⟨p, hp, hPure⟩ : ∃ p ∈ U a, ∀ v, G.Adj p v → Bare G p v := by
      rcases hPurePair ha hx hy hxy hMiss with h | h
      · exact ⟨x, hx, h⟩
      · exact ⟨y, hy, h⟩
    have hRem := card_erase_of_mem hp
    obtain ⟨v, hv, w, hw, hvw, hMissVW⟩ :=
      hNonedge (erase_subset p (U a)) (by omega)
    have hvU := mem_of_mem_erase hv
    have hwU := mem_of_mem_erase hw
    let T : Finset (Fin 67) := {p, v, w}
    have hT3 : T.card = 3 := by simp [T, (ne_of_mem_erase hv).symm, (ne_of_mem_erase hw).symm, hvw]
    have hW : G.IsIndepSet ({w} : Finset (Fin 67)) := by simp
    have hVW : G.IsIndepSet (insert v {w} : Finset (Fin 67)) :=
      indep_insert_of_misses hW (fun z hz => (mem_singleton.mp hz).symm ▸ hMissVW)
    have hT : G.IsIndepSet T := indep_insert_of_misses hVW (by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hPureMiss hp hvU hPure
      · rw [mem_singleton.mp hz]
        exact hPureMiss hp hwU hPure)
    apply ten_no_private_high_triple hG hNo14 hAlpha hLowGrade hC hC8 hCL hOld ha hT3 _ hT
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hPU hp
    rcases mem_insert.mp hz with rfl | hz
    · exact hPU hvU
    rw [mem_singleton.mp hz]
    exact hPU hwU
  -- Any gain above two privates costs three high holders in a single slot.
  have hWeight (a : Fin 67) (ha : a ∈ C) : 3 * (F a).card ≤ 6 + (U a).card := by
    have hLC := hLClique a ha
    have hL2 := fiber_card_le_two hG hLC
    change (L a).card ≤ 2 at hL2
    have hUC := hU3 a ha
    have hPart := hFPart a
    by_cases hFull : (L a).card = 2
    · have hEmpty : (U a).card = 0 := by
        by_contra hPos
        obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hPos)
        obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < (L a).card by omega)
        exact four_clique_absurd hG (hPL hx).2.1.symm (hPL hy).2.1.symm (hLC hx hy hxy)
          (hPU hp).2.1 (hSeen ha hp hx) (hSeen ha hp hy)
      omega
    by_cases hOne : (L a).card = 1
    · have hSmall : (U a).card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        by_contra hxy
        obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (L a).card by omega)
        have hMiss : ¬ G.Adj x y := fun hEdge =>
          four_clique_absurd hG (hPU hx).2.1.symm (hPU hy).2.1.symm hEdge
            (hPL hz).2.1 (hSeen ha hx hz).symm (hSeen ha hy hz).symm
        rcases hPurePair ha hx hy hxy hMiss with hPure | hPure
        · exact (hPure a (hPU hx).2.1).2 ⟨z, (hSeen ha hx hz).symm, (hPL hz).2.1⟩
        · exact (hPure a (hPU hy).2.1).2 ⟨z, (hSeen ha hy hz).symm, (hPL hz).2.1⟩
      omega
    omega
  have hHighPrivate : (oneContact G C (H \ C)).card ≤ 11 := by
    have hSub : oneContact G C (H \ C) ⊆ H.erase u := by
      intro x hx
      obtain ⟨hxH, _⟩ := mem_sdiff.mp (mem_filter.mp hx).1
      refine mem_erase.mpr ⟨?_, hxH⟩
      intro h
      subst x
      have hOne : (C.filter (G.Adj u)).card = 1 := (mem_filter.mp hx).2
      rw [filter_eq_self.mpr (fun v hv => (hOld v hv).1), hC8] at hOne
      omega
    have hCard := card_le_card hSub
    rw [card_erase_of_mem hu, hH] at hCard
    exact hCard
  have hUSum : (∑ a ∈ C, (U a).card) = (oneContact G C (H \ C)).card :=
    sum_fiber_sizes G C (H \ C)
  have hFSum : (∑ a ∈ C, (F a).card) = (oneContact G C O).card := sum_fiber_sizes G C O
  have hSum := sum_le_sum (s := C) hWeight
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hC8] at hSum
  have hOrd := ordinary_private_card_add_degree_sum hC hDom
  change (∑ v ∈ C, G.degree v) + (oneContact G C O).card =
    2 * (67 - C.card) + ∑ v ∈ O, ((C.filter (G.Adj v)).card - 2) at hOrd
  have hCharge := single_le_sum (s := O) (f := fun v => (C.filter (G.Adj v)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huC⟩)
  rw [filter_eq_self.mpr (fun v hv => (hOld v hv).1), hC8] at hCharge
  have hDegreeCap (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hDegrees := sum_le_sum (s := C) (fun v _ => hDegreeCap v)
  simp only [sum_const, smul_eq_mul, hC8] at hDegrees
  omega

#print axioms ten_spokes_le_seven_of_twelve_highs

end
end Erdos151.Order67.ElevenHighThirteen
