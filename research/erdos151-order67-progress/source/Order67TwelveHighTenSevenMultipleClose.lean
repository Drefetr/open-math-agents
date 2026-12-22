import Order67TwelveHighTenSevenMultipleRows
import Order67TwelveHighTenSevenComplete
import Order67ResidualDensity
import Order67TenHighNineLedger

/-! Closing the branch with at least two seven-spoke highs at independence ten. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh
open TwelveHighUpper (low_contacts_drop_at_most_one omitted_of_positive_low_contacts)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem ten_width_three_impossible_of_grade_le_nine
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hWidth : (I ∩ H).card ≤ 3) : False := by
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten hG hNo14 hI
    (ordinary_local_of_maximum_independent hI (hI10.trans hAlpha.symm)) hI10
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCap := independent_bare_sum_high_low_cap (I := I) (r := 9) hLowGrade
    (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem ten_low_eight_meets_high_of_grade_le_nine
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9) {J : Finset (Fin 67)} {x : Fin 67}
    (hJ : G.IsIndepSet J) (hJ8 : J.card = 8) (hJL : J ⊆ lows H) (hxH : x ∈ H) :
    0 < ordinaryContacts G J x := by
  by_contra! hNo
  have hMiss (a : Fin 67) (ha : a ∈ J) : ¬ G.Adj x a := by
    intro hEdge
    have hPos : 0 < ordinaryContacts G J x := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hEdge⟩⟩
    omega
  let I := insert x J
  have hxJ : x ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 hxH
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
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hK10 : K.card = 10 := by rw [hStep.size, hI9]
    have hKWidth := step_high_bound (H := H) hStep
    exact ten_width_three_impossible_of_grade_le_nine hG hNo14 hAlpha hLowGrade hGrade
      hK hK10 (by omega)
  have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine hG hNo14 hI hLocal hI9
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCap := independent_bare_sum_high_low_cap (I := I) (r := 9) hLowGrade
    (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem ten_low_eight_high_holder_pair_enlarges
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ w ∉ H, bareDegree G w ≤ 5)
    (hGrade : ∀ w ∈ H, bareDegree G w ≤ 9)
    {J : Finset (Fin 67)} {v a x y : Fin 67}
    (hJ : G.IsIndepSet J) (hJ8 : J.card = 8) (hJL : J ⊆ lows H)
    (hRetain : 6 ≤ bareContacts G J v) (ha : a ∈ J)
    (hxH : x ∈ H) (hyH : y ∈ H)
    (hx : OrdinaryPrivateAt G J a x) (hy : OrdinaryPrivateAt G J a y)
    (hxy : x ≠ y) (hMiss : ¬ G.Adj x y) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 10 ∧ (I ∩ H).card = 4 ∧
      x ∈ I ∩ H ∧ y ∈ I ∩ H ∧ 4 ≤ bareContacts G (I \ H) v ∧
      (¬ Bare G v a → 5 ≤ bareContacts G (I \ H) v) := by
  let C := J.filter (Bare G v)
  have hC6 : 6 ≤ C.card := hRetain
  let K := insert x (insert y (J.erase a))
  obtain ⟨hK, hSize⟩ := swap_two hJ ha hx hy hxy hMiss
  change G.IsIndepSet K at hK
  change K.card = J.card + 1 at hSize
  have hK9 : K.card = 9 := by omega
  have hKSub : K ∩ H ⊆ {x, y} := by
    intro z hz
    obtain ⟨hzK, hzH⟩ := mem_inter.mp hz
    rcases mem_insert.mp hzK with rfl | hzK
    · exact mem_insert_self _ _
    rcases mem_insert.mp hzK with rfl | hzJ
    · exact mem_insert_of_mem (mem_singleton_self _)
    · exact ((mem_sdiff.mp (hJL (mem_of_mem_erase hzJ))).2 hzH).elim
  have hKWidth : (K ∩ H).card ≤ 2 := by simpa [hxy] using card_le_card hKSub
  have hSub : C.erase a ⊆ (K \ H).filter (Bare G v) := by
    intro z hz
    obtain ⟨hza, hzC⟩ := mem_erase.mp hz
    obtain ⟨hzJ, hzBare⟩ := mem_filter.mp hzC
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem
      (mem_erase.mpr ⟨hza, hzJ⟩)), (mem_sdiff.mp (hJL hzJ)).2⟩, hzBare⟩
  have hKept : (C.erase a).card ≤ bareContacts G (K \ H) v := card_le_card hSub
  have hCErase := pred_card_le_card_erase (s := C) (a := a)
  have hQK : 5 ≤ bareContacts G (K \ H) v := by omega
  have hvK := omitted_of_positive_low_contacts hK
    (by omega : 0 < bareContacts G (K \ H) v)
  have hNoLocal : ¬ OrdinaryLocal G K := by
    intro hLocal
    have hFloor : 52 ≤ effective G K := effective_floor_at_local_nine hG hNo14 hK hLocal hK9
    have hRaw := bareDegree_sum_eq_effective_add_excess hK
    change (∑ z ∈ K, bareDegree G z) = effective G K + _ at hRaw
    have hCap := independent_bare_sum_high_low_cap (I := K) (r := 9) hLowGrade
      (fun z hz => hGrade z (mem_inter.mp hz).2)
    have hPart := card_sdiff_add_card_inter K H
    have hSplit := bareContacts_partition (I := K) (H := H) (G := G) v
    have hCharge := single_le_sum (s := univ \ K) (f := fun z => bareContacts G K z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvK⟩)
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hK hNoLocal
  have hI10 : I.card = 10 := by rw [hStep.size, hK9]
  have hIWidth := step_high_bound (H := H) hStep
  have hLoss := low_contacts_drop_at_most_one (H := H) v hStep
  have hI4 : (I ∩ H).card = 4 := by
    by_contra! hNot
    exact ten_width_three_impossible_of_grade_le_nine hG hNo14 hAlpha hLowGrade hGrade
      hI hI10 (by omega)
  have hChain : EnlargementChain K I 1 := .step hStep.size hStep.lost (.refl I)
  have hCount := enlargement_chain_high_count (H := H) hChain
  have hNone : ((K ∩ H) \ I).card = 0 := by omega
  have hKeepHigh := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hNone)
  have hxI : x ∈ I ∩ H := mem_inter.mpr
    ⟨hKeepHigh (mem_inter.mpr ⟨mem_insert_self _ _, hxH⟩), hxH⟩
  have hyI : y ∈ I ∩ H := mem_inter.mpr
    ⟨hKeepHigh (mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), hyH⟩), hyH⟩
  refine ⟨I, hI, hI10, hI4, hxI, hyI, by omega, ?_⟩
  intro haNot
  have haC : a ∉ C := fun h => haNot (mem_filter.mp h).2
  rw [erase_eq_of_notMem haC] at hKept
  omega

open Classical in
private theorem ten_multiple_seven_spoke_low_eight_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hMany : 2 ≤ (H.filter (fun v => spokes G H v = 7)).card)
    {J : Finset (Fin 67)} {v : Fin 67} (hv : v ∈ H) (hv7 : spokes G H v = 7)
    (hJ : G.IsIndepSet J) (hJ8 : J.card = 8) (hJL : J ⊆ lows H)
    (hRetain : 6 ≤ bareContacts G J v) : False := by
  let C := J.filter (Bare G v)
  let O := univ \ J
  let F (a : Fin 67) := fiber G J O a
  let L (a : Fin 67) := fiber G J (lows H \ J) a
  let U (a : Fin 67) := fiber G J (H \ J) a
  have hC6 : 6 ≤ C.card := hRetain
  have hvJ : v ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 hv
  have hMeet {x : Fin 67} {K : Finset (Fin 67)}
      (hKL : K ⊆ lows H) (hK : G.IsIndepSet K) (hK8 : K.card = 8) (hxH : x ∈ H) :
      0 < ordinaryContacts G K x :=
    ten_low_eight_meets_high_of_grade_le_nine hG hNo14 hAlpha hLowGrade hGrade hK hK8 hKL hxH
  have hDom : ∀ x ∉ J, ∃ a ∈ J, G.Adj x a := by
    by_contra! hNo
    obtain ⟨x, hxJ, hMiss⟩ := hNo
    by_cases hxH : x ∈ H
    · obtain ⟨a, ha⟩ := card_pos.mp (hMeet hJL hJ hJ8 hxH)
      exact hMiss a (mem_filter.mp ha).1 (mem_filter.mp ha).2
    · have hKL : insert x J ⊆ lows H := insert_subset (mem_sdiff.mpr ⟨mem_univ x, hxH⟩) hJL
      have hK : G.IsIndepSet (insert x J : Finset (Fin 67)) := indep_insert_of_misses hJ hMiss
      have hK8 := ten_low_independence_le_eight_of_low_grades hG hNo14 hAlpha hLowGrade hK hKL
      rw [card_insert_of_notMem hxJ, hJ8] at hK8
      omega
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
  have hPL {a x : Fin 67} (hx : x ∈ L a) : OrdinaryPrivateAt G J a x :=
    fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hPU {a x : Fin 67} (hx : x ∈ U a) : OrdinaryPrivateAt G J a x :=
    fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hUH {a x : Fin 67} (hx : x ∈ U a) : x ∈ H :=
    (mem_sdiff.mp (mem_filter.mp hx).1).1
  have hSeen {a p z : Fin 67} (ha : a ∈ J) (hp : p ∈ U a) (hz : z ∈ L a) :
      G.Adj p z := by
    have hpHolder : p ∈ fiber G J H a := mem_filter.mpr ⟨hUH hp, (mem_filter.mp hp).2⟩
    exact low_holder_seen hJ hJL hJ8 ha hpHolder hz (fun _ hKL hK hK8 _ =>
      hMeet hKL hK hK8 (hUH hp))
  have hLClique (a : Fin 67) (ha : a ∈ J) : G.IsClique (L a : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hMiss
    obtain ⟨hK, hSize⟩ := swap_two hJ ha (hPL hx) (hPL hy) hxy hMiss
    have hKL : insert x (insert y (J.erase a)) ⊆ lows H :=
      insert_subset (mem_sdiff.mp (mem_filter.mp hx).1).1
        (insert_subset (mem_sdiff.mp (mem_filter.mp hy).1).1 ((erase_subset _ _).trans hJL))
    have hCap := ten_low_independence_le_eight_of_low_grades hG hNo14 hAlpha hLowGrade hK hKL
    omega
  let Pure := fun x => ∀ z, G.Adj x z → Bare G x z
  have hPair {a x y : Fin 67} (ha : a ∈ J) (hx : x ∈ U a) (hy : y ∈ U a)
      (hxy : x ≠ y) (hMiss : ¬ G.Adj x y) :
      Bare G v a ∧ (H.filter (fun z => spokes G H z = 7)).card = 2 ∧
      (Pure x ∨ Pure y) ∧
      (¬ Pure x → bareDegree G x = 9 ∧ spokes G H x = 4) ∧
      (¬ Pure y → bareDegree G y = 9 ∧ spokes G H y = 4) := by
    obtain ⟨I, hI, hI10, hI4, hxI, hyI, hLow, hIf⟩ :=
      ten_low_eight_high_holder_pair_enlarges hG hNo14 hAlpha hLowGrade hGrade
        hJ hJ8 hJL hRetain ha (hUH hx) (hUH hy) (hPU hx) (hPU hy) hxy hMiss
    obtain ⟨_, hQ4, hM2, hImpure, hPurePair⟩ :=
      ten_multiple_seven_spoke_width_four_profile hG hNo14 hAlpha hLowGrade hH hSpokes hGrade
        hMany hI hI10 hv hv7 (by omega) hLow
    have haBare : Bare G v a := by
      by_contra hNot
      have hMore := hIf hNot
      omega
    exact ⟨haBare, hM2, hPurePair x hxI y hyI hxy, hImpure x hxI, hImpure y hyI⟩
  have hNoTriple (a : Fin 67) (ha : a ∈ J) (T : Finset (Fin 67)) (hTSub : T ⊆ U a)
      (hT3 : T.card = 3) : ¬ G.IsIndepSet T := by
    intro hT
    let I := J.erase a ∪ T
    have hI : G.IsIndepSet I := by
      intro x hx y hy hxy hEdge
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hJ (mem_of_mem_erase hx) (mem_of_mem_erase hy) hxy hEdge
      · exact (hPU (hTSub hy)).2.2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx) hEdge.symm
      · exact (hPU (hTSub hx)).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy) hEdge
      · exact hT hx hy hxy hEdge
    have hDis : Disjoint (J.erase a) T := Finset.disjoint_left.mpr fun z hz hzT =>
      (hPU (hTSub hzT)).1 (mem_of_mem_erase hz)
    have hI10 : I.card = 10 := by
      change (J.erase a ∪ T).card = 10
      rw [card_union_of_disjoint hDis, card_erase_of_mem ha, hJ8, hT3]
    have hISub : I ∩ H ⊆ T := by
      intro z hz
      obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
      rcases mem_union.mp hzI with hzJ | hzT
      · exact ((mem_sdiff.mp (hJL (mem_of_mem_erase hzJ))).2 hzH).elim
      · exact hzT
    have hWidth := card_le_card hISub
    exact ten_width_three_impossible_of_grade_le_nine hG hNo14 hAlpha hLowGrade hGrade
      hI hI10 (by omega)
  have hPureMiss {a x y : Fin 67} (hx : x ∈ U a) (hy : y ∈ U a)
      (hPure : Pure x) : ¬ G.Adj x y := by
    intro hEdge
    exact (hPure a (hPU hx).2.1).2 ⟨y, hEdge.symm, (hPU hy).2.1⟩
  have hUCap (a : Fin 67) (ha : a ∈ J) : (U a).card ≤ 2 := by
    by_contra! hManyU
    obtain ⟨x, hx, y, hy, hxy, hMiss⟩ :
        ∃ x ∈ U a, ∃ y ∈ U a, x ≠ y ∧ ¬ G.Adj x y := by
      by_contra! hClique
      have hCliq : G.IsClique (U a : Set (Fin 67)) := hClique
      have hCap := fiber_card_le_two hG hCliq
      change (U a).card ≤ 2 at hCap
      omega
    obtain ⟨p, hp, hPure⟩ : ∃ p ∈ U a, Pure p := by
      rcases (hPair ha hx hy hxy hMiss).2.2.1 with h | h
      · exact ⟨x, hx, h⟩
      · exact ⟨y, hy, h⟩
    have hRem := card_erase_of_mem hp
    obtain ⟨q, hq, r, hr, hqr⟩ := one_lt_card.mp (show 1 < ((U a).erase p).card by omega)
    have hqU := mem_of_mem_erase hq
    have hrU := mem_of_mem_erase hr
    have hpq := hPureMiss hp hqU hPure
    have hpr := hPureMiss hp hrU hPure
    have hQr : G.Adj q r := by
      by_contra hNo
      let T : Finset (Fin 67) := {p, q, r}
      have hT3 : T.card = 3 := by
        simp [T, hqr, (ne_of_mem_erase hq).symm, (ne_of_mem_erase hr).symm]
      have hR : G.IsIndepSet ({r} : Finset (Fin 67)) := by simp
      have hQR : G.IsIndepSet (insert q {r} : Finset (Fin 67)) :=
        indep_insert_of_misses hR (fun z hz => (mem_singleton.mp hz).symm ▸ hNo)
      have hT : G.IsIndepSet T := indep_insert_of_misses hQR (by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hpq
        · rw [mem_singleton.mp hz]
          exact hpr)
      exact hNoTriple a ha T (insert_subset hp (insert_subset hqU (singleton_subset_iff.mpr hrU)))
        hT3 hT
    have hQImpure : ¬ Pure q := fun h => hPureMiss hqU hrU h hQr
    have hRImpure : ¬ Pure r := fun h => hPureMiss hrU hqU h hQr.symm
    obtain ⟨haBare, hM2, _, _, hQ⟩ := hPair ha hp hqU (ne_of_mem_erase hq).symm hpq
    obtain ⟨hq9, hq4⟩ := hQ hQImpure
    obtain ⟨hr9, hr4⟩ := (hPair ha hp hrU (ne_of_mem_erase hr).symm hpr).2.2.2.2 hRImpure
    exact ten_multiple_seven_spoke_no_adjacent_grade_nine_four_spoke_holders hG hNo14 hAlpha
      hLowGrade hH hSpokes hGrade hM2 hv hv7 haBare (hUH hqU) (hUH hrU) hq9 hr9 hq4 hr4
      (hPU hqU).2.1 (hPU hrU).2.1 hQr
  have hSlot (a : Fin 67) (ha : a ∈ J) : (F a).card ≤ 2 := by
    have hLC := hLClique a ha
    have hL2 := fiber_card_le_two hG hLC
    change (L a).card ≤ 2 at hL2
    have hU2 := hUCap a ha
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
        rcases (hPair ha hx hy hxy hMiss).2.2.1 with hPure | hPure
        · exact (hPure a (hPU hx).2.1).2 ⟨z, (hSeen ha hx hz).symm, (hPL hz).2.1⟩
        · exact (hPure a (hPU hy).2.1).2 ⟨z, (hSeen ha hy hz).symm, (hPL hz).2.1⟩
      omega
    omega
  have hSlots := sum_le_sum (s := J) hSlot
  simp only [sum_const, smul_eq_mul, hJ8] at hSlots
  have hFSum : (∑ a ∈ J, (F a).card) = (oneContact G J O).card := sum_fiber_sizes G J O
  have hLedger := ordinary_private_card_add_degree_sum hJ hDom
  change (∑ w ∈ J, G.degree w) + (oneContact G J O).card =
    2 * (67 - J.card) + ∑ w ∈ O, ((J.filter (G.Adj w)).card - 2) at hLedger
  have hCharge := single_le_sum (s := O) (f := fun w => (J.filter (G.Adj w)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvJ⟩)
  have hCenter : C.card ≤ ordinaryContacts G J v := by
    apply card_le_card
    intro w hw
    obtain ⟨hwJ, hwBare⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hwJ, hwBare.1⟩
  change ordinaryContacts G J v - 2 ≤ _ at hCharge
  have hDegreeCap (w : Fin 67) : G.degree w ≤ 13 := by
    simpa using hNo14 (G.neighborFinset w)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG w)
  have hDegree := sum_le_sum (s := J) (fun w _ => hDegreeCap w)
  simp only [sum_const, smul_eq_mul, hJ8] at hDegree
  omega

open Classical in
private theorem twelve_high_independent_triple_of_nine (hG : G.CliqueFree 4)
    {W : Finset (Fin 67)} (hSize : 9 ≤ W.card) :
    ∃ T ⊆ W, G.IsIndepSet T ∧ T.card = 3 := by
  by_contra hAbsent
  have hTri : (Gᶜ).CliqueFreeOn (W : Set (Fin 67)) 3 := by
    intro T hSub hCl
    exact hAbsent ⟨T, coe_subset.mp hSub,
      by simpa only [isClique_compl] using hCl.1, hCl.2⟩
  have hSmall := card_le_eight_of_triangle_free_on (G := Gᶜ) ramseyThreeFourOnNine
    (by simpa using hG) hTri
  omega

open Classical in
theorem ten_twelve_high_seven_spoke_impossible_of_retained_low_eights_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9) {v : Fin 67}
    (hv : v ∈ H) (hv7 : spokes G H v = 7)
    (hExclude : ∀ {J : Finset (Fin 67)}, G.IsIndepSet J → J.card = 8 → J ⊆ lows H →
      6 ≤ bareContacts G J v → False) : False := by
  let C := (lows H).filter (Bare G v)
  let W := lows H \ C
  have hC7 : C.card = 7 := hv7
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) v
  have hOld (w : Fin 67) (hw : w ∈ C) : Bare G v w := (mem_filter.mp hw).2
  have hNo : ¬ enlargesIn G C (lows H) := by
    rintro ⟨J, hJL, hJ, hSize, hLost⟩
    have hJ8 : J.card = 8 := by omega
    have hCut := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ J.filter (Bare G v) := fun w hw =>
      mem_filter.mpr ⟨(mem_inter.mp hw).2, hOld w (mem_inter.mp hw).1⟩
    have hKeep : (C ∩ J).card ≤ bareContacts G J v := card_le_card hSub
    exact hExclude hJ hJ8 hJL (by omega)
  obtain ⟨hDom, hClique⟩ := induced_local_of_no_enlargement hC hCL hNo
  have hPrivate : (oneContact G C W).card ≤ 14 := by
    rw [← sum_fiber_sizes]
    simpa [hC7] using sum_le_sum (s := C) (fun a ha => fiber_card_le_two hG (hClique a ha))
  have hL55 : (lows H).card = 55 := by simp [lows, card_sdiff, hH]
  have hInc := induced_incidence_bound hC hCL hDom
  change 2 * ((lows H).card - C.card) ≤
    (∑ a ∈ C, ordinaryContacts G (lows H) a) + (oneContact G C W).card at hInc
  have hDegreeCap (w : Fin 67) : G.degree w ≤ 13 := by
    simpa using hNo14 (G.neighborFinset w)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG w)
  have hDegree := sum_le_sum (s := C) (fun w _ => hDegreeCap w)
  simp only [sum_const, smul_eq_mul, hC7] at hDegree
  have hTogether : (∑ a ∈ C, ordinaryContacts G (lows H) a) +
      (∑ w ∈ H, ordinaryContacts G C w) = ∑ a ∈ C, G.degree a := by
    rw [← sum_ordinary_contacts_comm C H, ← sum_add_distrib]
    exact sum_congr rfl (fun a _ => ordinary_degree_high_low_partition G H a)
  have hCenter : ordinaryContacts G C v = 7 := by
    change (C.filter (G.Adj v)).card = 7
    rw [filter_eq_self.mpr (fun w hw => (hOld w hw).1), hC7]
  let R := H.erase v
  let Touched := R.filter (fun w => 0 < ordinaryContacts G C w)
  let Missed := R.filter (fun w => ¬ 0 < ordinaryContacts G C w)
  have hErase := sum_erase_add H (ordinaryContacts G C) hv
  change (∑ w ∈ R, ordinaryContacts G C w) + ordinaryContacts G C v = _ at hErase
  have hR2 : (∑ w ∈ R, ordinaryContacts G C w) ≤ 2 := by omega
  have hTouched : Touched.card ≤ 2 := by
    have hEach (w : Fin 67) (hw : w ∈ Touched) : 1 ≤ ordinaryContacts G C w := by
      exact (mem_filter.mp hw).2
    have hSum := sum_le_sum (s := Touched) hEach
    simp only [sum_const, smul_eq_mul, mul_one] at hSum
    have hSub := sum_le_sum_of_subset_of_nonneg (f := ordinaryContacts G C)
      (filter_subset (fun w => 0 < ordinaryContacts G C w) R) (fun _ _ _ => Nat.zero_le _)
    change (∑ w ∈ Touched, ordinaryContacts G C w) ≤ _ at hSub
    omega
  have hMiss9 : 9 ≤ Missed.card := by
    have hCut := card_filter_add_card_filter_not (s := R) (fun w => 0 < ordinaryContacts G C w)
    change Touched.card + Missed.card = R.card at hCut
    have hR11 : R.card = 11 := by
      change (H.erase v).card = 11
      rw [card_erase_of_mem hv, hH]
    omega
  obtain ⟨T, hTSub, hT, hT3⟩ := twelve_high_independent_triple_of_nine hG hMiss9
  have hTH : T ⊆ H := fun w hw =>
    mem_of_mem_erase (mem_filter.mp (hTSub hw)).1
  have hMisses (w : Fin 67) (hw : w ∈ T) (a : Fin 67) (ha : a ∈ C) : ¬ G.Adj w a := by
    intro hEdge
    exact (mem_filter.mp (hTSub hw)).2 (card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hEdge⟩⟩)
  let I := C ∪ T
  have hI : G.IsIndepSet I := by
    intro x hx y hy hxy hEdge
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hC hx hy hxy hEdge
    · exact hMisses y hy x hx hEdge.symm
    · exact hMisses x hx y hy hEdge
    · exact hT hx hy hxy hEdge
  have hDis : Disjoint C T := Finset.disjoint_left.mpr (fun w hwC hwT =>
    (mem_sdiff.mp (hCL hwC)).2 (hTH hwT))
  have hI10 : I.card = 10 := by
    change (C ∪ T).card = 10
    rw [card_union_of_disjoint hDis, hC7, hT3]
  have hISub : I ∩ H ⊆ T := by
    intro w hw
    obtain ⟨hwI, hwH⟩ := mem_inter.mp hw
    rcases mem_union.mp hwI with hwC | hwT
    · exact ((mem_sdiff.mp (hCL hwC)).2 hwH).elim
    · exact hwT
  exact ten_width_three_impossible_of_grade_le_nine hG hNo14 hAlpha hLowGrade hGrade
    hI hI10 ((card_le_card hISub).trans_eq hT3)

open Classical in
theorem ten_twelve_high_at_most_one_seven_spoke_high_of_grade_le_nine
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9) :
    (H.filter (fun v => spokes G H v = 7)).card ≤ 1 := by
  by_contra! hMany
  let M := H.filter (fun v => spokes G H v = 7)
  obtain ⟨v, hvM⟩ := card_pos.mp (show 0 < M.card by
    change 1 < M.card at hMany
    omega)
  obtain ⟨hv, hv7⟩ := mem_filter.mp hvM
  exact ten_twelve_high_seven_spoke_impossible_of_retained_low_eights_impossible
    hG hNo14 hAlpha hLowGrade hH hGrade hv hv7 fun hJ hJ8 hJL hRetain =>
      ten_multiple_seven_spoke_low_eight_impossible hG hNo14 hAlpha hLowGrade hH hSpokes
        hGrade (by omega) hv hv7 hJ hJ8 hJL hRetain

open Classical in
theorem ten_twelve_high_at_most_one_seven_spoke_high
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) :
    (H.filter (fun v => spokes G H v = 7)).card ≤ 1 := by
  by_contra! hMany
  obtain ⟨v, hvM⟩ := card_pos.mp (show 0 < (H.filter (fun v => spokes G H v = 7)).card by omega)
  obtain ⟨hv, hv7⟩ := mem_filter.mp hvM
  have hGrade := ten_twelve_high_no_grade_ten_if_seven_spokes hG hNo14 hAlpha hLowGrade hH
    hSpokes hv hv7
  have hAtMost := ten_twelve_high_at_most_one_seven_spoke_high_of_grade_le_nine hG hNo14
    hAlpha hLowGrade hH hSpokes (fun w _ => hGrade w)
  omega

#print axioms ten_twelve_high_at_most_one_seven_spoke_high
#print axioms ten_low_eight_high_holder_pair_enlarges
#print axioms ten_twelve_high_seven_spoke_impossible_of_retained_low_eights_impossible

end
end Erdos151.Order67.ElevenHighThirteen
