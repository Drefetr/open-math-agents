import Order67TwelveHighTenSevenSoleRows
import Order67TwelveHighTenSevenMultipleClose

/-! Private holders cannot fill the low slots near the sole seven-spoke high. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem ten_sole_seven_spoke_low_eight_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {J : Finset (Fin 67)} {v : Fin 67} (hv : v ∈ H) (hv7 : spokes G H v = 7)
    (hUnique : ∀ w ∈ H, spokes G H w = 7 → w = v)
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
  let Good := fun w => ∀ a ∉ H, G.Adj w a → Bare G w a
  have hLow {a : Fin 67} (ha : a ∈ J) : a ∉ H := (mem_sdiff.mp (hJL ha)).2
  have hPair {a x y : Fin 67} (ha : a ∈ J) (hx : x ∈ U a) (hy : y ∈ U a)
      (hxy : x ≠ y) (hMiss : ¬ G.Adj x y) :
      ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 10 ∧ (I ∩ H).card = 4 ∧
        x ∈ I ∩ H ∧ y ∈ I ∩ H ∧ 4 ≤ bareContacts G (I \ H) v ∧ (Good x ∨ Good y) ∧
        (¬ Good x → bareDegree G x = 8 ∧ spokes G H x ≤ 5) ∧
        (¬ Good y → bareDegree G y = 8 ∧ spokes G H y ≤ 5) := by
    obtain ⟨I, hI, hI10, hI4, hxI, hyI, hKeep, _⟩ :=
      ten_low_eight_high_holder_pair_enlarges hG hNo14 hAlpha hLowGrade hGrade
        hJ hJ8 hJL hRetain ha (hUH hx) (hUH hy) (hPU hx) (hPU hy) hxy hMiss
    obtain ⟨_, hBareBudget, _, hProfile⟩ :=
      ten_sole_seven_spoke_width_four_profile hG hNo14 hAlpha hLowGrade hH hSpokes hGrade
        hv hv7 hUnique hI hI10 (by omega) hKeep
    have hX (h : ¬ Good x) : bareDegree G x = 8 ∧ spokes G H x ≤ 5 :=
      ⟨(hProfile x hxI h).1, (hProfile x hxI h).2.1⟩
    have hY (h : ¬ Good y) : bareDegree G y = 8 ∧ spokes G H y ≤ 5 :=
      ⟨(hProfile y hyI h).1, (hProfile y hyI h).2.1⟩
    refine ⟨I, hI, hI10, hI4, hxI, hyI, hKeep, ?_, hX, hY⟩
    by_contra hBoth
    have hx8 := (hX (fun h => hBoth (Or.inl h))).1
    have hy8 := (hY (fun h => hBoth (Or.inr h))).1
    have hSub : insert x ({y} : Finset (Fin 67)) ⊆ I ∩ H :=
      insert_subset hxI (singleton_subset_iff.mpr hyI)
    have hTwo := sum_le_sum_of_subset_of_nonneg (f := fun w => 9 - bareDegree G w) hSub
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (show x ∉ ({y} : Finset (Fin 67)) by simpa using hxy), sum_singleton] at hTwo
    omega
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
  have hGoodMiss {a p q : Fin 67} (ha : a ∈ J) (hp : p ∈ U a) (hq : q ∈ U a)
      (hGood : Good p) : ¬ G.Adj p q := by
    intro hEdge
    exact (hGood a (hLow ha) (hPU hp).2.1).2 ⟨q, hEdge.symm, (hPU hq).2.1⟩
  have hOversized (a : Fin 67) (ha : a ∈ J) (hLarge : 2 < (F a).card) :
      (F a).card = 3 ∧ ∃ p ∈ U a, ∃ x ∈ U a, ∃ y ∈ U a,
        Good p ∧ G.Adj x y ∧
          bareDegree G x = 8 ∧ bareDegree G y = 8 ∧
          spokes G H x ≤ 5 ∧ spokes G H y ≤ 5 := by
    have hLC := hLClique a ha
    have hL2 := fiber_card_le_two hG hLC
    change (L a).card ≤ 2 at hL2
    have hPart := hFPart a
    have hL0 : (L a).card = 0 := by
      by_contra hPos
      obtain ⟨q, hq⟩ := card_pos.mp (Nat.pos_of_ne_zero hPos)
      by_cases hFull : (L a).card = 2
      · obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (U a).card by omega)
        obtain ⟨z, hz, w, hw, hzw⟩ := one_lt_card.mp (show 1 < (L a).card by omega)
        exact four_clique_absurd hG (hPL hz).2.1.symm (hPL hw).2.1.symm (hLC hz hw hzw)
          (hPU hp).2.1 (hSeen ha hp hz) (hSeen ha hp hw)
      · obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < (U a).card by omega)
        have hMiss : ¬ G.Adj x y := fun hEdge =>
          four_clique_absurd hG (hPU hx).2.1.symm (hPU hy).2.1.symm hEdge
            (hPL hq).2.1 (hSeen ha hx hq).symm (hSeen ha hy hq).symm
        obtain ⟨_, _, _, _, _, _, _, hGood, _, _⟩ := hPair ha hx hy hxy hMiss
        rcases hGood with hGood | hGood
        · exact (hGood a (hLow ha) (hPU hx).2.1).2 ⟨q, (hSeen ha hx hq).symm, (hPL hq).2.1⟩
        · exact (hGood a (hLow ha) (hPU hy).2.1).2 ⟨q, (hSeen ha hy hq).symm, (hPL hq).2.1⟩
    obtain ⟨q, hq, r, hr, hqr, hMiss⟩ :
        ∃ q ∈ U a, ∃ r ∈ U a, q ≠ r ∧ ¬ G.Adj q r := by
      by_contra! hClique
      have hCliq : G.IsClique (U a : Set (Fin 67)) := hClique
      have hCap := fiber_card_le_two hG hCliq
      change (U a).card ≤ 2 at hCap
      omega
    obtain ⟨_, _, _, _, _, _, _, hSomeGood, _, _⟩ := hPair ha hq hr hqr hMiss
    obtain ⟨p, hp, hGood⟩ : ∃ p ∈ U a, Good p := by
      rcases hSomeGood with h | h
      · exact ⟨q, hq, h⟩
      · exact ⟨r, hr, h⟩
    let R := (U a).erase p
    have hRCard := card_erase_of_mem hp
    change R.card = (U a).card - 1 at hRCard
    have hRestClique : G.IsClique (R : Set (Fin 67)) := by
      intro x hx y hy hxy
      have hxU := mem_of_mem_erase hx
      have hyU := mem_of_mem_erase hy
      by_contra hNo
      let T : Finset (Fin 67) := {p, x, y}
      have hT3 : T.card = 3 := by
        simp [T, hxy, (ne_of_mem_erase hx).symm, (ne_of_mem_erase hy).symm]
      have hSingle : G.IsIndepSet ({y} : Finset (Fin 67)) := by simp
      have hXY : G.IsIndepSet (insert x {y} : Finset (Fin 67)) :=
        indep_insert_of_misses hSingle (fun z hz => (mem_singleton.mp hz).symm ▸ hNo)
      have hT : G.IsIndepSet T := indep_insert_of_misses hXY (by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hGoodMiss ha hp hxU hGood
        · rw [mem_singleton.mp hz]
          exact hGoodMiss ha hp hyU hGood)
      exact hNoTriple a ha T (insert_subset hp (insert_subset hxU (singleton_subset_iff.mpr hyU)))
        hT3 hT
    have hR2 : R.card ≤ 2 := by
      by_contra! hR3
      obtain ⟨T, hTR, hT3⟩ := exists_subset_card_eq (show 3 ≤ R.card by omega)
      have hTC : G.IsNClique 3 T := ⟨hRestClique.subset (coe_subset.mpr hTR), hT3⟩
      exact hG _ (hTC.insert (a := a) fun w hw => (hPU (mem_of_mem_erase (hTR hw))).2.1.symm)
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < R.card by omega)
    have hxU := mem_of_mem_erase hx
    have hyU := mem_of_mem_erase hy
    have hEdge := hRestClique hx hy hxy
    have hxBad : ¬ Good x := fun h => hGoodMiss ha hxU hyU h hEdge
    have hyBad : ¬ Good y := fun h => hGoodMiss ha hyU hxU h hEdge.symm
    obtain ⟨_, _, _, _, _, _, _, _, _, hxProfile⟩ :=
      hPair ha hp hxU (ne_of_mem_erase hx).symm (hGoodMiss ha hp hxU hGood)
    obtain ⟨_, _, _, _, _, _, _, _, _, hyProfile⟩ :=
      hPair ha hp hyU (ne_of_mem_erase hy).symm (hGoodMiss ha hp hyU hGood)
    obtain ⟨hx8, hx5⟩ := hxProfile hxBad
    obtain ⟨hy8, hy5⟩ := hyProfile hyBad
    exact ⟨by omega, p, hp, x, hxU, y, hyU, hGood, hEdge, hx8, hy8, hx5, hy5⟩
  have hSlotsLower : 18 ≤ ∑ a ∈ J, (F a).card := by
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
  let W := J.filter (fun a => 2 < (F a).card)
  have hSlots (a : Fin 67) (ha : a ∈ J) : (F a).card ≤ 2 + if 2 < (F a).card then 1 else 0 := by
    split
    · rename_i hLarge
      have hThree := (hOversized a ha hLarge).1
      omega
    · omega
  have hSumSlots := sum_le_sum (s := J) hSlots
  rw [sum_add_distrib] at hSumSlots
  simp only [← sum_filter, sum_const, smul_eq_mul, hJ8, mul_one] at hSumSlots
  change (∑ a ∈ J, (F a).card) ≤ 16 + W.card at hSumSlots
  obtain ⟨a, haW, b, hbW, hab⟩ := one_lt_card.mp (show 1 < W.card by omega)
  obtain ⟨ha, haLarge⟩ := mem_filter.mp haW
  obtain ⟨hb, hbLarge⟩ := mem_filter.mp hbW
  obtain ⟨_, p, hp, x, hx, y, hy, hGood, hxy, hx8, hy8, hx5, hy5⟩ := hOversized a ha haLarge
  obtain ⟨_, _, _, r, hr, s, hs, _, hrs, hr8, hs8, hr5, hs5⟩ := hOversized b hb hbLarge
  have hpx : p ≠ x := fun h => hGoodMiss ha hx hy (h ▸ hGood) hxy
  obtain ⟨I, hI, hI10, hI4, hpI, hxI, hKeep, _, _, _⟩ :=
    hPair ha hp hx hpx (hGoodMiss ha hp hx hGood)
  obtain ⟨hp9, hp6, hOthers, hSat⟩ :=
    ten_sole_seven_spoke_adjacent_grade_eight_holders_rotation hG hNo14 hAlpha
      hLowGrade hH hSpokes hGrade hv hv7 hUnique (hLow ha) hI hI10 (by omega) hKeep
      hpI hxI (hUH hy) (hGood a (hLow ha) (hPU hp).2.1) (hPU hx).2.1 (hPU hy).2.1
      hxy hx8 hy8 hx5 hy5
  have hSep {z : Fin 67} (hzA : z ∈ U a) (hzB : z ∈ U b) : False :=
    hab (singleton_inj.mp ((mem_filter.mp hzA).2.symm.trans (mem_filter.mp hzB).2))
  have hNotIn {z : Fin 67} (hzB : z ∈ U b) (hz8 : bareDegree G z = 8) : z ∉ I := by
    intro hzI
    have hNe : z ≠ x := fun h => hSep (h.symm ▸ hx) hzB
    have hz9 := hOthers z (mem_inter.mpr ⟨hzI, hUH hzB⟩) hNe
    omega
  have hSaturate {z : Fin 67} (hzB : z ∈ U b) (hz8 : bareDegree G z = 8)
      (hz5 : spokes G H z ≤ 5) : 2 ≤ bareContacts G (I ∩ H) z := by
    have hzV : z ≠ v := fun h => (show spokes G H z ≠ 7 by omega) (h.symm ▸ hv7)
    have hzY : z ≠ y := fun h => hSep (h.symm ▸ hy) hzB
    exact hSat z (mem_erase.mpr ⟨hzV, mem_sdiff.mpr ⟨hUH hzB, hNotIn hzB hz8⟩⟩) hzY
  have hR := hSaturate hr hr8 hr5
  have hS := hSaturate hs hs8 hs5
  let K := I ∩ H
  let T₁ := K.filter (Bare G r)
  let T₂ := K.filter (Bare G s)
  have hSubset (z : Fin 67) (hzH : z ∈ H) (hz8 : bareDegree G z = 8) :
      K.filter (Bare G z) ⊆ K.erase p := by
    intro w hw
    obtain ⟨hwK, hzw⟩ := mem_filter.mp hw
    refine mem_erase.mpr ⟨?_, hwK⟩
    intro h
    subst w
    have hpz : Bare G p z := ⟨hzw.1.symm, fun ⟨u, hup, huz⟩ => hzw.2 ⟨u, huz, hup⟩⟩
    have hz9 := (ten_sole_seven_spoke_six_spoke_grade_nine_mate_profile hG hNo14 hAlpha
      hLowGrade hH hSpokes hGrade hv hv7 hUnique (mem_inter.mp hpI).2 hp6 hp9 hzH hpz).1
    omega
  have hDis : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun w hw₁ hw₂ =>
    (mem_filter.mp hw₁).2.2 ⟨s, hrs.symm, (mem_filter.mp hw₂).2.1⟩
  have hTotal := card_le_card (union_subset (hSubset r (hUH hr) hr8) (hSubset s (hUH hs) hs8))
  change (T₁ ∪ T₂).card ≤ (K.erase p).card at hTotal
  rw [card_union_of_disjoint hDis, card_erase_of_mem hpI, hI4] at hTotal
  change 2 ≤ T₁.card at hR
  change 2 ≤ T₂.card at hS
  omega

open Classical in
theorem ten_twelve_high_spokes_le_six
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ w ∉ H, bareDegree G w ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) {v : Fin 67} (hv : v ∈ H) :
    spokes G H v ≤ 6 := by
  by_contra! h7
  have hv7 : spokes G H v = 7 := by have := hSpokes v hv; omega
  have hCount := ten_twelve_high_at_most_one_seven_spoke_high hG hNo14 hAlpha hLowGrade hH hSpokes
  have hUnique (w : Fin 67) (hw : w ∈ H) (hw7 : spokes G H w = 7) : w = v :=
    card_le_one.mp hCount w (mem_filter.mpr ⟨hw, hw7⟩) v (mem_filter.mpr ⟨hv, hv7⟩)
  have hGrade := ten_twelve_high_no_grade_ten_if_seven_spokes hG hNo14 hAlpha hLowGrade
    hH hSpokes hv hv7
  exact ten_twelve_high_seven_spoke_impossible_of_retained_low_eights_impossible hG hNo14
    hAlpha hLowGrade hH (fun w _ => hGrade w) hv hv7 fun hJ hJ8 hJL hKeep =>
      ten_sole_seven_spoke_low_eight_impossible hG hNo14 hAlpha hLowGrade hH hSpokes
        (fun w _ => hGrade w) hv hv7 hUnique hJ hJ8 hJL hKeep

#print axioms ten_sole_seven_spoke_low_eight_impossible
#print axioms ten_twelve_high_spokes_le_six

end
end Erdos151.Order67.ElevenHighThirteen
