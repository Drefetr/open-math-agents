import Order67TwelveHighTenSevenGeometry
import Order67PrivateGroups

/-! Private capacity at a pure mate of a seven-spoke high. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem ten_twelve_high_seven_spoke_pure_mate_profile
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H) (hv7 : spokes G H v = 7)
    (hvu : Bare G v u) (hPure : ∀ z, G.Adj u z → Bare G u z) :
    let A := insert u ((lows H).filter (Bare G v))
    6 ≤ spokes G H u ∧ (spokes G H u = 6 →
      bareDegree G u = 9 ∧ ∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ x ≠ v ∧ y ≠ v ∧
        OrdinaryPrivateAt G A u x ∧ OrdinaryPrivateAt G A u y ∧
        ∀ w ∈ H, Bare G u w → w = v ∨ w = x ∨ w = y) := by
  dsimp only
  let C := (lows H).filter (Bare G v)
  let A := insert u C
  have hC7 : C.card = 7 := hv7
  have hCL : C ⊆ lows H := filter_subset _ _
  have huC : u ∉ C := fun hx => (mem_sdiff.mp (hCL hx)).2 hu
  have hA8 : A.card = 8 := by
    change (insert u C).card = 8
    rw [card_insert_of_notMem huC, hC7]
  have hOld (x : Fin 67) (hx : x ∈ A) : Bare G v x := by
    rcases mem_insert.mp hx with rfl | hxC
    · exact hvu
    · exact (mem_filter.mp hxC).2
  have hSub : A ⊆ univ.filter (Bare G v) :=
    fun x hx => mem_filter.mpr ⟨mem_univ x, hOld x hx⟩
  have hB8 : bareDegree G v = 8 := by
    have hCap := ten_seven_spoke_grade_le_eight_of_twelve_highs hG hNo14 hAlpha hLowGrade hH hv hv7
    have hCount : A.card ≤ bareDegree G v := card_le_card hSub
    omega
  have hAEq : A = univ.filter (Bare G v) := by
    apply eq_of_subset_of_card_le hSub
    change bareDegree G v ≤ A.card
    omega
  have hvA : v ∉ A := fun h => (hOld v h).1.ne rfl
  have huA : u ∈ A := mem_insert_self _ _
  have hA : G.IsIndepSet A := (bareNeighbors_independent G univ v).mono (coe_subset.mpr hSub)
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) v
  have hDom : ∀ z ∉ A, ∃ a ∈ A, G.Adj z a := by
    rw [hAEq]
    exact ten_seven_spoke_bare_neighborhood_dominates hG hNo14 hAlpha hLowGrade hH
      hSpokes hv hB8 hv7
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
  have hLPrivate {a z : Fin 67} (hz : z ∈ L a) : OrdinaryPrivateAt G A a z :=
    fiber_private hz (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hz).1).1).2
  have hUPrivate {a z : Fin 67} (hz : z ∈ U a) : OrdinaryPrivateAt G A a z :=
    fiber_private hz (mem_sdiff.mp (mem_inter.mp (mem_filter.mp hz).1).1).2
  have hLCap (a : Fin 67) (ha : a ∈ C) : (L a).card ≤ 2 := by
    apply fiber_card_le_two hG
    intro x hx y hy hxy
    have haA : a ∈ A := mem_insert_of_mem ha
    have hxL := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have hyL := (mem_sdiff.mp (mem_filter.mp hy).1).2
    have hxP := hLPrivate hx
    have hyP := hLPrivate hy
    rw [hAEq] at haA hxP hyP
    exact ten_seven_spoke_low_private_pair_adjacent hG hNo14 hAlpha hLowGrade hB8 hv7
      haA hxP hyP hxL hyL hxy
  have hUCap : (F u).card ≤ 2 := by
    by_contra! hMany
    obtain ⟨T, hTF, hT3⟩ := exists_subset_card_eq (show 3 ≤ (F u).card by omega)
    let I := C ∪ T
    have hTSub : T ⊆ univ.filter (Bare G u) := fun z hz =>
      mem_filter.mpr ⟨mem_univ z, hPure z (hFPrivate (hTF hz)).2.1.symm⟩
    have hT : G.IsIndepSet T :=
      (bareNeighbors_independent G univ u).mono (coe_subset.mpr hTSub)
    have hMiss (x : Fin 67) (hx : x ∈ T) (y : Fin 67) (hy : y ∈ C) : ¬ G.Adj x y :=
      (hFPrivate (hTF hx)).2.2 y (mem_insert_of_mem hy) (fun h => huC (h ▸ hy))
    have hI : G.IsIndepSet I := by
      intro x hx y hy hxy hEdge
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hC hx hy hxy hEdge
      · exact hMiss y hy x hx hEdge.symm
      · exact hMiss x hx y hy hEdge
      · exact hT hx hy hxy hEdge
    have hDis : Disjoint C T := Finset.disjoint_left.mpr (fun z hzC hzT =>
      (hFPrivate (hTF hzT)).1 (mem_insert_of_mem hzC))
    have hI10 : I.card = 10 := by
      change (C ∪ T).card = 10
      rw [card_union_of_disjoint hDis, hC7, hT3]
    have hISub : I ∩ H ⊆ T := by
      intro z hz
      obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
      rcases mem_union.mp hzI with hzC | hzT
      · exact ((mem_sdiff.mp (hCL hzC)).2 hzH).elim
      · exact hzT
    have hCSub : C ⊆ (I \ H).filter (Bare G v) := fun z hz =>
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left T hz, (mem_sdiff.mp (hCL hz)).2⟩,
        hOld z (mem_insert_of_mem hz)⟩
    have hWidth := card_le_card hISub
    have hKeep : C.card ≤ bareContacts G (I \ H) v := card_le_card hCSub
    exact ten_no_width_three_retaining_five_lows hG hNo14 hAlpha hLowGrade (u := v)
      hI hI10 (by omega) (by omega)

  let W := (H \ A).erase v
  let D := (H.filter (Bare G u)).erase v
  have hAH : A ∩ H = {u} := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzA, hzH⟩ := mem_inter.mp hz
      rcases mem_insert.mp hzA with rfl | hzC
      · exact mem_singleton_self _
      · exact ((mem_sdiff.mp (hCL hzC)).2 hzH).elim
    · intro hz
      rw [mem_singleton.mp hz]
      exact mem_inter.mpr ⟨huA, hu⟩
  have hW10 : W.card = 10 := by
    have hCut := card_sdiff_add_card_inter H A
    rw [inter_comm H A, hAH, card_singleton, hH] at hCut
    change ((H \ A).erase v).card = 10
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hv, hvA⟩)]
    omega
  have hvBare : Bare G u v := hPure v hvu.1.symm
  have hHSplit : spokes G H u + (H.filter (Bare G u)).card = bareDegree G u := by
    have hCut := bareContacts_partition (G := G) (I := univ) (H := H) u
    rw [univ_inter] at hCut
    exact hCut
  have hDSize : D.card + 1 = (H.filter (Bare G u)).card :=
    card_erase_add_one (mem_filter.mpr ⟨hv, hvBare⟩)
  have hDSub : D ⊆ W := by
    intro z hz
    obtain ⟨hzNe, hzB⟩ := mem_erase.mp hz
    obtain ⟨hzH, huz⟩ := mem_filter.mp hzB
    refine mem_erase.mpr ⟨hzNe, mem_sdiff.mpr ⟨hzH, ?_⟩⟩
    intro hzA
    rcases mem_insert.mp hzA with rfl | hzC
    · exact huz.1.ne rfl
    · exact (mem_sdiff.mp (hCL hzC)).2 hzH

  -- Bare high fellows of the mate cannot be private at a low anchor.
  let P := C.biUnion U
  have hDis (a : Fin 67) (_ : a ∈ C) (b : Fin 67) (_ : b ∈ C) (hNe : a ≠ b) :
      Disjoint (U a) (U b) := by
    apply Finset.disjoint_left.mpr
    intro z hza hzb
    exact hNe (singleton_inj.mp ((mem_filter.mp hza).2.symm.trans (mem_filter.mp hzb).2))
  have hPSub : P ⊆ W \ D := by
    intro z hz
    obtain ⟨a, ha, hza⟩ := mem_biUnion.mp hz
    obtain ⟨hzO, hzH⟩ := mem_inter.mp (mem_filter.mp hza).1
    have huNe : u ≠ a := fun h => huC (h.symm ▸ ha)
    have hMiss := (hUPrivate hza).2.2 u huA huNe
    have hzNe : z ≠ v := fun h => hMiss (h.symm ▸ hvu.1)
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzNe, mem_sdiff.mpr ⟨hzH,
      (mem_sdiff.mp hzO).2⟩⟩, ?_⟩
    exact fun hzD => hMiss (mem_filter.mp (mem_of_mem_erase hzD)).2.1.symm
  have hUSum : (∑ a ∈ C, (U a).card) + D.card ≤ 10 := by
    have hCard := card_le_card hPSub
    change (C.biUnion U).card ≤ (W \ D).card at hCard
    rw [card_biUnion hDis, card_sdiff_of_subset hDSub, hW10] at hCard
    have hCardD := card_le_card hDSub
    omega

  have hLSum := sum_le_sum (s := C) hLCap
  simp only [sum_const, smul_eq_mul, hC7] at hLSum
  have hSum : (oneContact G A O).card = (F u).card +
      (∑ a ∈ C, (L a).card) + (∑ a ∈ C, (U a).card) := by
    rw [← sum_fiber_sizes G A O]
    change (∑ a ∈ insert u C, (F a).card) = _
    rw [sum_insert huC, sum_congr rfl (fun a _ => hFPart a), sum_add_distrib, Nat.add_assoc]
  have hDegreeCap (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have huDegree : G.degree u = bareDegree G u := by
    rw [← G.card_neighborFinset_eq_degree]
    apply congrArg card
    ext z
    simp only [mem_neighborFinset, mem_filter, mem_univ, true_and]
    exact ⟨hPure z, And.left⟩
  have hDegree := sum_le_sum (s := C) (fun x _ => hDegreeCap x)
  simp only [sum_const, smul_eq_mul, hC7] at hDegree
  have hAdegree : (∑ x ∈ A, G.degree x) ≤ 91 + bareDegree G u := by
    change (∑ x ∈ insert u C, G.degree x) ≤ 91 + bareDegree G u
    rw [sum_insert huC, huDegree]
    omega
  have hLedger := ordinary_private_card_add_degree_sum hA hDom
  change (∑ x ∈ A, G.degree x) + (oneContact G A O).card =
    2 * (67 - A.card) + ∑ x ∈ O, ((A.filter (G.Adj x)).card - 2) at hLedger
  have hCharge := single_le_sum (s := O) (f := fun x => (A.filter (G.Adj x)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvA⟩)
  rw [filter_eq_self.mpr (fun x hx => (hOld x hx).1), hA8] at hCharge
  have hu6 : 6 ≤ spokes G H u := by omega
  refine ⟨hu6, fun huEq => ?_⟩
  have huB9 : bareDegree G u ≤ 9 := by
    have hTop := (bare_degree_le_independence_number G u).trans hAlpha.le
    by_contra! hLarge
    have hTen : bareDegree G u = 10 := by omega
    have hSpokeCap := ten_grade_ten_spokes_le_five_of_low_grades hG hNo14 hAlpha hLowGrade hTen
    omega
  have hTwo : (F u).card = 2 := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < (F u).card by omega)
  have hErase : A.erase u = C := erase_insert huC
  have hHolderHigh {p q : Fin 67} (hp : p ∈ F u) (hq : q ∈ F u) (hpq : p ≠ q) : p ∈ H := by
    by_contra hpLow
    have hpPriv := hFPrivate hp
    have hqPriv := hFPrivate hq
    have hpBare := hPure p hpPriv.2.1.symm
    have hMiss : ¬ G.Adj p q := fun hEdge => hpBare.2 ⟨q, hqPriv.2.1, hEdge.symm⟩
    let J := insert p (insert q (A.erase u))
    obtain ⟨hJ, hSize⟩ := swap_two hA huA hpPriv hqPriv hpq hMiss
    change G.IsIndepSet J at hJ
    change J.card = A.card + 1 at hSize
    have hJ9 : J.card = 9 := by omega
    have hSub : J ∩ H ⊆ {q} := by
      intro w hw
      obtain ⟨hwJ, hwH⟩ := mem_inter.mp hw
      rcases mem_insert.mp hwJ with rfl | hwJ
      · exact (hpLow hwH).elim
      rcases mem_insert.mp hwJ with rfl | hwA
      · exact mem_singleton_self _
      · have hwC : w ∈ C := hErase ▸ hwA
        exact ((mem_sdiff.mp (hCL hwC)).2 hwH).elim
    have hWidth : (J ∩ H).card ≤ 1 := by simpa using card_le_card hSub
    have hCSub : C ⊆ (J \ H).filter (Bare G v) := by
      intro w hw
      have hwA : w ∈ A.erase u := hErase.symm ▸ hw
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hwA),
        (mem_sdiff.mp (hCL hw)).2⟩, hOld w (mem_insert_of_mem hw)⟩
    have hKeep : C.card ≤ bareContacts G (J \ H) v := card_le_card hCSub
    exact ten_no_nine_width_one_retaining_six_lows hG hNo14 hAlpha hLowGrade (u := v)
      hJ hJ9 hWidth (by omega)
  have hVNotPrivate : v ∉ F u := by
    intro h
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < C.card by omega)
    exact (hFPrivate h).2.2 z (mem_insert_of_mem hz) (fun h => huC (h ▸ hz))
      (hOld z (mem_insert_of_mem hz)).1
  have hxH := hHolderHigh hx hy hxy
  have hyH := hHolderHigh hy hx hxy.symm
  have hxv : x ≠ v := fun h => hVNotPrivate (h ▸ hx)
  have hyv : y ≠ v := fun h => hVNotPrivate (h ▸ hy)
  let T : Finset (Fin 67) := {v, x, y}
  have hT3 : T.card = 3 := by simp [T, hxv.symm, hyv.symm, hxy]
  have hTSub : T ⊆ H.filter (Bare G u) := by
    apply insert_subset (mem_filter.mpr ⟨hv, hvBare⟩)
    exact insert_subset (mem_filter.mpr ⟨hxH, hPure x (hFPrivate hx).2.1.symm⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hyH, hPure y (hFPrivate hy).2.1.symm⟩))
  have hBcard := card_le_card hTSub
  have hGrade : bareDegree G u = 9 := by omega
  have hTAll : T = H.filter (Bare G u) := eq_of_subset_of_card_le hTSub (by omega)
  refine ⟨hGrade, x, hxH, y, hyH, hxy, hxv, hyv, hFPrivate hx, hFPrivate hy, ?_⟩
  intro w hwH hwB
  have hw : w ∈ H.filter (Bare G u) := mem_filter.mpr ⟨hwH, hwB⟩
  rw [← hTAll] at hw
  simpa [T] using hw

open Classical in
theorem ten_twelve_high_seven_spoke_no_grade_ten_mate
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H) (hv7 : spokes G H v = 7)
    (hvu : Bare G v u) (hu10 : bareDegree G u = 10) : False := by
  have hPure (z : Fin 67) (hz : G.Adj u z) : Bare G u z := ten_grade_ten_neighbors_bare hAlpha hu10 hz
  have hu6 := (ten_twelve_high_seven_spoke_pure_mate_profile hG hNo14 hAlpha hLowGrade hH
    hSpokes hv hu hv7 hvu hPure).1
  have hu5 := ten_grade_ten_spokes_le_five_of_low_grades hG hNo14 hAlpha hLowGrade hu10
  omega

#print axioms ten_twelve_high_seven_spoke_pure_mate_profile
#print axioms ten_twelve_high_seven_spoke_no_grade_ten_mate

end
end Erdos151.Order67.ElevenHighThirteen
