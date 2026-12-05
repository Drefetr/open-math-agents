import Order67TwelveHighTenSevenGeometry
import Order67PrivateGroups

/-! A seven-spoke high cannot have a bare neighbor of grade ten. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem ten_twelve_high_seven_spoke_no_grade_ten_mate
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (hH : H.card = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {v u : Fin 67} (hv : v ∈ H) (hu : u ∈ H) (hv7 : spokes G H v = 7)
    (hvu : Bare G v u) (hu10 : bareDegree G u = 10) : False := by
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
  have hPure (z : Fin 67) (hz : G.Adj u z) : Bare G u z :=
    ten_grade_ten_neighbors_bare hAlpha hu10 hz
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
  have hD4 : 4 ≤ D.card := by
    have hC := ten_grade_ten_spokes_le_five_of_low_grades hG hNo14 hAlpha hLowGrade hu10
    have hCut := bareContacts_partition (G := G) (I := univ) (H := H) u
    rw [univ_inter] at hCut
    change spokes G H u + (H.filter (Bare G u)).card = bareDegree G u at hCut
    change 4 ≤ ((H.filter (Bare G u)).erase v).card
    rw [card_erase_of_mem (mem_filter.mpr ⟨hv, hvBare⟩)]
    omega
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
  have hUSum : (∑ a ∈ C, (U a).card) ≤ 6 := by
    have hCard := card_le_card hPSub
    change (C.biUnion U).card ≤ (W \ D).card at hCard
    rw [card_biUnion hDis, card_sdiff_of_subset hDSub, hW10] at hCard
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
  have huDegree : G.degree u = 10 := by
    rw [← G.card_neighborFinset_eq_degree, ← hu10]
    apply congrArg card
    ext z
    simp only [mem_neighborFinset, mem_filter, mem_univ, true_and]
    exact ⟨hPure z, And.left⟩
  have hDegree := sum_le_sum (s := C) (fun x _ => hDegreeCap x)
  simp only [sum_const, smul_eq_mul, hC7] at hDegree
  have hAdegree : (∑ x ∈ A, G.degree x) ≤ 101 := by
    change (∑ x ∈ insert u C, G.degree x) ≤ 101
    rw [sum_insert huC, huDegree]
    omega
  have hLedger := ordinary_private_card_add_degree_sum hA hDom
  change (∑ x ∈ A, G.degree x) + (oneContact G A O).card =
    2 * (67 - A.card) + ∑ x ∈ O, ((A.filter (G.Adj x)).card - 2) at hLedger
  have hCharge := single_le_sum (s := O) (f := fun x => (A.filter (G.Adj x)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvA⟩)
  rw [filter_eq_self.mpr (fun x hx => (hOld x hx).1), hA8] at hCharge
  omega

#print axioms ten_twelve_high_seven_spoke_no_grade_ten_mate

end
end Erdos151.Order67.ElevenHighThirteen
