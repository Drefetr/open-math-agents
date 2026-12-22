import Order67TenHighTenGeometry

/-! Purity of bare-grade-nine highs at ordinary independence ten. -/
namespace Erdos151.Order67.TenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- A bare-grade-nine high has at least two low bare neighbors. -/
theorem Context.ten_grade_nine_two_spokes (c : Context G H)
    (hAlpha : G.indepNum = 10) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {u : Fin 67} (hu : u ∈ H) (hNine : bareDegree G u = 9) :
    2 ≤ spokes G H u := by
  by_contra! hSmall
  let B := univ.filter (Bare G u)
  let T := B ∩ H
  have hB : B.card = 9 := hNine
  have hBT : T ⊆ H := inter_subset_right
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have huT : u ∉ T := fun h => huB (mem_inter.mp h).1
  have hBInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hLowEq : B \ H = (lows H).filter (Bare G u) := by
    ext x
    simp [B, lows, and_comm, and_left_comm]
  have hBPart := card_sdiff_add_card_inter B H
  change (B \ H).card + T.card = B.card at hBPart
  rw [hLowEq] at hBPart
  change spokes G H u + T.card = B.card at hBPart
  have hT8 : 8 ≤ T.card := by omega
  have hOutside : (H \ T).card ≤ 2 := by
    have h := card_sdiff_add_card_inter H T
    have hInter : H ∩ T = T := inter_eq_right.mpr hBT
    rw [hInter, c.ten] at h
    omega
  have hOutsideOne : (H \ insert u T).card ≤ 1 := by
    have hSub : insert u T ⊆ H := insert_subset hu hBT
    have h := card_sdiff_add_card_inter H (insert u T)
    rw [inter_eq_right.mpr hSub, card_insert_of_notMem huT, c.ten] at h
    omega
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.isIndepSet
  have hI10 : I.card = 10 := by have := hMax.card_eq; omega
  have hWidth := c.ten_maximum_high_width hAlpha hSpokes hI hI10
  have huI : u ∉ I := by
    intro huI
    have hSub : I ∩ H ⊆ H \ T := by
      intro x hx
      refine mem_sdiff.mpr ⟨(mem_inter.mp hx).2, ?_⟩
      intro hxT
      have hux := (mem_filter.mp (mem_inter.mp hxT).1).2.1
      exact hI huI (mem_inter.mp hx).1 hux.ne hux
    have h := (card_le_card hSub).trans hOutside
    omega
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  let S := I ∩ H
  let U := (H \ I).erase u
  let V := T \ I
  let E := S \ T
  have hE : E.card ≤ 1 := by
    have hSub : E ⊆ H \ insert u T := by
      intro x hx
      obtain ⟨hxS, hxT⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨(mem_inter.mp hxS).2, ?_⟩
      intro hx
      rcases mem_insert.mp hx with rfl | hx
      · exact huI (mem_inter.mp hxS).1
      · exact hxT hx
    exact (card_le_card hSub).trans hOutsideOne
  have hVSub : V ⊆ U := by
    intro x hx
    obtain ⟨hxT, hxI⟩ := mem_sdiff.mp hx
    exact mem_erase.mpr ⟨fun h => huT (h ▸ hxT), mem_sdiff.mpr ⟨hBT hxT, hxI⟩⟩
  have hVContacts (x : Fin 67) (hx : x ∈ V) :
      bareContacts G S x ≤ E.card := by
    apply card_le_card
    intro y hy
    obtain ⟨hyS, hxy⟩ := mem_filter.mp hy
    refine mem_sdiff.mpr ⟨hyS, ?_⟩
    intro hyT
    have hxT := (mem_sdiff.mp hx).1
    exact hBInd (mem_inter.mp hxT).1 (mem_inter.mp hyT).1 hxy.1.ne hxy.1
  have hPartsT := card_sdiff_add_card_inter T I
  have hPartsS := card_sdiff_add_card_inter S T
  have hInter : T ∩ I = S ∩ T := by
    ext x
    simp [S, T, and_assoc, and_comm, and_left_comm]
  rw [hInter] at hPartsT
  change V.card + (S ∩ T).card = T.card at hPartsT
  change E.card + (S ∩ T).card = S.card at hPartsS
  have hShortLower (n : Nat) (hPoint : ∀ x ∈ V, n ≤ 2 - bareContacts G S x) :
      n * V.card ≤ ∑ x ∈ U, (2 - bareContacts G S x) := by
    have hSum := sum_le_sum (s := V) hPoint
    have hSub := sum_le_sum_of_subset_of_nonneg hVSub
      (f := fun x => 2 - bareContacts G S x) (fun _ _ _ => Nat.zero_le _)
    simp only [sum_const, smul_eq_mul, Nat.mul_comm] at hSum
    omega
  have hMarked := c.marked_spoke_budget hI huOut
  change effective G I + bareContacts G (I \ H) u +
      (∑ x ∈ U, (2 - bareContacts G S x)) ≤
      5 * (I \ H).card + (∑ x ∈ S, spokes G H x) + 2 * (H \ I).card at hMarked
  have hCap : (∑ x ∈ S, spokes G H x) ≤ 6 * S.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := S)
      (fun x hx => hSpokes x (mem_inter.mp hx).2)
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  have hHigh := c.high_partition I
  change (H \ I).card + S.card = 10 at hHigh
  have hLocal := ordinary_local_of_maximum_independent hI (by omega)
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  change 63 ≤ effective G I at hFloor
  change 4 ≤ S.card ∧ S.card ≤ 7 at hWidth
  have hCases : E.card = 0 ∨ E.card = 1 := by omega
  rcases hCases with hZero | hOne
  · have hShort := hShortLower 2 (fun x hx => by have h := hVContacts x hx; omega)
    omega
  · have hShort := hShortLower 1 (fun x hx => by have h := hVContacts x hx; omega)
    omega

open Classical in
/-- A bare-grade-nine high has no additional ordinary neighbors. -/
theorem Context.ten_grade_nine_pure (c : Context G H)
    (hAlpha : G.indepNum = 10) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {u : Fin 67} (hu : u ∈ H) (hNine : bareDegree G u = 9) :
    (∀ v, G.Adj u v → Bare G u v) ∧ G.degree u = 9 := by
  have hTwo := c.ten_grade_nine_two_spokes hAlpha hSpokes hu hNine
  let B := univ.filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  have hB : B.card = 9 := hNine
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hPure : ∀ v, G.Adj u v → Bare G u v := by
    intro v huv
    by_contra hNotBare
    have hvB : v ∉ B := fun hv => hNotBare (mem_filter.mp hv).2
    have hMiss (x : Fin 67) (hx : x ∈ B) : ¬ G.Adj v x := by
      intro hvx
      exact (mem_filter.mp hx).2.2 ⟨v, huv.symm, hvx⟩
    let I := insert v B
    have hI : G.IsIndepSet I := indep_insert_of_misses hInd hMiss
    have hI10 : I.card = 10 := by simp [I, hvB, hB]
    have hCI : C ⊆ I := hCB.trans (subset_insert v B)
    have hContact : C.card ≤ bareContacts G (I \ H) u := by
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hCI hx, (mem_sdiff.mp (hCLow hx)).2⟩, hOld x hx⟩
    have hRetain := c.ten_maximum_retained_low_le_two hAlpha hSpokes hI hI10 hu
    have hCSpokes : C.card = spokes G H u := rfl
    have hC2 : C.card = 2 := by omega
    have hBPart := card_sdiff_add_card_inter B H
    have hLowEq : B \ H = C := by
      ext x
      simp [B, C, lows, and_comm]
    rw [hLowEq, hC2, hB] at hBPart
    have hSub : B ∩ H ⊆ I ∩ H := by
      intro x hx
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
    have hWidth : 7 ≤ (I ∩ H).card := (by omega : 7 ≤ (B ∩ H).card).trans (card_le_card hSub)
    have hBudget := c.retained_subset_spoke_budget hu hCLow hCI hOld hI
      (EnlargementChain.refl I) (m := 0) (s := 6) (by omega)
      (fun x hx => hSpokes x (mem_inter.mp hx).2)
    have hPart := card_sdiff_add_card_inter I H
    have hHigh := c.high_partition I
    have hLocal := ordinary_local_of_maximum_independent hI (by omega)
    have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
    change 63 ≤ effective G I at hFloor
    omega
  refine ⟨hPure, ?_⟩
  have hEq : G.neighborFinset u = B := by
    ext v
    simp only [mem_neighborFinset, B, mem_filter, mem_univ, true_and]
    exact ⟨hPure v, fun h => h.1⟩
  change (G.neighborFinset u).card = 9
  rw [hEq, hB]

end
end Erdos151.Order67.TenHighThirteen

#print axioms Erdos151.Order67.TenHighThirteen.Context.ten_grade_nine_two_spokes
#print axioms Erdos151.Order67.TenHighThirteen.Context.ten_grade_nine_pure
