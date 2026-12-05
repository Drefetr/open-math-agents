import Order67ElevenHighTenRetainedDegree
import Order67PrivateGroups

/-! Exclusion of the all-five-spoke branch at independence ten. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.ten_five_maximum_has_four_highs (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI10 : I.card = 10) :
    (I ∩ H).card = 4 := by
  have hLocal := ordinary_local_of_maximum_independent hI (hI10.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  change 63 ≤ effective G I at hFloor
  have hLower := c.ten_maximum_width_ge_four_of_grade_le_nine hAlpha hGrade hI hI10
  have hCap := c.effective_rank_cap (s := 5) hI fun v hv => hSpokes v (mem_inter.mp hv).2
  have hHigh := c.high_partition I
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
private theorem Context.ten_five_nine_local_of_retains_seven (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (huRetained : 7 ≤ bareContacts G I u) : OrdinaryLocal G I := by
  by_contra hNonlocal
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNonlocal
  have hJ10 : J.card = 10 := by rw [hStep.size, hI9]
  have hWidth := c.ten_five_maximum_has_four_highs hAlpha hSpokes hGrade hJ hJ10
  let B := I.filter (Bare G u)
  have hB7 : 7 ≤ B.card := huRetained
  have hLoss : (B \ J).card ≤ 1 := by
    have hSub : B \ J ⊆ I \ J := fun x hx =>
      mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩
    exact (card_le_card hSub).trans hStep.lost
  have hCut := card_sdiff_add_card_inter B J
  have hRemain : 6 ≤ (B ∩ J).card := by omega
  have hSub : B ∩ J ⊆ J.filter (Bare G u) := fun v hv =>
    mem_filter.mpr ⟨(mem_inter.mp hv).2, (mem_filter.mp (mem_inter.mp hv).1).2⟩
  have hContact : 6 ≤ bareContacts G J u := hRemain.trans (card_le_card hSub)
  have huJ : u ∉ J := by
    intro huJ
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (B ∩ J).card by omega)
    have huv := (mem_filter.mp (mem_inter.mp hv).1).2.1
    exact hJ huJ (mem_inter.mp hv).2 huv.ne huv
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ10.trans hAlpha.symm)) hJ10
  change 63 ≤ effective G J at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := J) (r := 9)
    (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hExtra := single_le_sum (s := univ \ J) (f := fun w => bareContacts G J w - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huJ⟩)
  have hPart := card_sdiff_add_card_inter J H
  omega

open Classical in
private theorem Context.ten_five_ordinary_low_cap (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoNineFive : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 5)
    {u : Fin 67} (hu : u ∈ H) (hu5 : spokes G H u = 5) {k : Nat}
    (hHigh : bareContacts G H u = k + 1) :
    ordinaryContacts G (lows H) u + 2 * k ≤ 10 := by
  have hGradeSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hGradeEq : bareDegree G u = 6 + k := by omega
  have hK : k ≤ 2 := by
    have hb := hGrade u hu
    by_contra! hLarge
    have := hNoNineFive u hu (by omega)
    omega
  let E := tenExtraNeighbors G u ∩ lows H
  have hLow : spokes G H u + E.card = ordinaryContacts G (lows H) u :=
    ten_extra_low_neighbor_partition u
  have hSmall (T : Finset (Fin 67)) (hT : T ⊆ E) (hTInd : G.IsIndepSet T) :
      T.card ≤ 2 - k := by
    by_contra! hLarge
    obtain ⟨X, hXT, hXCard⟩ := exists_subset_card_eq (show 3 - k ≤ T.card by omega)
    have hXE := hXT.trans hT
    let B := univ.filter (Bare G u)
    let I := B ∪ X
    obtain ⟨hI, hSize, huI, _, hContact, _⟩ := ten_bare_row_with_extras (H := H) u
      (hXE.trans inter_subset_left) (hTInd.mono (coe_subset.mpr hXT))
    change G.IsIndepSet I at hI
    change I.card = bareDegree G u + X.card at hSize
    change bareContacts G I u = bareDegree G u at hContact
    have hI9 : I.card = 9 := by omega
    have hWidth : (I ∩ H).card = bareContacts G H u :=
      ten_bare_union_low_extras_width u (hXE.trans inter_subset_right)
    by_cases hZero : k = 0
    · exact c.ten_no_nine_of_width_at_most_one_of_grade_nine hAlpha hGrade hI hI9 (by omega)
    · have hLocal := c.ten_five_nine_local_of_retains_seven hAlpha hSpokes hGrade (u := u) hI hI9
        (by omega)
      have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
      simp [rankFloor, hI9] at hFloor
      have hRaw := bareDegree_sum_eq_effective_add_excess hI
      change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
      have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := 9)
        (fun v hv => hGrade v (mem_inter.mp hv).2)
      have hPart := card_sdiff_add_card_inter I H
      have hExtra := single_le_sum (s := univ \ I) (f := fun w => bareContacts G I w - 2)
        (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
      omega
  have hCases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hCases with hZero | hOne | hTwo
  · have hE := triangleFree_independentTwo_card_le_five (G := G)
      (c.ten_extra_neighbors_triangle_free (u := u) (X := E) inter_subset_left)
      (fun T hT hInd => (hSmall T hT hInd).trans (by omega))
    omega
  · have hClique : G.IsClique (E : Set (Fin 67)) := by
      intro x hx y hy hne
      by_contra hMiss
      have hSub : ({x, y} : Finset (Fin 67)) ⊆ E := by
        intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hx
        · exact hy
      have hSize : ({x, y} : Finset (Fin 67)).card = 2 := by simp [hne]
      have := hSmall _ hSub (ten_extra_pair_independent hMiss)
      omega
    have hE := c.ten_extra_clique_card_le_two (u := u)
      (X := E) inter_subset_left hClique
    omega
  · have hE : E.card = 0 := by
      by_contra hNonempty
      obtain ⟨v, hv⟩ := card_pos.mp (show 0 < E.card by omega)
      have hS : ({v} : Finset (Fin 67)) ⊆ E := singleton_subset_iff.mpr hv
      have hInd : G.IsIndepSet ({v} : Finset (Fin 67)) := by simp
      have hBound := hSmall _ hS hInd
      simp at hBound
      omega
    omega

open Classical in
private theorem Context.ten_five_no_grade_nine (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoNineFive : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 5)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≠ 9 := by
  intro hu9
  let I := univ.filter (Bare G u)
  let S := I ∩ H
  let L := I \ H
  let W := (H \ I).erase u
  let D := ∑ v ∈ S, (5 - spokes G H v)
  let F := ∑ w ∈ W, (2 - bareContacts G S w)
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ u
  have hI9 : I.card = 9 := hu9
  have hOld (v : Fin 67) (hv : v ∈ I) : Bare G u v := (mem_filter.mp hv).2
  have huI : u ∉ I := fun huI => G.irrefl (hOld u huI).1
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have hP : bareContacts G I u = 9 := by
    change (I.filter (Bare G u)).card = 9
    rw [filter_eq_self.mpr hOld, hI9]
  have hLocal := c.ten_five_nine_local_of_retains_seven hAlpha hSpokes hGrade (u := u) hI hI9
    (by omega)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  simp [rankFloor, hI9] at hFloor
  have hL : L.card = spokes G H u := by
    have hLEq : L = (lows H).filter (Bare G u) := by
      ext v
      simp [L, I, lows, and_comm]
    exact congrArg card hLEq
  have hQ : bareContacts G L u = spokes G H u := by
    change (L.filter (Bare G u)).card = _
    rw [filter_eq_self.mpr (fun v hv => hOld v (mem_sdiff.mp hv).1), hL]
  have hPart : L.card + S.card = I.card := card_sdiff_add_card_inter I H
  have hHigh : (H \ I).card + S.card = 11 := c.high_partition I
  have hW : W.card = (H \ I).card - 1 := card_erase_of_mem huOut
  have hMark := c.marked_spoke_budget hI huOut
  change effective G I + bareContacts G L u + F ≤
    5 * L.card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMark
  have hSpokeSum : D + ∑ v ∈ S, spokes G H v = 5 * S.card := by
    dsimp only [D]
    rw [← sum_add_distrib]
    have hEach (v : Fin 67) (hv : v ∈ S) : (5 - spokes G H v) + spokes G H v = 5 :=
      Nat.sub_add_cancel (hSpokes v (mem_inter.mp hv).2)
    rw [sum_congr rfl hEach, sum_const, smul_eq_mul, Nat.mul_comm]
  have hC4 : spokes G H u ≤ 4 := by
    have := hSpokes u hu
    have := hNoNineFive u hu hu9
    omega
  have hDef : D + F ≤ 1 := by omega
  have hPrivate := ordinary_private_budget_of_local (P := ∅) c.fourFree hLocal
    (empty_subset _) (by simp)
  have hRetain : spokes G H u ≤ (L.filter (G.Adj u)).card := by
    rw [filter_eq_self.mpr (fun v hv => (hOld v (mem_sdiff.mp hv).1).1), hL]
  have hOrdLow := ordinary_low_contacts_lower_bound hI hLocal.1
    (fun v _ => c.degree v) hu huI hRetain hPrivate
  change 2 * 67 + 15 * S.card + 0 + spokes G H u ≤
    (∑ v ∈ S, ordinaryContacts G (lows H) v) + 17 * I.card + 2 * H.card at hOrdLow
  have hEleven := c.eleven
  have hEach (v : Fin 67) (hv : v ∈ S) :
      ordinaryContacts G (lows H) v + 2 * bareContacts G W v ≤
        10 + 6 * (5 - spokes G H v) := by
    have hvH := (mem_inter.mp hv).2
    have huv := hOld v (mem_inter.mp hv).1
    have hvu : Bare G v u :=
      ⟨huv.1.symm, fun ⟨z, hzv, hzu⟩ => huv.2 ⟨z, hzu, hzv⟩⟩
    have hEq : H.filter (Bare G v) = insert u (W.filter (Bare G v)) := by
      ext w
      constructor
      · intro hw
        obtain ⟨hwH, hvw⟩ := mem_filter.mp hw
        by_cases hwu : w = u
        · exact mem_insert.mpr (Or.inl hwu)
        · have hwI : w ∉ I := fun hwI => hI (mem_inter.mp hv).1 hwI hvw.1.ne hvw.1
          exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨hwu,
            mem_sdiff.mpr ⟨hwH, hwI⟩⟩, hvw⟩))
      · intro hw
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_filter.mpr ⟨hu, hvu⟩
        · obtain ⟨hwW, hvw⟩ := mem_filter.mp hw
          exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_of_mem_erase hwW)).1, hvw⟩
    have hPair : bareContacts G H v = bareContacts G W v + 1 := by
      change (H.filter (Bare G v)).card = (W.filter (Bare G v)).card + 1
      rw [hEq, card_insert_of_notMem (fun h => (ne_of_mem_erase (mem_filter.mp h).1) rfl)]
    by_cases hv5 : spokes G H v = 5
    · simpa [hv5] using c.ten_five_ordinary_low_cap hAlpha hSpokes hGrade hNoNineFive hvH hv5 hPair
    · have hc := hSpokes v hvH
      have hb := hGrade v hvH
      have hOrd := ordinary_degree_high_low_partition G H v
      change ordinaryContacts G (lows H) v + ordinaryContacts G H v = G.degree v at hOrd
      have hLE : bareContacts G H v ≤ ordinaryContacts G H v :=
        card_le_card (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩)
      have hSplit := bare_grade_spoke_split (G := G) (H := H) v
      have := c.degree v
      omega
  have hSum := sum_le_sum (s := S) hEach
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hSum
  change (∑ v ∈ S, ordinaryContacts G (lows H) v) + 2 * ∑ v ∈ S, bareContacts G W v ≤
    S.card * 10 + 6 * D at hSum
  have hDemand := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S W
  rw [sum_bareContacts_comm W S] at hDemand
  change (∑ v ∈ S, bareContacts G W v) + F = 2 * W.card + _ at hDemand
  omega

open Classical in
theorem Context.ten_impossible_of_spokes_le_five (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoNineFive : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 5) : False := by
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.isIndepSet
  have hI10 := hMax.card_eq.trans hAlpha
  have hWidth := c.ten_five_maximum_has_four_highs hAlpha hSpokes hGrade hI hI10
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI hMax.card_eq) hI10
  change 63 ≤ effective G I at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := 8)
    (fun v hv => by
      have hb := hGrade v (mem_inter.mp hv).2
      have hne := c.ten_five_no_grade_nine hAlpha hSpokes hGrade hNoNineFive (mem_inter.mp hv).2
      omega)
  have hPart := card_sdiff_add_card_inter I H
  omega

#print axioms Context.ten_impossible_of_spokes_le_five

end Erdos151.Order67.ElevenHighThirteen
