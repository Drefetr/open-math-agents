import Order67TenHighTwelveGradeCaps
import Order67TenHighThirteenRigidity

/-! Rank-eleven spoke and grade restrictions for ten high vertices. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph
noncomputable section

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

open Classical in
private theorem Context.nine_spoke_has_no_bare_high_neighbor (c : Context G H)
    (hAlpha : G.indepNum = 11) (hSpoke : ∀ v ∈ H, spokes G H v ≤ 9)
    {u y : Fin 67} (hu : u ∈ H) (hy : y ∈ H)
    (hu9 : spokes G H u = 9) (huy : Bare G u y) : False := by
  let C := (lows H).filter (Bare G u)
  let B := insert y C
  have hCL : C ⊆ lows H := filter_subset _ _
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hC9 : C.card = 9 := hu9
  have hyC : y ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hy
  have hB10 : B.card = 10 := by simp [B, hyC, hC9]
  have hBHigh : (B ∩ H).card = 1 := by
    have hCH : C ∩ H = ∅ := low_inter_empty hCL
    simp [B, insert_inter, hy, hCH]
  have hBInd : G.IsIndepSet B := by
    have hSub : B ⊆ univ.filter (Bare G u) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨mem_univ _, huy⟩
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    exact (bareNeighbors_independent G univ u).mono (coe_subset.mpr hSub)
  have hCenter : bareContacts G B u = 10 := by
    have hEq : B.filter (Bare G u) = B := Finset.filter_eq_self.mpr (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact huy
      · exact (mem_filter.mp hx).2)
    change (B.filter (Bare G u)).card = 10
    rw [hEq, hB10]
  have hU : u ∈ univ \ B := by
    apply mem_sdiff.mpr
    constructor
    · exact mem_univ _
    · intro huB
      simp only [B, mem_insert] at huB
      rcases huB with rfl | huC
      · exact G.irrefl huy.1
      · exact G.irrefl (mem_filter.mp huC).2.1
  have hExcess := single_le_sum (f := fun x => bareContacts G B x - 2)
    (fun _ _ => Nat.zero_le _) hU
  have hRaw := bareDegree_sum_eq_effective_add_excess hBInd
  change (∑ x ∈ B, bareDegree G x) = effective G B + _ at hRaw
  have hRawCap : (∑ x ∈ B, bareDegree G x) ≤ 56 := by
    have hLowCap := c.low_raw_cap (J := C) (by
      intro x hx
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (hCL hx)).2⟩)
    have hY : bareDegree G y ≤ 11 := (bare_degree_le_independence_number G y).trans hAlpha.le
    have hEq : (∑ x ∈ B, bareDegree G x) = (∑ x ∈ C, bareDegree G x) + bareDegree G y := by
      change (∑ x ∈ insert y C, bareDegree G x) = _
      rw [sum_insert hyC]
      omega
    rw [hEq]
    have : C.card = 9 := hC9
    omega
  have hNotLocal : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hFloor := c.local_rank_floor hBInd hLocal (by omega) (by omega)
    have hCenterEx : 8 ≤ bareContacts G B u - 2 := by rw [hCenter]
    have hCentered : effective G B + 8 ≤ 56 := by omega
    have hLower : 63 ≤ effective G B := by
      simpa [rankFloor, hB10] using hFloor
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hBInd hNotLocal
  have hJSize : J.card = 11 := by rw [hStep.size, hB10]
  have hJLocal : OrdinaryLocal G J := ordinary_local_of_maximum_independent hJ
    (by rw [hAlpha]; exact hJSize)
  have hWidth : (J ∩ H).card ≤ 3 := by
    have h := step_high_bound (H := H) hStep
    rw [hBHigh] at h
    exact h
  have hKeep : 8 ≤ (C ∩ J).card := by
    have hLost : (C \ J).card ≤ 1 := by
      have hSub : C \ J ⊆ B \ J := fun x hx =>
        mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
      exact (card_le_card hSub).trans hStep.lost
    have hCut := card_sdiff_add_card_inter C J
    omega
  have hCenterJ : 8 ≤ bareContacts G (J \ H) u := by
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      rcases mem_inter.mp hx with ⟨hxC, hxJ⟩
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ, (mem_sdiff.mp (hCL hxC)).2⟩,
        (mem_filter.mp hxC).2⟩
    exact hKeep.trans (card_le_card hSub)
  have huJ : u ∉ J := by
    intro huJ
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (C ∩ J).card by omega)
    have hxC := (mem_inter.mp hx).1
    have hxJ := (mem_inter.mp hx).2
    have hux : u ≠ x := by
      intro h
      subst x
      exact (mem_sdiff.mp (hCL hxC)).2 hu
    exact hJ huJ hxJ hux (hOld x hxC).1
  have hMark := c.marked_spoke_shortfall_budget hJ
    (mem_sdiff.mpr ⟨hu, huJ⟩) (s := 9) (fun v hv => hSpoke v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter J H
  have hHigh := c.high_partition J
  have hFloor11 : 74 ≤ effective G J := by
    simpa [rankFloor, hJSize] using c.local_rank_floor hJ hJLocal (by omega) (by omega)
  have hBudget : effective G J + 8 ≤ 5 * (J \ H).card + 9 * (J ∩ H).card +
      2 * (H \ J).card := by omega
  have hRhs : 5 * (J \ H).card + 9 * (J ∩ H).card +
      2 * (H \ J).card ≤ 81 := by omega
  omega

open Classical in
private theorem Context.nine_spoke_high_contacts_zero (c : Context G H)
    (hAlpha : G.indepNum = 11) (hSpoke : ∀ v ∈ H, spokes G H v ≤ 9)
    {v : Fin 67} (hv : v ∈ H) (hv9 : spokes G H v = 9) :
    bareContacts G H v = 0 := by
  have hEmpty : H.filter (Bare G v) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    rcases mem_filter.mp hy with ⟨hyH, hvy⟩
    exact c.nine_spoke_has_no_bare_high_neighbor hAlpha hSpoke hv hyH hv9 hvy
  simp [bareContacts, hEmpty]

open Classical in
theorem Context.eleven_spokes_eight (c : Context G H) (hAlpha : G.indepNum = 11) :
    ∀ u ∈ H, spokes G H u ≤ 8 := by
  have hSpoke (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 9 := by
    have h := c.spokes_two_below (by rw [hAlpha]) (by rw [hAlpha]; omega) v
    rw [hAlpha] at h
    omega
  intro u hu
  by_contra! hBig
  have hu9 : spokes G H u = 9 := by
    have huCap : spokes G H u ≤ 9 := hSpoke u hu
    omega
  have hNoPeer (y : Fin 67) (hy : y ∈ H) (huy : Bare G u y) : False :=
    c.nine_spoke_has_no_bare_high_neighbor hAlpha hSpoke hu hy hu9 huy
  let C := (lows H).filter (Bare G u)
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC9 : C.card = 9 := hu9
  have hCInd : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hNoHigh : H.filter (Bare G u) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    rcases mem_filter.mp hy with ⟨hyH, huy⟩
    exact hNoPeer y hyH huy
  have hB : univ.filter (Bare G u) = C := by
    ext x
    simp only [C, lows, mem_filter, mem_sdiff, mem_univ, true_and]
    constructor
    · intro hx
      by_cases hxH : x ∈ H
      · have : x ∈ H.filter (Bare G u) := mem_filter.mpr ⟨hxH, hx⟩
        rw [hNoHigh] at this
        simp at this
      · exact ⟨hxH, hx⟩
    · rintro ⟨_, hxBare⟩
      exact hxBare
  have hDegreeU : bareDegree G u = 9 := by
    have hWidth := bare_neighborhood_width (G := G) (H := H) u
    change ((univ.filter (Bare G u)) ∩ H).card + spokes G H u = bareDegree G u at hWidth
    rw [hB] at hWidth
    have hEmpty : C ∩ H = ∅ := low_inter_empty hCL
    simp [hEmpty, hu9] at hWidth
    omega
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hCInd
  have hBounds := enlargement_chain_bounds hChain
  have hSize : I.card = 9 + m := by rw [hC9] at hBounds; exact hBounds.1
  have hMax := hI.card_le_indepNum
  have hm : m ≤ 2 := by rw [hAlpha] at hMax; omega
  have hCases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hCases with rfl | rfl | rfl
  · have hRaw := c.low_raw_cap (J := C) hCL
    have hRawEq := bareDegree_sum_eq_effective_add_excess hCInd
    change (∑ x ∈ C, bareDegree G x) = effective G C + _ at hRawEq
    have hEff : effective G C ≤ 45 := by rw [hC9] at hRaw; omega
    have hIC : I = C := by
      ext x
      constructor
      · intro hxI
        by_contra hxC
        have hNew : x ∈ I \ C := mem_sdiff.mpr ⟨hxI, hxC⟩
        have hPos : 0 < (I \ C).card := card_pos.mpr ⟨x, hNew⟩
        have hBound := hBounds.2.2
        omega
      · intro hxC
        by_contra hxI
        have hLost : x ∈ C \ I := mem_sdiff.mpr ⟨hxC, hxI⟩
        have hPos : 0 < (C \ I).card := card_pos.mpr ⟨x, hLost⟩
        have hBound := hBounds.2.1
        omega
    have hFloor9 : 52 ≤ effective G C := by
      have hf := c.local_rank_floor hI hLocal (by omega) (by omega)
      have hfc : 52 ≤ effective G I := by simpa [rankFloor, hSize] using hf
      simpa [hIC] using hfc
    omega
  · have hRaw := c.retained_raw_budget hOld hI hChain (by omega) (s := 11)
      (fun v _ => (bare_degree_le_independence_number G v).trans hAlpha.le)
    have hWidth := low_chain_high_bound hCL hChain
    have hPart := card_sdiff_add_card_inter I H
    have hFloor10 : 63 ≤ effective G I := by
      simpa [rankFloor, hSize] using c.local_rank_floor hI hLocal (by omega) (by omega)
    omega
  · have hWidth := low_chain_high_bound hCL hChain
    have hRetain : 7 ≤ (C ∩ I).card := by
      have hLost := hBounds.2.1
      have hCut := card_sdiff_add_card_inter C I
      omega
    have hCenter : 7 ≤ bareContacts G (I \ H) u := by
      have hSub : C ∩ I ⊆ (I \ H).filter (Bare G u) := by
        intro x hx
        rcases mem_inter.mp hx with ⟨hxC, hxI⟩
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxI, (mem_sdiff.mp (hCL hxC)).2⟩,
          hOld x hxC⟩
      exact hRetain.trans (card_le_card hSub)
    have huI : u ∉ I := by
      intro huI
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (C ∩ I).card by omega)
      have hxC := (mem_inter.mp hx).1
      have hxI := (mem_inter.mp hx).2
      have hux : u ≠ x := by
        intro h
        subst x
        exact (mem_sdiff.mp (hCL hxC)).2 hu
      exact hI huI hxI hux (hOld x hxC).1
    have hMark := c.marked_spoke_shortfall_budget hI
      (mem_sdiff.mpr ⟨hu, huI⟩) (s := 9) (fun v hv => hSpoke v (mem_inter.mp hv).2)
    have hFloor11 : 74 ≤ effective G I := by
      simpa [rankFloor, hSize] using c.local_rank_floor hI hLocal (by omega) (by omega)
    have hJWidth : (I ∩ H).card ≤ 4 := by omega
    have hContactsBudget :
        effective G I + 7 ≤ 5 * (I \ H).card + 9 * (I ∩ H).card + 2 * (H \ I).card := by omega
    have hWidthCounts : (I \ H).card + (I ∩ H).card = 11 := by
      have h := card_sdiff_add_card_inter I H
      rw [hSize] at h
      simpa [inter_comm] using h
    have hOmitCounts : (H \ I).card + (I ∩ H).card = 10 := c.high_partition I
    have hFloorExpr : 74 + 7 ≤ 5 * (I \ H).card + 9 * (I ∩ H).card +
        2 * (H \ I).card := by
      have hLower : 74 + 7 ≤ effective G I + bareContacts G (I \ H) u := by omega
      omega
    have hSlack :
        (∑ v ∈ I ∩ H, (9 - spokes G H v)) +
        (∑ v ∈ (H \ I).erase u, (2 - bareContacts G (I ∩ H) v)) ≤
          2 * (I ∩ H).card - 6 := by omega
    let P := (H \ I).erase u
    have hPCard : P.card = 9 - (I ∩ H).card := by
      have hOmit : (H \ I).card = 10 - (I ∩ H).card := by omega
      have h := card_erase_of_mem (mem_sdiff.mpr ⟨hu, huI⟩)
      change P.card = (H \ I).card - 1 at h
      omega
    have hShort : (∑ v ∈ P, (2 - bareContacts G (I ∩ H) v)) ≤ 2 := by
      have h : (∑ v ∈ I ∩ H, (9 - spokes G H v)) +
          (∑ v ∈ P, (2 - bareContacts G (I ∩ H) v)) ≤
            2 * (I ∩ H).card - 6 := by simpa [P] using hSlack
      omega
    have hDef : (∑ v ∈ I ∩ H, (9 - spokes G H v)) ≤ 2 := by omega
    have hPeers : 2 * P.card ≤ (∑ v ∈ P, bareContacts G (I ∩ H) v) +
        (∑ v ∈ P, (2 - bareContacts G (I ∩ H) v)) := by
      have hDemand := sum_bareContacts_add_shortage_eq_twice_card_add_excess
        (G := G) (I ∩ H) P
      omega
    have hSupply : (∑ v ∈ P, bareContacts G (I ∩ H) v) ≤ 3 *
        (∑ v ∈ I ∩ H, (9 - spokes G H v)) := by
      rw [sum_bareContacts_comm (G := G) P (I ∩ H)]
      have hAt (v : Fin 67) (hv : v ∈ I ∩ H) : bareContacts G P v ≤
          3 * (9 - spokes G H v) := by
        have hd := single_le_sum (fun x _ => Nat.zero_le (9 - spokes G H x)) hv
          (s := I ∩ H) (f := fun x => 9 - spokes G H x)
        have hDefAt : 9 - spokes G H v ≤ 2 := by
          exact (single_le_sum (fun x _ => Nat.zero_le (9 - spokes G H x)) hv).trans hDef
        have hSpokeAt := hSpoke v (mem_inter.mp hv).2
        have hSpokeCases : spokes G H v = 7 ∨ spokes G H v = 8 ∨ spokes G H v = 9 := by omega
        have hPsub : P ⊆ H := by
          intro z hz
          exact (mem_sdiff.mp (mem_of_mem_erase hz)).1
        have hMono := bareContacts_mono_of_subset (G := G) hPsub v
        rcases hSpokeCases with h7 | h8 | h9
        · have hGrade := (bare_degree_le_independence_number G v).trans hAlpha.le
          have hSplit := bare_grade_spoke_partition (G := G) (H := H) v
          have hCap : bareContacts G H v ≤ bareDegree G v - spokes G H v := by omega
          omega
        · have hGrade := (bare_degree_le_independence_number G v).trans hAlpha.le
          have hSplit := bare_grade_spoke_partition (G := G) (H := H) v
          have hCap : bareContacts G H v ≤ bareDegree G v - spokes G H v := by omega
          omega
        · have hZero := c.nine_spoke_high_contacts_zero hAlpha hSpoke
            (mem_inter.mp hv).2 h9
          have hMonoZero : bareContacts G P v = 0 := by omega
          simp [h9, hMonoZero]
      calc
        (∑ v ∈ I ∩ H, bareContacts G P v) ≤
            ∑ v ∈ I ∩ H, 3 * (9 - spokes G H v) := sum_le_sum hAt
        _ = 3 * (∑ v ∈ I ∩ H, (9 - spokes G H v)) := by rw [← mul_sum]
    have hContr : False := by omega
    exact hContr

end
end Erdos151.Order67.TenHighThirteen
