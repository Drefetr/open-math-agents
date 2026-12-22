import Order67ElevenHighThirteenInitial

/-! Initial spoke bounds for eleven highs at independence twelve. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

/-- A bare low eleven would exceed the low independence bound. -/
theorem Context.twelve_spokes_ten (c : Context G H) (hAlpha : G.indepNum = 12) (u : Fin 67) :
    spokes G H u ≤ 10 := by
  have h := c.spokes_two_below (by omega) (by omega) u
  omega

open Classical in
/-- Ten bare spokes preclude an additional bare high neighbor. -/
theorem Context.twelve_ten_spokes_no_high (c : Context G H) (hAlpha : G.indepNum = 12)
    {u v : Fin 67} (hu : u ∈ H) (hv : v ∈ H) (hTen : spokes G H u = 10) : ¬ Bare G u v := by
  intro huv
  let C := (lows H).filter (Bare G u)
  let B := insert v C
  have hCL : C ⊆ lows H := filter_subset _ _
  have hvC : v ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hv
  have hC : C.card = 10 := hTen
  have hB : B.card = 11 := by simp [B, hvC, hC]
  have hBH : (B ∩ H).card = 1 := by simp [B, hv, low_inter_empty hCL]
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hSub : B ⊆ univ.filter (Bare G u) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨mem_univ _, huv⟩
    · exact mem_filter.mpr ⟨mem_univ _, hOld x hx⟩
  have hInd : G.IsIndepSet B :=
    (bareNeighbors_independent G univ u).mono (coe_subset.mpr hSub)
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hSize := (enlargement_chain_bounds hChain).1
  have hMax := hI.card_le_indepNum
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBH] at hWidth
  have hLow := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCases : I.card = 11 ∨ I.card = 12 := by omega
  rcases hCases with h11 | h12
  · simp [rankFloor, h11] at hFloor
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
    have hCap := c.raw_rank_cap (I := I)
    rw [hAlpha] at hCap
    omega
  · simp [rankFloor, h12] at hFloor
    have hBudget := c.retained_subset_spoke_budget hu hCL (subset_insert v C) hOld hI hChain
      (by omega) (s := 10) (fun w _ => c.twelve_spokes_ten hAlpha w)
    omega

open Classical in
theorem Context.twelve_ten_spokes_grade (c : Context G H) (hAlpha : G.indepNum = 12)
    {u : Fin 67} (hu : u ∈ H) (hTen : spokes G H u = 10) : bareDegree G u = 10 := by
  have hEmpty : H.filter (Bare G u) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvH, huv⟩ := mem_filter.mp hv
    exact c.twelve_ten_spokes_no_high hAlpha hu hvH hTen huv
  have hSplit : bareDegree G u = spokes G H u + bareContacts G H u := by
    simpa [bareDegree, bareContacts, spokes, lows] using
      (bareContacts_partition (I := univ) (H := H) (G := G) u).symm
  simpa [bareContacts, hEmpty, hTen] using hSplit

open Classical in
private theorem Context.twelve_high_contacts_le_three_spoke_deficit (c : Context G H)
    (hAlpha : G.indepNum = 12) {v : Fin 67} (hv : v ∈ H) :
    bareContacts G H v ≤ 3 * (10 - spokes G H v) := by
  by_cases hTen : spokes G H v = 10
  · by_contra! hPos
    have hPositive : 0 < (H.filter (Bare G v)).card := by
      change 3 * (10 - spokes G H v) < (H.filter (Bare G v)).card at hPos
      omega
    obtain ⟨w, hw⟩ := card_pos.mp hPositive
    exact c.twelve_ten_spokes_no_high hAlpha hv (mem_filter.mp hw).1 hTen (mem_filter.mp hw).2
  · have hCap := c.twelve_spokes_ten hAlpha v
    have hDegree := bare_degree_le_independence_number G v
    have hSplit : bareDegree G v = spokes G H v + bareContacts G H v := by
      simpa [bareDegree, bareContacts, spokes, lows] using
        (bareContacts_partition (I := univ) (H := H) (G := G) v).symm
    omega

open Classical in
/-- A ten-spoke center's bare low ten cannot have a local endpoint through rank twelve. -/
theorem Context.twelve_spokes_nine (c : Context G H) (hAlpha : G.indepNum = 12) :
    ∀ u ∈ H, spokes G H u ≤ 9 := by
  intro u hu
  by_contra! hLarge
  have hTen : spokes G H u = 10 := by have := c.twelve_spokes_ten hAlpha u; omega
  let C := (lows H).filter (Bare G u)
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC : C.card = 10 := hTen
  have hInd : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hMax := hI.card_le_indepNum
  have hWidth := low_chain_high_bound hCL hChain
  have hLow := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hCap := c.raw_rank_cap (I := I)
  rw [hAlpha] at hCap
  have hCases : I.card = 10 ∨ I.card = 11 ∨ I.card = 12 := by omega
  rcases hCases with h10 | h11 | h12
  · simp [rankFloor, h10] at hFloor
    omega
  · simp [rankFloor, h11] at hFloor
    omega
  · simp [rankFloor, h12] at hFloor
    have hMove : m = 2 := by omega
    subst m
    let S := I ∩ H
    let U := (H \ I).erase u
    let δ := ∑ v ∈ S, (10 - spokes G H v)
    let σ := ∑ w ∈ U, (2 - bareContacts G S w)
    obtain ⟨huI, _⟩ := retained_center_contact hOld hI hChain (by omega)
    have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
    have hRetain : 8 ≤ bareContacts G (I \ H) u := by
      have hPart := card_sdiff_add_card_inter C I
      refine (show 8 ≤ (C ∩ I).card by omega).trans (card_le_card ?_)
      intro v hv
      obtain ⟨hvC, hvI⟩ := mem_inter.mp hv
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvI, (mem_sdiff.mp (hCL hvC)).2⟩, hOld v hvC⟩
    have hDef : (∑ v ∈ S, spokes G H v) + δ = 10 * S.card := by
      dsimp only [δ]
      rw [← sum_add_distrib]
      calc
        _ = ∑ _v ∈ S, (10 : Nat) := sum_congr rfl fun v hv =>
          Nat.add_sub_of_le (c.twelve_spokes_ten hAlpha v)
        _ = _ := by simp [Nat.mul_comm]
    have hMark := c.marked_spoke_budget hI huOut
    change effective G I + bareContacts G (I \ H) u + σ ≤
      5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMark
    change S.card ≤ 2 * 2 at hWidth
    change (I \ H).card + S.card = I.card at hLow
    change (H \ I).card + S.card = 11 at hHigh
    have hCost : δ + σ ≤ 2 := by omega
    have hTargets : 6 ≤ U.card := by
      change 6 ≤ ((H \ I).erase u).card
      rw [card_erase_of_mem huOut]
      omega
    have hContactCap : (∑ w ∈ U, bareContacts G S w) ≤ 3 * δ := by
      rw [sum_bareContacts_comm U S, mul_sum]
      apply sum_le_sum
      intro v hv
      have hU : U ⊆ H := (erase_subset _ _).trans sdiff_subset
      have hBound : bareContacts G U v ≤ bareContacts G H v :=
        card_le_card (filter_subset_filter _ hU)
      exact hBound.trans (c.twelve_high_contacts_le_three_spoke_deficit hAlpha (mem_inter.mp hv).2)
    have hCross := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S U
    change (∑ w ∈ U, bareContacts G S w) + σ = 2 * U.card + _ at hCross
    omega

end
end Erdos151.Order67.ElevenHighThirteen

#print axioms Erdos151.Order67.ElevenHighThirteen.Context.twelve_spokes_ten
#print axioms Erdos151.Order67.ElevenHighThirteen.Context.twelve_ten_spokes_grade
#print axioms Erdos151.Order67.ElevenHighThirteen.Context.twelve_spokes_nine
