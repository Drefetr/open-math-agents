import Order67NineHighRankSupport

/-! Independence-eleven spoke saturation for nine high vertices. -/
namespace Erdos151.Order67.NineHighUpper

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.marked_spoke_budget (c : Context G H) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hu : u ∈ H \ I) :
    effective G I + bareContacts G (I \ H) u +
      (∑ v ∈ (H \ I).erase u, (2 - bareContacts G (I ∩ H) v)) ≤
    5 * (I \ H).card + (∑ x ∈ I ∩ H, spokes G H x) + 2 * (H \ I).card := by
  let charge (v : Fin 67) := if v = u then bareContacts G (I \ H) v else
    2 - bareContacts G (I ∩ H) v
  have hMark := bare_packing_marked_cap (H := H) {u} hI
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  simp only [mem_singleton] at hMark
  change (∑ x ∈ I, bareDegree G x) + (∑ v ∈ H \ I, charge v) ≤ _ at hMark
  rw [← sum_erase_add _ _ hu] at hMark
  have hRest : (∑ v ∈ (H \ I).erase u, charge v) =
      ∑ v ∈ (H \ I).erase u, (2 - bareContacts G (I ∩ H) v) :=
    sum_congr rfl fun v hv => by simp [charge, ne_of_mem_erase hv]
  have hCenter : charge u = bareContacts G (I \ H) u := by simp [charge]
  rw [hRest, hCenter, bareDegree_sum_eq_effective_add_excess hI] at hMark
  change effective G I + _ + ((∑ v ∈ (H \ I).erase u, (2 - bareContacts G (I ∩ H) v)) +
    bareContacts G (I \ H) u) ≤ 5 * (I \ H).card +
      (∑ x ∈ I ∩ H, spokes G H x) + 2 * (H \ I).card + _ at hMark
  omega

open Classical in
private theorem grade_split (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (v : Fin 67) :
    bareDegree G v = spokes G H v + bareContacts G H v := by
  have h := bareContacts_partition (G := G) (I := (univ : Finset (Fin 67))) (H := H) v
  simpa only [univ_inter, bareDegree, bareContacts] using h.symm

set_option maxHeartbeats 4000000 in
open Classical in
theorem Context.eleven_spokes_eight (c : Context G H) (hAlpha : G.indepNum = 11) :
    ∀ u ∈ H, spokes G H u ≤ 8 := by
  have hNine (v : Fin 67) : spokes G H v ≤ 9 := by
    have h := c.spokes_two_below (by omega) (by omega) v
    omega
  intro u hu
  by_contra! hLarge
  let C := (lows H).filter (Bare G u)
  have hC9 : C.card = 9 := by
    change 8 < C.card at hLarge
    have h := hNine u
    change C.card ≤ 9 at h
    omega
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hCNot : ¬ OrdinaryLocal G C := by
    intro hLocal
    have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hC hLocal hC9
    have hRaw := bareDegree_sum_eq_effective_add_excess hC
    have hCap := c.low_raw_cap hCL
    omega
  obtain ⟨J, hJ, hStepJ⟩ := exists_ordinary_enlargement_step hC hCNot
  have hJ10 : J.card = 10 := by have := hStepJ.size; omega
  have hJWidth : (J ∩ H).card ≤ 2 := by
    have h := step_high_bound (H := H) hStepJ
    rw [low_inter_empty hCL, card_empty, zero_add] at h
    exact h
  have hJNot : ¬ OrdinaryLocal G J := by
    intro hLocal
    have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hJ hLocal hJ10
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    have hPart := card_sdiff_add_card_inter J H
    have hCap := c.raw_rank_cap (I := J)
    rw [hAlpha] at hCap
    omega
  obtain ⟨I, hI, hStepI⟩ := exists_ordinary_enlargement_step hJ hJNot
  have hI11 : I.card = 11 := by have := hStepI.size; omega
  let X := I ∩ H
  have hWidth : X.card ≤ 4 := by
    have h := step_high_bound (H := H) hStepI
    change (I ∩ H).card ≤ 4
    omega
  have hChain : EnlargementChain C I 2 :=
    .step hStepJ.size hStepJ.lost (.step hStepI.size hStepI.lost (.refl I))
  have hRetain : 7 ≤ (C ∩ I).card := by
    have h := (enlargement_chain_bounds hChain).2.1
    have hPart := card_sdiff_add_card_inter C I
    omega
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (C ∩ I).card by omega)
  have huI : u ∉ I := by
    intro huI
    have hux := (mem_filter.mp (mem_inter.mp hx).1).2.1
    exact hI huI (mem_inter.mp hx).2 hux.ne hux
  have hCharge : 7 ≤ bareContacts G (I \ H) u := hRetain.trans (card_le_card (by
    intro v hv
    obtain ⟨hvC, hvI⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvI, (mem_sdiff.mp (hCL hvC)).2⟩, (mem_filter.mp hvC).2⟩))
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)) hI11
  change 74 ≤ effective G I at hFloor
  have hMark := c.marked_spoke_budget hI huOut
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  change (I \ H).card + X.card = I.card at hPart
  change (H \ I).card + X.card = 9 at hHigh
  have hEach (v : Fin 67) (_ : v ∈ X) : spokes G H v ≤ 9 := hNine v
  have hSpokeSum := sum_le_sum (s := X) hEach
  rw [sum_const, smul_eq_mul] at hSpokeSum
  change effective G I + bareContacts G (I \ H) u +
    (∑ v ∈ (H \ I).erase u, (2 - bareContacts G X v)) ≤
    5 * (I \ H).card + (∑ v ∈ X, spokes G H v) + 2 * (H \ I).card at hMark
  have hX4 : X.card = 4 := by omega
  have hSpokesEq : (∑ v ∈ X, spokes G H v) = ∑ _v ∈ X, (9 : Nat) := by
    rw [sum_const, smul_eq_mul]
    omega
  have hAll (v : Fin 67) (hv : v ∈ X) : spokes G H v = 9 :=
    (sum_eq_sum_iff_of_le hEach).mp hSpokesEq v hv
  have hCrossEach (v : Fin 67) (hv : v ∈ (H \ I).erase u) : 2 ≤ bareContacts G X v := by
    have hTerm := single_le_sum (s := (H \ I).erase u) (f := fun v => 2 - bareContacts G X v)
      (fun _ _ => Nat.zero_le _) hv
    omega
  have hPeer4 : ((H \ I).erase u).card = 4 := by rw [card_erase_of_mem huOut]; omega
  have hCross := sum_le_sum (s := (H \ I).erase u) hCrossEach
  rw [sum_const, smul_eq_mul, hPeer4] at hCross
  have hCrossMore := sum_le_sum_of_subset_of_nonneg
    (show (H \ I).erase u ⊆ H from (erase_subset _ _).trans sdiff_subset)
    (f := bareContacts G X) (fun _ _ _ => Nat.zero_le _)
  rw [sum_bareContacts_comm H X] at hCrossMore
  have hSome : ∃ v ∈ X, bareDegree G v = 11 := by
    by_contra! hNone
    have hCap := sum_le_sum (s := X) (f := bareContacts G H) (g := fun _ => 1) fun v hv => by
      have hGrade := (bare_degree_le_independence_number G v).trans_eq hAlpha
      have hSplit := grade_split G H v
      have hNine := hAll v hv
      have hNot := hNone v hv
      omega
    rw [sum_const, smul_eq_mul, hX4] at hCap
    omega
  obtain ⟨v, hvX, hv11⟩ := hSome
  let B := univ.filter (Bare G v)
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ v
  have hB11 : B.card = 11 := hv11
  have hvB : v ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hBPart := card_sdiff_add_card_inter B H
  have hBHigh := c.high_partition B
  have hBWidth : (B ∩ H).card = 2 := by
    have hSplit := grade_split G H v
    have hWidth : (B ∩ H).card = bareContacts G H v := by
      unfold bareContacts
      congr 1
      ext x
      simp [B, and_comm]
    have hNine := hAll v hvX
    omega
  have hBContact : bareContacts G (B \ H) v = (B \ H).card := by
    unfold bareContacts
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2)]
  have hBMark := c.marked_spoke_budget hB (mem_sdiff.mpr ⟨(mem_inter.mp hvX).2, hvB⟩)
  have hBSpokes := sum_le_sum (s := B ∩ H) (f := spokes G H) (g := fun _ => 9) fun w _ => hNine w
  rw [sum_const, smul_eq_mul] at hBSpokes
  have hBFloor := effective_floor_at_local_eleven c.fourFree c.no14 hB
    (ordinary_local_of_maximum_independent hB (hB11.trans hAlpha.symm)) hB11
  change 74 ≤ effective G B at hBFloor
  omega

#print axioms Context.eleven_spokes_eight

end
end Erdos151.Order67.NineHighUpper
