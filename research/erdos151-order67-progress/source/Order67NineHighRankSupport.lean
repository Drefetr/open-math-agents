import Order67AtMostFourHighVerifiedFloors
import Order67OrdinaryTerminalBudget

/-! Upper ordinary-independence ranks for eight high vertices. -/
namespace Erdos151.Order67.NineHighUpper

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

structure Context (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) where
  fourFree : G.CliqueFree 4
  no14 : ∀ S, Safe G S → S.card ≤ 13
  nine : H.card = 9
  highGrade : ∀ v ∈ H, 6 ≤ bareDegree G v
  lowGrade : ∀ v ∉ H, bareDegree G v ≤ 5

abbrev lows (H : Finset (Fin 67)) := univ \ H
abbrev spokes (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (v : Fin 67) :=
  bareContacts G (lows H) v
abbrev effective (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) :=
  ∑ v ∈ univ \ I, min (bareContacts G I v) 2

open Classical in
theorem Context.degree (c : Context G H) (v : Fin 67) : G.degree v ≤ 13 := by
  simpa using c.no14 (G.neighborFinset v)
    (Erdos151.Pack_Clique151Pivot_good_neighborhood G c.fourFree v)

theorem Context.low_size (c : Context G H) : (lows H).card = 58 := by
  simp [lows, card_sdiff, c.nine]

theorem Context.high_partition (c : Context G H) (I : Finset (Fin 67)) :
    (H \ I).card + (I ∩ H).card = 9 := by
  rw [inter_comm I H, card_sdiff_add_card_inter, c.nine]

theorem low_inter_empty {J : Finset (Fin 67)} (hJ : J ⊆ lows H) : J ∩ H = ∅ := by
  exact eq_empty_iff_forall_notMem.mpr fun v hv =>
    (mem_sdiff.mp (hJ (mem_inter.mp hv).1)).2 (mem_inter.mp hv).2

theorem step_high_bound {J K : Finset (Fin 67)} (h : OrdinaryEnlargementStep G J K) :
    (K ∩ H).card ≤ (J ∩ H).card + 2 := by
  have chain : EnlargementChain J K 1 := .step h.size h.lost (.refl K)
  have hCount := enlargement_chain_high_count (H := H) chain
  omega

theorem Context.low_raw_cap (c : Context G H) {J : Finset (Fin 67)} (hJ : J ⊆ lows H) :
    (∑ v ∈ J, bareDegree G v) ≤ 5 * J.card := by
  have h := sum_le_sum (s := J) fun v hv => c.lowGrade v (mem_sdiff.mp (hJ hv)).2
  simpa [Nat.mul_comm] using h

theorem Context.raw_rank_cap (c : Context G H) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * (I \ H).card + G.indepNum * (I ∩ H).card :=
  independent_bare_sum_high_low_cap c.lowGrade (fun v _ => bare_degree_le_independence_number G v)

open Classical in
/-- Effective grade at an independent rank, with the high/low cut explicit. -/
theorem Context.effective_rank_cap (c : Context G H) {s : Nat} (hI : G.IsIndepSet I)
    (hSpokes : ∀ v ∈ I ∩ H, spokes G H v ≤ s) :
    effective G I ≤ 5 * (I \ H).card + s * (I ∩ H).card + 2 * (H \ I).card := by
  have h := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  have hSpokeSum : (∑ v ∈ I ∩ H, spokes G H v) ≤ s * (I ∩ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := I ∩ H) hSpokes)
  change effective G I + _ ≤ 5 * (I \ H).card +
    (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card at h
  omega

open Classical in
/-- A maximum eleven-, twelve-, or thirteen-set uses at least four highs. -/
theorem Context.maximum_four_highs (c : Context G H)
    (hLower : 11 ≤ G.indepNum) (hUpper : G.indepNum ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = G.indepNum) : 4 ≤ (I ∩ H).card := by
  have hLocal := ordinary_local_of_maximum_independent hI hSize
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := c.raw_rank_cap (I := I)
  have hPart := card_sdiff_add_card_inter I H
  have hWidth : (I ∩ H).card ≤ 9 := (card_le_card inter_subset_right).trans_eq c.nine
  have hCases : G.indepNum = 11 ∨ G.indepNum = 12 ∨ G.indepNum = 13 := by omega
  rcases hCases with h11 | h12 | h13
  · have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal (by omega)
    rw [h11] at hCap
    omega
  · have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal (by omega)
    rw [h12] at hCap
    omega
  · have hFloor := effective_floor_at_independent_thirteen c.no14 hI (by omega)
    rw [h13] at hCap
    omega

open Classical in
/-- The previous width bound forces low independence two below the maximum. -/
theorem Context.low_independence_two_below (c : Context G H)
    (hLower : 11 ≤ G.indepNum) (hUpper : G.indepNum ≤ 13)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJL : J ⊆ lows H) :
    J.card + 2 ≤ G.indepNum := by
  by_contra! hLarge
  obtain ⟨K, hKJ, hKSize⟩ := exists_subset_card_eq (show G.indepNum - 1 ≤ J.card by omega)
  have hK : G.IsIndepSet K := hJ.mono (coe_subset.mpr hKJ)
  have hKL : K ⊆ lows H := hKJ.trans hJL
  have hEmpty : K ∩ H = ∅ := low_inter_empty hKL
  have hLocal : OrdinaryLocal G K := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hK hNot
    have hJSize : J.card = G.indepNum := by have := hStep.size; omega
    have hGain := step_high_bound (H := H) hStep
    rw [hEmpty] at hGain
    have hFour := c.maximum_four_highs hLower hUpper hJ hJSize
    simp at hGain
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hK
  have hCap := c.low_raw_cap hKL
  have hCases : G.indepNum = 11 ∨ G.indepNum = 12 ∨ G.indepNum = 13 := by omega
  rcases hCases with h11 | h12 | h13
  · have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hK hLocal (by omega)
    omega
  · have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hK hLocal (by omega)
    omega
  · have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hK hLocal (by omega)
    omega

open Classical in
/-- The low independence bound caps every high's low spokes. -/
theorem Context.spokes_two_below (c : Context G H)
    (hLower : 11 ≤ G.indepNum) (hUpper : G.indepNum ≤ 13) (u : Fin 67) :
    spokes G H u + 2 ≤ G.indepNum := by
  let C := (lows H).filter (Bare G u)
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  exact c.low_independence_two_below hLower hUpper hC (filter_subset _ _)


end
end Erdos151.Order67.NineHighUpper


#print axioms Erdos151.Order67.NineHighUpper.Context.spokes_two_below
