import Order67AtMostFourHighVerifiedFloors
import Order67OrdinaryTerminalBudget

/-! Higher ordinary-independence ranks for seven high vertices. -/
namespace Erdos151.Order67.SevenHighHigher

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

structure Context (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) where
  fourFree : G.CliqueFree 4
  no14 : ∀ S, Safe G S → S.card ≤ 13
  seven : H.card = 7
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

theorem Context.low_size (c : Context G H) : (lows H).card = 60 := by
  simp [lows, card_sdiff, c.seven]

theorem Context.high_partition (c : Context G H) (I : Finset (Fin 67)) :
    (H \ I).card + (I ∩ H).card = 7 := by
  rw [inter_comm I H, card_sdiff_add_card_inter, c.seven]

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
  have hWidth : (I ∩ H).card ≤ 7 := (card_le_card inter_subset_right).trans_eq c.seven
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
end Erdos151.Order67.SevenHighHigher

namespace Erdos151.Order67.SevenHighHigher

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- A retained bare low neighborhood charges its center in the marked
contact inequality. -/
theorem Context.retained_spoke_budget (c : Context G H)
    {C I : Finset (Fin 67)} {u : Fin 67} {m s : Nat}
    (hu : u ∈ H) (hCLow : C ⊆ lows H) (hOld : ∀ x ∈ C, Bare G u x)
    (hI : G.IsIndepSet I) (hChain : EnlargementChain C I m)
    (hSmall : m < C.card)
    (hSpoke : ∀ v ∈ I ∩ H, spokes G H v ≤ s) :
    effective G I + (C.card - m) ≤
      5 * (I \ H).card + s * (I ∩ H).card + 2 * (H \ I).card := by
  have hBounds := enlargement_chain_bounds hChain
  have hRetain : C.card - m ≤ (C ∩ I).card := by
    have h := card_sdiff_add_card_inter C I
    omega
  have hPos : 0 < (C ∩ I).card := by omega
  obtain ⟨w, hw⟩ := card_pos.mp hPos
  have huI : u ∉ I := by
    intro huI
    have huw := hOld w (mem_inter.mp hw).1
    exact hI huI (mem_inter.mp hw).2 huw.1.ne huw.1
  have hSub : C ∩ I ⊆ (I \ H).filter (Bare G u) := by
    intro x hx
    have hxC := (mem_inter.mp hx).1
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).2,
      (mem_sdiff.mp (hCLow hxC)).2⟩, hOld x hxC⟩
  have hContact : C.card - m ≤ bareContacts G (I \ H) u := hRetain.trans (card_le_card hSub)
  have hMarked := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  have hSum : (∑ v ∈ I ∩ H, spokes G H v) ≤ s * (I ∩ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := I ∩ H) hSpoke)
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have hCharge := single_le_sum (f := fun z => bareContacts G (I \ H) z)
    (fun _ _ => Nat.zero_le _) huOut
  change effective G I + _ ≤ 5 * (I \ H).card +
    (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card at hMarked
  omega

open Classical in
/-- A one-for-two chain from a low set gains at most two highs per move. -/
theorem low_chain_high_bound {C I : Finset (Fin 67)} {m : Nat}
    (hCLow : C ⊆ lows H) (hChain : EnlargementChain C I m) :
    (I ∩ H).card ≤ 2 * m := by
  have hEmpty := low_inter_empty hCLow
  have h := enlargement_chain_high_count (H := H) hChain
  simp [hEmpty] at h
  omega

end
end Erdos151.Order67.SevenHighHigher

namespace Erdos151.Order67.SevenHighHigher

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- Two enlargements from a−2 bare lows exclude that many spokes. -/
theorem Context.spokes_three_below (c : Context G H) {a : Nat}
    (hAlpha : G.indepNum = a) (ha : a = 11 ∨ a = 12 ∨ a = 13)
    {u : Fin 67} (hu : u ∈ H) : spokes G H u + 3 ≤ a := by
  by_contra! hLarge
  let N := (lows H).filter (Bare G u)
  have hN : a - 2 ≤ N.card := by change a - 2 ≤ spokes G H u; omega
  obtain ⟨C, hCN, hCSize⟩ := exists_subset_card_eq hN
  have hC : G.IsIndepSet C := (bareNeighbors_independent G (lows H) u).mono (coe_subset.mpr hCN)
  have hCLow : C ⊆ lows H := hCN.trans (filter_subset _ _)
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp (hCN hx)).2
  have hCNot : ¬ OrdinaryLocal G C := by
    intro hLocal
    have hRaw := bareDegree_sum_eq_effective_add_excess hC
    have hCap := c.low_raw_cap hCLow
    rcases ha with rfl | rfl | rfl
    · have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hC hLocal (by omega)
      omega
    · have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hC hLocal (by omega)
      omega
    · have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hC hLocal (by omega)
      omega
  obtain ⟨J, hJ, hStep1⟩ := exists_ordinary_enlargement_step hC hCNot
  have hJWidth : (J ∩ H).card ≤ 2 := by
    have h := step_high_bound (H := H) hStep1
    rw [low_inter_empty hCLow] at h
    simp at h
    omega
  have hJNot : ¬ OrdinaryLocal G J := by
    intro hLocal
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    have hCap := c.raw_rank_cap (I := J)
    rw [hAlpha] at hCap
    have hPart := card_sdiff_add_card_inter J H
    have hJSize := hStep1.size
    rcases ha with rfl | rfl | rfl
    · have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hJ hLocal (by omega)
      omega
    · have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal (by omega)
      omega
    · have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hJ hLocal (by omega)
      omega
  obtain ⟨K, hK, hStep2⟩ := exists_ordinary_enlargement_step hJ hJNot
  have hChain : EnlargementChain C K 2 := .step hStep1.size hStep1.lost
    (.step hStep2.size hStep2.lost (.refl K))
  have hKSize : K.card = a := by have h1 := hStep1.size; have h2 := hStep2.size; omega
  have hWidth := low_chain_high_bound hCLow hChain
  have hBudget := c.retained_spoke_budget hu hCLow hOld hK hChain (by omega)
    (s := a - 2) (fun v hv => by
      have h := c.spokes_two_below (by rw [hAlpha]; rcases ha with rfl | rfl | rfl <;> omega)
        (by rw [hAlpha]; rcases ha with rfl | rfl | rfl <;> omega) v
      omega)
  have hPart := card_sdiff_add_card_inter K H
  have hHigh := c.high_partition K
  have hLocal := ordinary_local_of_maximum_independent hK (by omega)
  rcases ha with rfl | rfl | rfl
  · have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hK hLocal (by omega)
    change 74 ≤ effective G K at hFloor
    omega
  · have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hK hLocal (by omega)
    change 84 ≤ effective G K at hFloor
    omega
  · have hFloor := effective_floor_at_independent_thirteen c.no14 hK (by omega)
    change 95 ≤ effective G K at hFloor
    omega

end
end Erdos151.Order67.SevenHighHigher

namespace Erdos151.Order67.SevenHighHigher

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- No high can attain the ordinary independence number as bare grade. -/
theorem Context.bare_grade_one_below (c : Context G H) {a : Nat}
    (hAlpha : G.indepNum = a) (ha : a = 11 ∨ a = 12 ∨ a = 13)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u + 1 ≤ a := by
  have hUpper := bare_degree_le_independence_number G u
  rw [hAlpha] at hUpper
  by_contra! hLarge
  have huGrade : bareDegree G u = a := by omega
  let B := univ.filter (Bare G u)
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hBSize : B.card = a := huGrade
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hHighSub : B ∩ H ⊆ H.erase u := by
    intro x hx
    exact mem_erase.mpr ⟨fun h => huB (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
  have hWidth : (B ∩ H).card ≤ 6 := by
    have h := card_le_card hHighSub
    rw [card_erase_of_mem hu, c.seven] at h
    omega
  have hPart := card_sdiff_add_card_inter B H
  have hHigh := c.high_partition B
  have hContactEq : bareContacts G (B \ H) u = (B \ H).card := by
    change ((B \ H).filter (Bare G u)).card = _
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2)]
  have hContact : a - 6 ≤ bareContacts G (B \ H) u := by rw [hContactEq]; omega
  have hSpoke (v : Fin 67) (hv : v ∈ B ∩ H) : spokes G H v ≤ a - 3 := by
    have h := c.spokes_three_below hAlpha ha (mem_inter.mp hv).2
    omega
  have hMarked := effective_sum_add_low_contacts_to_highs_le (H := H) hB
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  have hSum : (∑ v ∈ B ∩ H, spokes G H v) ≤ (a - 3) * (B ∩ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := B ∩ H) hSpoke)
  have huOut : u ∈ H \ B := mem_sdiff.mpr ⟨hu, huB⟩
  have hCharge := single_le_sum (f := fun z => bareContacts G (B \ H) z)
    (fun _ _ => Nat.zero_le _) huOut
  change effective G B + _ ≤ 5 * (B \ H).card +
    (∑ v ∈ B ∩ H, spokes G H v) + 2 * (H \ B).card at hMarked
  have hLocal := ordinary_local_of_maximum_independent hB (by omega)
  rcases ha with rfl | rfl | rfl
  · have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hB hLocal (by omega)
    change 74 ≤ effective G B at hFloor
    omega
  · have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hB hLocal (by omega)
    change 84 ≤ effective G B at hFloor
    omega
  · have hFloor := effective_floor_at_independent_thirteen c.no14 hB (by omega)
    change 95 ≤ effective G B at hFloor
    omega

end
end Erdos151.Order67.SevenHighHigher

namespace Erdos151.Order67.SevenHighHigher

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- Retained bare neighbors force the center outside the independent row
and contribute to its full bare-contact excess. -/
theorem retained_center_contact {C I : Finset (Fin 67)} {u : Fin 67} {m : Nat}
    (hOld : ∀ x ∈ C, Bare G u x) (hI : G.IsIndepSet I)
    (hChain : EnlargementChain C I m) (hSmall : m < C.card) :
    u ∉ I ∧ C.card - m ≤ bareContacts G I u := by
  have hBounds := enlargement_chain_bounds hChain
  have hRetain : C.card - m ≤ (C ∩ I).card := by
    have h := card_sdiff_add_card_inter C I
    omega
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (C ∩ I).card by omega)
  have huI : u ∉ I := by
    intro huI
    have huw := hOld w (mem_inter.mp hw).1
    exact hI huI (mem_inter.mp hw).2 huw.1.ne huw.1
  have hSub : C ∩ I ⊆ I.filter (Bare G u) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_inter.mp hx).2, hOld x (mem_inter.mp hx).1⟩
  exact ⟨huI, hRetain.trans (card_le_card hSub)⟩

open Classical in
/-- Retained center contacts charge the raw bare-degree cap. -/
theorem Context.retained_raw_budget (c : Context G H)
    {C I : Finset (Fin 67)} {u : Fin 67} {m s : Nat}
    (hOld : ∀ x ∈ C, Bare G u x) (hI : G.IsIndepSet I)
    (hChain : EnlargementChain C I m) (hSmall : m < C.card)
    (hGrade : ∀ v ∈ I ∩ H, bareDegree G v ≤ s) :
    effective G I + (C.card - m - 2) ≤ 5 * (I \ H).card + s * (I ∩ H).card := by
  obtain ⟨huI, hContact⟩ := retained_center_contact hOld hI hChain hSmall
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := s) hGrade
  have huOut : u ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ _, huI⟩
  have hExcess := single_le_sum (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) huOut
  omega

end
end Erdos151.Order67.SevenHighHigher

namespace Erdos151.Order67.SevenHighHigher

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- Three retained-neighbor enlargements sharpen the high spoke cap to
a−4 at ranks eleven through thirteen. -/
theorem Context.spokes_four_below (c : Context G H) {a : Nat}
    (hAlpha : G.indepNum = a) (ha : a = 11 ∨ a = 12 ∨ a = 13)
    {u : Fin 67} (hu : u ∈ H) : spokes G H u + 4 ≤ a := by
  by_contra! hLarge
  let N := (lows H).filter (Bare G u)
  have hN : a - 3 ≤ N.card := by change a - 3 ≤ spokes G H u; omega
  obtain ⟨C, hCN, hCSize⟩ := exists_subset_card_eq hN
  have hC : G.IsIndepSet C := (bareNeighbors_independent G (lows H) u).mono (coe_subset.mpr hCN)
  have hCLow : C ⊆ lows H := hCN.trans (filter_subset _ _)
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp (hCN hx)).2
  have huC : u ∉ C := fun huC => (mem_sdiff.mp (hCLow huC)).2 hu
  have hCContact : bareContacts G C u = C.card := by
    change (C.filter (Bare G u)).card = C.card
    rw [filter_eq_self.mpr hOld]
  have hCNot : ¬ OrdinaryLocal G C := by
    intro hLocal
    rcases ha with rfl | rfl | rfl
    · have hOrd := ordinary_local_deficit_private_excess_bound c.fourFree hC hLocal
        (P := ∅) (empty_subset _) (by simp) (fun v _ => c.degree v)
      have hCharge := single_le_sum (f := fun z => bareContacts G C z - 2)
        (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huC⟩)
      rw [hCContact] at hCharge
      simp only [card_empty, add_zero] at hOrd
      omega
    · have hRaw := bareDegree_sum_eq_effective_add_excess hC
      have hCap := c.low_raw_cap hCLow
      have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hC hLocal (by omega)
      omega
    · have hRaw := bareDegree_sum_eq_effective_add_excess hC
      have hCap := c.low_raw_cap hCLow
      have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hC hLocal (by omega)
      omega
  obtain ⟨J, hJ, hStep1⟩ := exists_ordinary_enlargement_step hC hCNot
  have hChain1 : EnlargementChain C J 1 := .step hStep1.size hStep1.lost (.refl J)
  have hJWidth := low_chain_high_bound hCLow hChain1
  have hJNot : ¬ OrdinaryLocal G J := by
    intro hLocal
    have hRawCap := c.retained_raw_budget hOld hJ hChain1 (by omega) (s := a - 1)
      (fun v hv => by
        have h := c.bare_grade_one_below hAlpha ha (mem_inter.mp hv).2
        omega)
    have hPart := card_sdiff_add_card_inter J H
    have hSize := hStep1.size
    rcases ha with rfl | rfl | rfl
    · have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hJ hLocal (by omega)
      change 52 ≤ effective G J at hFloor
      omega
    · have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hJ hLocal (by omega)
      change 63 ≤ effective G J at hFloor
      omega
    · have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal (by omega)
      change 74 ≤ effective G J at hFloor
      omega
  obtain ⟨K, hK, hStep2⟩ := exists_ordinary_enlargement_step hJ hJNot
  have hChain2 : EnlargementChain C K 2 := .step hStep1.size hStep1.lost
    (.step hStep2.size hStep2.lost (.refl K))
  have hKWidth := low_chain_high_bound hCLow hChain2
  have hKNot : ¬ OrdinaryLocal G K := by
    intro hLocal
    have hMarked := c.retained_spoke_budget hu hCLow hOld hK hChain2 (by omega) (s := a - 3)
      (fun v hv => by have h := c.spokes_three_below hAlpha ha (mem_inter.mp hv).2; omega)
    have hPart := card_sdiff_add_card_inter K H
    have hHigh := c.high_partition K
    have h1 := hStep1.size
    have h2 := hStep2.size
    rcases ha with rfl | rfl | rfl
    · have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hK hLocal (by omega)
      change 63 ≤ effective G K at hFloor
      omega
    · have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hK hLocal (by omega)
      change 74 ≤ effective G K at hFloor
      omega
    · have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hK hLocal (by omega)
      change 84 ≤ effective G K at hFloor
      omega
  obtain ⟨T, hT, hStep3⟩ := exists_ordinary_enlargement_step hK hKNot
  have hChain3 : EnlargementChain C T 3 := .step hStep1.size hStep1.lost
    (.step hStep2.size hStep2.lost (.step hStep3.size hStep3.lost (.refl T)))
  have hTWidth := low_chain_high_bound hCLow hChain3
  have hMarked := c.retained_spoke_budget hu hCLow hOld hT hChain3 (by omega) (s := a - 3)
    (fun v hv => by have h := c.spokes_three_below hAlpha ha (mem_inter.mp hv).2; omega)
  have hPart := card_sdiff_add_card_inter T H
  have hHigh := c.high_partition T
  have h1 := hStep1.size
  have h2 := hStep2.size
  have h3 := hStep3.size
  have hTSize : T.card = a := by omega
  have hLocal := ordinary_local_of_maximum_independent hT (by omega)
  rcases ha with rfl | rfl | rfl
  · have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hT hLocal (by omega)
    change 74 ≤ effective G T at hFloor
    omega
  · have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hT hLocal (by omega)
    change 84 ≤ effective G T at hFloor
    omega
  · have hFloor := effective_floor_at_independent_thirteen c.no14 hT (by omega)
    change 95 ≤ effective G T at hFloor
    omega

open Classical in
/-- Seven highs cannot occur when ordinary independence is eleven, twelve,
or thirteen. -/
theorem Context.higher_independence_impossible (c : Context G H) {a : Nat}
    (hAlpha : G.indepNum = a) (ha : a = 11 ∨ a = 12 ∨ a = 13) : False := by
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.isIndepSet
  have hISize : I.card = a := by have := hMax.card_eq; omega
  have hSpoke (v : Fin 67) (hv : v ∈ I ∩ H) : spokes G H v ≤ a - 4 := by
    have h := c.spokes_four_below hAlpha ha (mem_inter.mp hv).2
    omega
  have hCap := c.effective_rank_cap hI hSpoke
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hWidth : (I ∩ H).card ≤ 7 := (card_le_card inter_subset_right).trans_eq c.seven
  have hLocal := ordinary_local_of_maximum_independent hI (by omega)
  rcases ha with rfl | rfl | rfl
  · have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal (by omega)
    change 74 ≤ effective G I at hFloor
    omega
  · have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal (by omega)
    change 84 ≤ effective G I at hFloor
    omega
  · have hFloor := effective_floor_at_independent_thirteen c.no14 hI (by omega)
    change 95 ≤ effective G I at hFloor
    omega

end
end Erdos151.Order67.SevenHighHigher

#print axioms Erdos151.Order67.SevenHighHigher.Context.higher_independence_impossible
