import Order67AtMostFourHighVerifiedFloors
import Order67OrdinaryTerminalBudget

/-! Upper ordinary-independence ranks for eight high vertices. -/
namespace Erdos151.Order67.EightHighUpper

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

structure Context (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) where
  fourFree : G.CliqueFree 4
  no14 : ∀ S, Safe G S → S.card ≤ 13
  eight : H.card = 8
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

theorem Context.low_size (c : Context G H) : (lows H).card = 59 := by
  simp [lows, card_sdiff, c.eight]

theorem Context.high_partition (c : Context G H) (I : Finset (Fin 67)) :
    (H \ I).card + (I ∩ H).card = 8 := by
  rw [inter_comm I H, card_sdiff_add_card_inter, c.eight]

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
  have hWidth : (I ∩ H).card ≤ 8 := (card_le_card inter_subset_right).trans_eq c.eight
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
end Erdos151.Order67.EightHighUpper

namespace Erdos151.Order67.EightHighUpper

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
end Erdos151.Order67.EightHighUpper

namespace Erdos151.Order67.EightHighUpper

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
end Erdos151.Order67.EightHighUpper

namespace Erdos151.Order67.EightHighUpper

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}


end
end Erdos151.Order67.EightHighUpper


namespace Erdos151.Order67.EightHighUpper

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
end Erdos151.Order67.EightHighUpper

namespace Erdos151.Order67.EightHighUpper

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

def rankFloor (n : Nat) : Nat :=
  if n = 9 then 52 else if n = 10 then 63 else if n = 11 then 74 else if n = 12 then 84 else 95

open Classical in
/-- The verified local floor, uniformly at ranks ten through thirteen. -/
theorem Context.local_rank_floor (c : Context G H) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hLower : 9 ≤ I.card) (hUpper : I.card ≤ 13) : rankFloor I.card ≤ effective G I := by
  have hCases : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 ∨ I.card = 12 ∨ I.card = 13 := by omega
  rcases hCases with h | h | h | h | h
  · have hh := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal h
    simpa [rankFloor, h, effective] using hh
  · have hh := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal h
    simpa [rankFloor, h, effective] using hh
  · have hh := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal h
    simpa [rankFloor, h, effective] using hh
  · have hh := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal h
    simpa [rankFloor, h, effective] using hh
  · have hh := effective_floor_at_independent_thirteen c.no14 hI h
    simpa [rankFloor, h, effective] using hh

open Classical in
/-- None of the retained rows used in the two upper-rank spoke reductions
can be ordinary local. -/
theorem Context.retained_chain_nonlocal (c : Context G H)
    {a k s m : Nat} {C I : Finset (Fin 67)} {u : Fin 67}
    (hAlpha : G.indepNum = a)
    (hPattern : (a = 12 ∧ k = 9 ∧ s = 9) ∨
      (a = 13 ∧ k = 10 ∧ s = 10) ∨ (a = 13 ∧ k = 9 ∧ s = 9))
    (hm : 1 ≤ m ∧ m ≤ 4) (hu : u ∈ H) (hCSize : C.card = k)
    (hCLow : C ⊆ lows H) (hOld : ∀ x ∈ C, Bare G u x)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ s)
    (hI : G.IsIndepSet I) (hChain : EnlargementChain C I m) : ¬ OrdinaryLocal G I := by
  intro hLocal
  have hChainBounds := enlargement_chain_bounds hChain
  have hIUpper := hI.card_le_indepNum
  have hWidth := low_chain_high_bound hCLow hChain
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hRaw := c.retained_raw_budget hOld hI hChain (by rcases hPattern with h | h | h <;> omega)
    (s := a) (fun v hv => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hMarked := c.retained_spoke_budget hu hCLow hOld hI hChain
    (by rcases hPattern with h | h | h <;> omega) (s := s)
    (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hLower : 10 ≤ I.card := by rcases hPattern with h | h | h <;> omega
  have hUpper : I.card ≤ 13 := by rcases hPattern with h | h | h <;> omega
  have hFloor := c.local_rank_floor hI hLocal (by omega) hUpper
  have hSize : I.card = k + m := by omega
  rw [hSize] at hFloor
  have hMoves : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hPattern with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hMoves with rfl | rfl | rfl | rfl <;> simp [rankFloor] at hFloor <;> omega

open Classical in
/-- Starting from k bare low neighbors in one of the three upper-rank
profiles forces an impossible chain of ordinary enlargements. -/
theorem Context.upper_spoke_reduction (c : Context G H)
    {a k s : Nat} (hAlpha : G.indepNum = a)
    (hPattern : (a = 12 ∧ k = 9 ∧ s = 9) ∨
      (a = 13 ∧ k = 10 ∧ s = 10) ∨ (a = 13 ∧ k = 9 ∧ s = 9))
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ s) {u : Fin 67} (hu : u ∈ H) :
    spokes G H u < k := by
  by_contra! hLarge
  let N := (lows H).filter (Bare G u)
  have hN : k ≤ N.card := hLarge
  obtain ⟨C, hCN, hCSize⟩ := exists_subset_card_eq hN
  have hC : G.IsIndepSet C := (bareNeighbors_independent G (lows H) u).mono (coe_subset.mpr hCN)
  have hCLow : C ⊆ lows H := hCN.trans (filter_subset _ _)
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp (hCN hx)).2
  have hCNot : ¬ OrdinaryLocal G C := by
    intro hLocal
    have hRaw := bareDegree_sum_eq_effective_add_excess hC
    have hCap := c.low_raw_cap hCLow
    rcases hPattern with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hC hLocal (by omega)
      omega
    · have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hC hLocal (by omega)
      omega
    · have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hC hLocal (by omega)
      omega
  obtain ⟨J, hJ, hStep1⟩ := exists_ordinary_enlargement_step hC hCNot
  have hChain1 : EnlargementChain C J 1 := .step hStep1.size hStep1.lost (.refl J)
  have hJNot := c.retained_chain_nonlocal hAlpha hPattern (by omega) hu hCSize hCLow hOld hSpokes hJ hChain1
  obtain ⟨K, hK, hStep2⟩ := exists_ordinary_enlargement_step hJ hJNot
  have hChain2 : EnlargementChain C K 2 := .step hStep1.size hStep1.lost
    (.step hStep2.size hStep2.lost (.refl K))
  have hKNot := c.retained_chain_nonlocal hAlpha hPattern (by omega) hu hCSize hCLow hOld hSpokes hK hChain2
  obtain ⟨T, hT, hStep3⟩ := exists_ordinary_enlargement_step hK hKNot
  have hChain3 : EnlargementChain C T 3 := .step hStep1.size hStep1.lost
    (.step hStep2.size hStep2.lost (.step hStep3.size hStep3.lost (.refl T)))
  have hTNot := c.retained_chain_nonlocal hAlpha hPattern (by omega) hu hCSize hCLow hOld hSpokes hT hChain3
  obtain ⟨U, hU, hStep4⟩ := exists_ordinary_enlargement_step hT hTNot
  have hChain4 : EnlargementChain C U 4 := .step hStep1.size hStep1.lost
    (.step hStep2.size hStep2.lost (.step hStep3.size hStep3.lost (.step hStep4.size hStep4.lost (.refl U))))
  have hUBounds := enlargement_chain_bounds hChain4
  have hUpper := hU.card_le_indepNum
  have hSize : U.card = a := by rcases hPattern with h | h | h <;> omega
  have hLocal := ordinary_local_of_maximum_independent hU (by omega)
  exact c.retained_chain_nonlocal hAlpha hPattern (by omega) hu hCSize hCLow hOld hSpokes hU hChain4 hLocal

end
end Erdos151.Order67.EightHighUpper

namespace Erdos151.Order67.EightHighUpper

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- At independence twelve, all highs have at most eight low spokes. -/
theorem Context.twelve_spokes_eight (c : Context G H) (hAlpha : G.indepNum = 12) :
    ∀ v ∈ H, spokes G H v ≤ 8 := by
  have hNine (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 9 := by
    have h := c.spokes_three_below hAlpha (Or.inr (Or.inl rfl)) hv
    omega
  intro v hv
  have h := c.upper_spoke_reduction hAlpha (Or.inl ⟨rfl, rfl, rfl⟩) hNine hv
  omega

open Classical in
/-- At independence thirteen, the two spoke reductions give c≤8. -/
theorem Context.thirteen_spokes_eight (c : Context G H) (hAlpha : G.indepNum = 13) :
    ∀ v ∈ H, spokes G H v ≤ 8 := by
  have hTen (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 10 := by
    have h := c.spokes_three_below hAlpha (Or.inr (Or.inr rfl)) hv
    omega
  have hNine (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 9 := by
    have h := c.upper_spoke_reduction hAlpha (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hTen hv
    omega
  intro v hv
  have h := c.upper_spoke_reduction hAlpha (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hNine hv
  omega

open Classical in
/-- Eight highs cannot coexist with ordinary independence thirteen. -/
theorem Context.thirteen_impossible (c : Context G H) (hAlpha : G.indepNum = 13) : False := by
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.isIndepSet
  have hI13 : I.card = 13 := by have := hMax.card_eq; omega
  have hFloor := effective_floor_at_independent_thirteen c.no14 hI hI13
  change 95 ≤ effective G I at hFloor
  have hSpoke := c.thirteen_spokes_eight hAlpha
  have hCap := c.effective_rank_cap hI (s := 8) (fun v hv => hSpoke v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hWidth : (I ∩ H).card ≤ 8 := (card_le_card inter_subset_right).trans_eq c.eight
  omega

end
end Erdos151.Order67.EightHighUpper

namespace Erdos151.Order67.EightHighUpper

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- At independence twelve every maximum set contains all eight highs;
each high is independent of the others and has exactly eight low spokes. -/
theorem Context.twelve_saturated (c : Context G H) (hAlpha : G.indepNum = 12)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI12 : I.card = 12) :
    H ⊆ I ∧ G.IsIndepSet H ∧ (∀ v ∈ H, spokes G H v = 8) := by
  have hLocal := ordinary_local_of_maximum_independent hI (by omega)
  have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal hI12
  change 84 ≤ effective G I at hFloor
  have hSpoke := c.twelve_spokes_eight hAlpha
  have hCap := c.effective_rank_cap hI (s := 8) (fun v hv => hSpoke v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hWidth : (I ∩ H).card ≤ 8 := (card_le_card inter_subset_right).trans_eq c.eight
  have hFull : (I ∩ H).card = 8 := by omega
  have hEq : I ∩ H = H := eq_of_subset_of_card_le inter_subset_right (by rw [hFull, c.eight])
  have hAll : H ⊆ I := by
    intro v hv
    have hv' : v ∈ I ∩ H := by rw [hEq]; exact hv
    exact (mem_inter.mp hv').1
  have hHInd := hI.mono (coe_subset.mpr hAll)
  have hOmit : H \ I = ∅ := sdiff_eq_empty_iff_subset.mpr hAll
  have hLowCard : (I \ H).card = 4 := by omega
  have hMarked := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  change effective G I + _ ≤ 5 * (I \ H).card +
    (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card at hMarked
  rw [hOmit, card_empty, hEq, hLowCard] at hMarked
  simp only [sum_empty, add_zero, mul_zero] at hMarked
  have hSum : (∑ v ∈ H, spokes G H v) = ∑ _v ∈ H, (8 : Nat) := by
    have hUpper := sum_le_sum (s := H) hSpoke
    simp only [sum_const, smul_eq_mul, c.eight] at hUpper ⊢
    omega
  have hEach := (sum_eq_sum_iff_of_le (fun v hv => hSpoke v hv)).mp hSum
  exact ⟨hAll, hHInd, fun v hv => hEach v hv⟩

end
end Erdos151.Order67.EightHighUpper

namespace Erdos151.Order67.EightHighUpper

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- At independence twelve, a chain of one to three enlargements from a
low eight cannot terminate locally when high bare grades are at most eight. -/
theorem Context.twelve_low_eight_chain_nonlocal (c : Context G H)
    {C I : Finset (Fin 67)} {m : Nat}
    (hC8 : C.card = 8) (hCLow : C ⊆ lows H) (hI : G.IsIndepSet I)
    (hChain : EnlargementChain C I m) (hm : 1 ≤ m ∧ m ≤ 3)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8) : ¬ OrdinaryLocal G I := by
  intro hLocal
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := low_chain_high_bound hCLow hChain
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := 8)
    (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hSize : I.card = 8 + m := by omega
  rw [hSize] at hFloor
  have hCases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hCases with rfl | rfl | rfl <;> simp [rankFloor] at hFloor <;> omega

open Classical in
/-- Eight highs cannot coexist with ordinary independence twelve. -/
theorem Context.twelve_impossible (c : Context G H) (hAlpha : G.indepNum = 12) : False := by
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.isIndepSet
  have hI12 : I.card = 12 := by have := hMax.card_eq; omega
  obtain ⟨hAll, hHInd, hSpoke⟩ := c.twelve_saturated hAlpha hI hI12
  have hGrade (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 8 := by
    let B := univ.filter (Bare G v)
    have hBSub : B ⊆ lows H := by
      intro x hx
      obtain ⟨_, hvx⟩ := mem_filter.mp hx
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      intro hxH
      exact hHInd hv hxH hvx.1.ne hvx.1
    have hEq : B = (lows H).filter (Bare G v) := by
      ext x
      constructor
      · intro hx
        exact mem_filter.mpr ⟨hBSub hx, (mem_filter.mp hx).2⟩
      · intro hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    change B.card ≤ 8
    rw [hEq]
    exact (hSpoke v hv).le
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < H.card by rw [c.eight]; decide)
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := hSpoke u hu
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have huC : u ∉ C := fun huC => (mem_sdiff.mp (hCLow huC)).2 hu
  have hCNot : ¬ OrdinaryLocal G C := by
    intro hLocal
    have hOrd := ordinary_local_deficit_private_excess_bound c.fourFree hC hLocal
      (P := ∅) (empty_subset _) (by simp) (fun v _ => c.degree v)
    have hCharge := single_le_sum (f := fun z => bareContacts G C z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huC⟩)
    have hContact : bareContacts G C u = 8 := by
      change (C.filter (Bare G u)).card = 8
      rw [filter_eq_self.mpr hOld, hC8]
    rw [hContact] at hCharge
    simp only [card_empty, add_zero] at hOrd
    omega
  obtain ⟨J, hJ, hStep1⟩ := exists_ordinary_enlargement_step hC hCNot
  have hChain1 : EnlargementChain C J 1 := .step hStep1.size hStep1.lost (.refl J)
  have hJNot := c.twelve_low_eight_chain_nonlocal hC8 hCLow hJ hChain1 (by omega) hGrade
  obtain ⟨K, hK, hStep2⟩ := exists_ordinary_enlargement_step hJ hJNot
  have hChain2 : EnlargementChain C K 2 := .step hStep1.size hStep1.lost
    (.step hStep2.size hStep2.lost (.refl K))
  have hKNot := c.twelve_low_eight_chain_nonlocal hC8 hCLow hK hChain2 (by omega) hGrade
  obtain ⟨T, hT, hStep3⟩ := exists_ordinary_enlargement_step hK hKNot
  have hChain3 : EnlargementChain C T 3 := .step hStep1.size hStep1.lost
    (.step hStep2.size hStep2.lost (.step hStep3.size hStep3.lost (.refl T)))
  have hTNot := c.twelve_low_eight_chain_nonlocal hC8 hCLow hT hChain3 (by omega) hGrade
  obtain ⟨U, hU, hStep4⟩ := exists_ordinary_enlargement_step hT hTNot
  have hChain4 : EnlargementChain C U 4 := .step hStep1.size hStep1.lost
    (.step hStep2.size hStep2.lost (.step hStep3.size hStep3.lost (.step hStep4.size hStep4.lost (.refl U))))
  have hBounds := enlargement_chain_bounds hChain4
  have hU12 : U.card = 12 := by omega
  have huU := (retained_center_contact hOld hU hChain4 (by omega)).1
  have hUAll := (c.twelve_saturated hAlpha hU hU12).1
  exact huU (hUAll hu)

end
end Erdos151.Order67.EightHighUpper

#print axioms Erdos151.Order67.EightHighUpper.Context.spokes_three_below
#print axioms Erdos151.Order67.EightHighUpper.Context.twelve_impossible
#print axioms Erdos151.Order67.EightHighUpper.Context.thirteen_impossible
