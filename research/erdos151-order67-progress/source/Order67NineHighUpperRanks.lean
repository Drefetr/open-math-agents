import Order67NineHighRankSupport

namespace Erdos151.Order67.NineHighUpper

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
end Erdos151.Order67.NineHighUpper


namespace Erdos151.Order67.NineHighUpper

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- Two enlargements from a−2 bare lows exclude that many spokes. -/
theorem Context.spokes_three_below (c : Context G H) {a : Nat}
    (hAlpha : G.indepNum = a) (ha : a = 13)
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
    have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hC hLocal (by omega)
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
    rw [hAlpha, ha] at hCap
    have hPart := card_sdiff_add_card_inter J H
    have hJSize := hStep1.size
    have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hJ hLocal (by omega)
    omega
  obtain ⟨K, hK, hStep2⟩ := exists_ordinary_enlargement_step hJ hJNot
  have hChain : EnlargementChain C K 2 := .step hStep1.size hStep1.lost
    (.step hStep2.size hStep2.lost (.refl K))
  have hKSize : K.card = a := by have h1 := hStep1.size; have h2 := hStep2.size; omega
  have hWidth := low_chain_high_bound hCLow hChain
  have hBudget := c.retained_spoke_budget hu hCLow hOld hK hChain (by omega)
    (s := a - 2) (fun v hv => by
      have h := c.spokes_two_below (by rw [hAlpha]; omega)
        (by rw [hAlpha]; omega) v
      omega)
  simp only [ha] at hBudget
  have hPart := card_sdiff_add_card_inter K H
  have hHigh := c.high_partition K
  have hLocal := ordinary_local_of_maximum_independent hK (by omega)
  have hFloor := effective_floor_at_independent_thirteen c.no14 hK (by omega)
  change 95 ≤ effective G K at hFloor
  omega

end
end Erdos151.Order67.NineHighUpper


namespace Erdos151.Order67.NineHighUpper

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
end Erdos151.Order67.NineHighUpper

namespace Erdos151.Order67.NineHighUpper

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
    (hPattern : (a = 13 ∧ k = 10 ∧ s = 10))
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
  have hRaw := c.retained_raw_budget hOld hI hChain (by rcases hPattern with h; omega)
    (s := a) (fun v hv => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hMarked := c.retained_spoke_budget hu hCLow hOld hI hChain
    (by rcases hPattern with h; omega) (s := s)
    (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hLower : 10 ≤ I.card := by rcases hPattern with h; omega
  have hUpper : I.card ≤ 13 := by rcases hPattern with h; omega
  have hFloor := c.local_rank_floor hI hLocal (by omega) hUpper
  have hSize : I.card = k + m := by omega
  rw [hSize] at hFloor
  have hMoves : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hPattern with ⟨rfl, rfl, rfl⟩ <;>
    rcases hMoves with rfl | rfl | rfl | rfl <;> simp [rankFloor] at hFloor <;> omega

open Classical in
/-- Starting from k bare low neighbors in one of the three upper-rank
profiles forces an impossible chain of ordinary enlargements. -/
theorem Context.upper_spoke_reduction (c : Context G H)
    {a k s : Nat} (hAlpha : G.indepNum = a)
    (hPattern : (a = 13 ∧ k = 10 ∧ s = 10))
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
    rcases hPattern with ⟨rfl, rfl, rfl⟩
    have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hC hLocal (by omega)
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
  have hSize : U.card = a := by rcases hPattern with h; omega
  have hLocal := ordinary_local_of_maximum_independent hU (by omega)
  exact c.retained_chain_nonlocal hAlpha hPattern (by omega) hu hCSize hCLow hOld hSpokes hU hChain4 hLocal

end
end Erdos151.Order67.NineHighUpper


namespace Erdos151.Order67.NineHighUpper
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- A retained subset of the initial row charges its omitted center. -/
theorem Context.retained_subset_spoke_budget (c : Context G H)
    {C B I : Finset (Fin 67)} {u : Fin 67} {m s : Nat}
    (hu : u ∈ H) (hCLow : C ⊆ lows H) (hCB : C ⊆ B)
    (hOld : ∀ x ∈ C, Bare G u x) (hI : G.IsIndepSet I)
    (hChain : EnlargementChain B I m) (hSmall : m < C.card)
    (hSpoke : ∀ v ∈ I ∩ H, spokes G H v ≤ s) :
    effective G I + (C.card - m) ≤
      5 * (I \ H).card + s * (I ∩ H).card + 2 * (H \ I).card := by
  have hBounds := enlargement_chain_bounds hChain
  have hLost : (C \ I).card ≤ m :=
    (card_le_card (show C \ I ⊆ B \ I from fun x hx =>
      mem_sdiff.mpr ⟨hCB (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩)).trans hBounds.2.1
  have hRetain : C.card - m ≤ (C ∩ I).card := by
    have h := card_sdiff_add_card_inter C I
    omega
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (C ∩ I).card by omega)
  have huI : u ∉ I := by
    intro huI
    have huw := hOld w (mem_inter.mp hw).1
    exact hI huI (mem_inter.mp hw).2 huw.1.ne huw.1
  have hSub : C ∩ I ⊆ (I \ H).filter (Bare G u) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).2,
      (mem_sdiff.mp (hCLow (mem_inter.mp hx).1)).2⟩, hOld x (mem_inter.mp hx).1⟩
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
/-- A nine-spoke center cannot start a row with one bare high neighbor. -/
theorem Context.thirteen_nine_spokes_no_high (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    {u y : Fin 67} (hu : u ∈ H) (hy : y ∈ H)
    (hNine : spokes G H u = 9) (huy : Bare G u y) : False := by
  let C := (lows H).filter (Bare G u)
  let B := insert y C
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hyC : y ∉ C := fun h => (mem_sdiff.mp (hCLow h)).2 hy
  have hC : C.card = 9 := hNine
  have hB : B.card = 10 := by simp [B, hyC, hC]
  have hBH : (B ∩ H).card = 1 := by
    have hCH : C ∩ H = ∅ := low_inter_empty hCLow
    simp [B, insert_inter, hy, hCH]
  have hSub : B ⊆ univ.filter (Bare G u) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨mem_univ _, huy⟩
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have hInd : G.IsIndepSet B :=
    (bareNeighbors_independent G univ u).mono (coe_subset.mpr hSub)
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBH] at hWidth
  have hUpper := hI.card_le_indepNum
  have hm : m ≤ 3 := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := c.raw_rank_cap (I := I)
  rw [hAlpha] at hCap
  have hBudget := c.retained_subset_spoke_budget hu hCLow (subset_insert y C) hOld hI hChain
    (by omega) (s := 9) (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hSize : I.card = 10 + m := by omega
  rw [hSize] at hFloor
  have hCases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hCases with rfl | rfl | rfl | rfl <;> simp [rankFloor] at hFloor <;> omega

end
end Erdos151.Order67.NineHighUpper

namespace Erdos151.Order67.NineHighUpper
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.thirteen_spokes_nine (c : Context G H) (hAlpha : G.indepNum = 13) :
    ∀ v ∈ H, spokes G H v ≤ 9 := by
  have hTen (v : Fin 67) (hv : v ∈ H) : spokes G H v ≤ 10 := by
    have h := c.spokes_three_below hAlpha rfl hv
    omega
  intro v hv
  have h := c.upper_spoke_reduction hAlpha ⟨rfl, rfl, rfl⟩ hTen hv
  omega

open Classical in
theorem Context.thirteen_nine_spokes_grade (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    {u : Fin 67} (hu : u ∈ H) (hNine : spokes G H u = 9) :
    bareDegree G u = 9 := by
  have hEmpty : (H.filter (Bare G u)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyH, huy⟩ := mem_filter.mp hy
    exact c.thirteen_nine_spokes_no_high hAlpha hSpokes hu hyH hNine huy
  have hSplit : bareDegree G u = spokes G H u + bareContacts G H u := by
    simpa [bareDegree, bareContacts, spokes, lows] using
      (bareContacts_partition (I := univ) (H := H) (G := G) u).symm
  have hZero : bareContacts G H u = 0 := by simp [bareContacts, hEmpty]
  omega

open Classical in
/-- Equality in the centered rank budget makes every chosen high nine-spoked. -/
theorem Context.retained_nine_equality (c : Context G H)
    {C I : Finset (Fin 67)} {u : Fin 67} {m : Nat}
    (hu : u ∈ H) (hC : C.card = 9) (hCLow : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (hI : G.IsIndepSet I)
    (hChain : EnlargementChain C I m) (hm : m = 2 ∨ m = 3)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    (hFloor : (if m = 2 then 74 else 84) ≤ effective G I) :
    ∀ v ∈ I ∩ H, spokes G H v = 9 := by
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := low_chain_high_bound hCLow hChain
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hRetain : 9 - m ≤ (C ∩ I).card := by
    have h := card_sdiff_add_card_inter C I
    omega
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (C ∩ I).card by omega)
  have huI : u ∉ I := by
    intro huI
    have huw := hOld w (mem_inter.mp hw).1
    exact hI huI (mem_inter.mp hw).2 huw.1.ne huw.1
  have hSub : C ∩ I ⊆ (I \ H).filter (Bare G u) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).2,
      (mem_sdiff.mp (hCLow (mem_inter.mp hx).1)).2⟩, hOld x (mem_inter.mp hx).1⟩
  have hContact : 9 - m ≤ bareContacts G (I \ H) u :=
    hRetain.trans (card_le_card hSub)
  have hMarked := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  change effective G I + _ ≤ 5 * (I \ H).card +
    (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card at hMarked
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have hCharge := single_le_sum (f := fun z => bareContacts G (I \ H) z)
    (fun _ _ => Nat.zero_le _) huOut
  have hUpper : (∑ v ∈ I ∩ H, spokes G H v) ≤ 9 * (I ∩ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := I ∩ H)
      (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hExact : (∑ v ∈ I ∩ H, spokes G H v) =
      ∑ _v ∈ I ∩ H, (9 : Nat) := by
    simp only [sum_const, smul_eq_mul]
    rcases hm with rfl | rfl <;> simp at hFloor <;> omega
  exact (sum_eq_sum_iff_of_le (fun v hv => hSpokes v (mem_inter.mp hv).2)).mp hExact

open Classical in
/-- Starting with nine bare lows, each possible terminal violates its floor. -/
theorem Context.thirteen_low_nine_nonlocal (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 9)
    {C I : Finset (Fin 67)} {u : Fin 67} {m : Nat}
    (hu : u ∈ H) (hC : C.card = 9) (hCLow : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (hI : G.IsIndepSet I)
    (hChain : EnlargementChain C I m) (hm : 1 ≤ m ∧ m ≤ 4) :
    ¬ OrdinaryLocal G I := by
  intro hLocal
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := low_chain_high_bound hCLow hChain
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hRaw := c.retained_raw_budget hOld hI hChain (by omega)
    (s := 13) (fun v hv => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hMarked := c.retained_spoke_budget hu hCLow hOld hI hChain (by omega)
    (s := 9) (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hSize : I.card = 9 + m := by omega
  rw [hSize] at hFloor
  have hCases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hCases with rfl | rfl | rfl | rfl
  · simp [rankFloor] at hFloor
    omega
  · simp [rankFloor] at hFloor
    have hEach := c.retained_nine_equality hu hC hCLow hOld hI hChain (Or.inl rfl) hSpokes (by simpa using hFloor)
    have hTight := c.retained_raw_budget hOld hI hChain (by omega) (s := 9)
      (fun v hv => (c.thirteen_nine_spokes_grade hAlpha hSpokes (mem_inter.mp hv).2 (hEach v hv)).le)
    omega
  · simp [rankFloor] at hFloor
    have hEach := c.retained_nine_equality hu hC hCLow hOld hI hChain (Or.inr rfl) hSpokes (by simpa using hFloor)
    have hTight := c.retained_raw_budget hOld hI hChain (by omega) (s := 9)
      (fun v hv => (c.thirteen_nine_spokes_grade hAlpha hSpokes (mem_inter.mp hv).2 (hEach v hv)).le)
    omega
  · simp [rankFloor] at hFloor
    omega

end
end Erdos151.Order67.NineHighUpper

#print axioms Erdos151.Order67.NineHighUpper.Context.thirteen_low_nine_nonlocal

namespace Erdos151.Order67.NineHighUpper
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.thirteen_spokes_eight (c : Context G H) (hAlpha : G.indepNum = 13) :
    ∀ v ∈ H, spokes G H v ≤ 8 := by
  have hSpokes := c.thirteen_spokes_nine hAlpha
  intro u hu
  by_contra! hLarge
  let C := (lows H).filter (Bare G u)
  have hC : C.card = 9 := by change spokes G H u = 9; have h := hSpokes u hu; omega
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hInd : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hNot : ¬ OrdinaryLocal G C := by
    intro hLocal
    have hRaw := bareDegree_sum_eq_effective_add_excess hInd
    have hCap := c.low_raw_cap hCLow
    have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hInd hLocal hC
    omega
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hUpper := hI.card_le_indepNum
  have hm : 1 ≤ m ∧ m ≤ 4 := by
    constructor
    · by_contra! h
      have hm0 : m = 0 := by omega
      subst m
      cases hChain
      exact hNot hLocal
    · omega
  exact c.thirteen_low_nine_nonlocal hAlpha hSpokes hu hC hCLow hOld hI hChain hm hLocal

open Classical in
/-- Nine highs are incompatible with ordinary independence thirteen. -/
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
  have hWidth : (I ∩ H).card ≤ 9 := (card_le_card inter_subset_right).trans_eq c.nine
  omega

end
end Erdos151.Order67.NineHighUpper

#print axioms Erdos151.Order67.NineHighUpper.Context.thirteen_impossible
