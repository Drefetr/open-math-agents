import Order67TenHighThirteenSupport

/-! Ten-high upper-spoke rigidity. -/
namespace Erdos151.Order67.TenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

def rankFloor (n : Nat) : Nat :=
  if n = 9 then 52 else if n = 10 then 63 else if n = 11 then 74 else if n = 12 then 84 else 95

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
theorem Context.thirteen_ten_spokes_no_high (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 10)
    {u y : Fin 67} (hu : u ∈ H) (hy : y ∈ H)
    (hTen : spokes G H u = 10) (huy : Bare G u y) : False := by
  let C := (lows H).filter (Bare G u)
  let B := insert y C
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hyC : y ∉ C := fun h => (mem_sdiff.mp (hCLow h)).2 hy
  have hC : C.card = 10 := hTen
  have hB : B.card = 11 := by simp [B, hyC, hC]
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
  have hm : m ≤ 2 := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := c.raw_rank_cap (I := I)
  rw [hAlpha] at hCap
  have hBudget := c.retained_subset_spoke_budget hu hCLow (subset_insert y C) hOld hI hChain
    (by omega) (s := 10) (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hSize : I.card = 11 + m := by omega
  rw [hSize] at hFloor
  have hCases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hCases with rfl | rfl | rfl <;> simp [rankFloor] at hFloor <;> omega


open Classical in
theorem Context.thirteen_ten_spokes_grade (c : Context G H)
    (hAlpha : G.indepNum = 13) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 10)
    {u : Fin 67} (hu : u ∈ H) (hTen : spokes G H u = 10) :
    bareDegree G u = 10 := by
  have hEmpty : (H.filter (Bare G u)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyH, huy⟩ := mem_filter.mp hy
    exact c.thirteen_ten_spokes_no_high hAlpha hSpokes hu hyH hTen huy
  have hSplit : bareDegree G u = spokes G H u + bareContacts G H u := by
    simpa [bareDegree, bareContacts, spokes, lows] using
      (bareContacts_partition (I := univ) (H := H) (G := G) u).symm
  have hZero : bareContacts G H u = 0 := by simp [bareContacts, hEmpty]
  omega


end
end Erdos151.Order67.TenHighThirteen

#print axioms Erdos151.Order67.TenHighThirteen.Context.thirteen_ten_spokes_grade
