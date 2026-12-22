import Order67TenHighThirteenLowNine

/-! Complete exclusion of ordinary independence thirteen with ten highs. -/
namespace Erdos151.Order67.TenHighThirteen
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
  have huNine : spokes G H u = 9 := hC
  exact c.thirteen_low_nine_nonlocal hAlpha hSpokes hu huNine hC hCLow hOld hI hChain hm hLocal

open Classical in
/-- The maximum row contains all ten highs, each with eight spokes. -/
theorem Context.thirteen_saturated (c : Context G H) (hAlpha : G.indepNum = 13)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    H ⊆ I ∧ G.IsIndepSet H ∧ (∀ v ∈ H, spokes G H v = 8) := by
  have hFloor := effective_floor_at_independent_thirteen c.no14 hI hI13
  change 95 ≤ effective G I at hFloor
  have hSpoke := c.thirteen_spokes_eight hAlpha
  have hCap := c.effective_rank_cap hI (s := 8) (fun v hv => hSpoke v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hWidth : (I ∩ H).card ≤ 10 := (card_le_card inter_subset_right).trans_eq c.ten
  have hFull : (I ∩ H).card = 10 := by omega
  have hEq : I ∩ H = H := eq_of_subset_of_card_le inter_subset_right (by rw [hFull, c.ten])
  have hAll : H ⊆ I := by
    intro v hv
    have hv' : v ∈ I ∩ H := by rw [hEq]; exact hv
    exact (mem_inter.mp hv').1
  have hHInd := hI.mono (coe_subset.mpr hAll)
  have hOmit : H \ I = ∅ := sdiff_eq_empty_iff_subset.mpr hAll
  have hLowCard : (I \ H).card = 3 := by omega
  have hMarked := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  change effective G I + _ ≤ 5 * (I \ H).card +
    (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card at hMarked
  rw [hOmit, card_empty, hEq, hLowCard] at hMarked
  simp only [sum_empty, add_zero, mul_zero] at hMarked
  have hSum : (∑ v ∈ H, spokes G H v) = ∑ _v ∈ H, (8 : Nat) := by
    have hUpper := sum_le_sum (s := H) hSpoke
    simp only [sum_const, smul_eq_mul, c.ten] at hUpper ⊢
    omega
  have hEach := (sum_eq_sum_iff_of_le (fun v hv => hSpoke v hv)).mp hSum
  exact ⟨hAll, hHInd, fun v hv => hEach v hv⟩

open Classical in
/-- A retained bare-low eight cannot have a local endpoint through rank thirteen. -/
theorem Context.thirteen_low_eight_nonlocal (c : Context G H)
    (hAlpha : G.indepNum = 13) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {C I : Finset (Fin 67)} {u : Fin 67} {m : Nat}
    (hu : u ∈ H) (hC : C.card = 8) (hCLow : C ⊆ lows H)
    (hOld : ∀ x ∈ C, Bare G u x) (hI : G.IsIndepSet I)
    (hChain : EnlargementChain C I m) (hm : 1 ≤ m ∧ m ≤ 5) :
    ¬ OrdinaryLocal G I := by
  intro hLocal
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := low_chain_high_bound hCLow hChain
  have hPart := card_sdiff_add_card_inter I H
  have hRaw := c.retained_raw_budget hOld hI hChain (by omega)
    (s := 8) (fun v hv => hGrade v (mem_inter.mp hv).2)
  have huI := (retained_center_contact hOld hI hChain (by omega)).1
  have hWidth9 : (I ∩ H).card ≤ 9 := by
    have hSub : I ∩ H ⊆ H.erase u := by
      intro x hx
      exact mem_erase.mpr ⟨fun h => huI (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
    have h := card_le_card hSub
    simpa [hu, c.ten] using h
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hSize : I.card = 8 + m := by omega
  rw [hSize] at hFloor
  have hCases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl <;>
    simp [rankFloor] at hFloor <;> omega

open Classical in
theorem Context.thirteen_impossible (c : Context G H) (hAlpha : G.indepNum = 13) : False := by
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.isIndepSet
  have hI13 : I.card = 13 := by have := hMax.card_eq; omega
  obtain ⟨hAll, hHInd, hSpoke⟩ := c.thirteen_saturated hAlpha hI hI13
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
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < H.card by rw [c.ten]; decide)
  let C := (lows H).filter (Bare G u)
  have hC : C.card = 8 := hSpoke u hu
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hInd : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have huC : u ∉ C := fun huC => (mem_sdiff.mp (hCLow huC)).2 hu
  have hNot : ¬ OrdinaryLocal G C := by
    intro hLocal
    have hOrd := ordinary_local_deficit_private_excess_bound c.fourFree hInd hLocal
      (P := ∅) (empty_subset _) (by simp) (fun v _ => c.degree v)
    have hCharge := single_le_sum (f := fun z => bareContacts G C z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huC⟩)
    have hContact : bareContacts G C u = 8 := by
      change (C.filter (Bare G u)).card = 8
      rw [filter_eq_self.mpr hOld, hC]
    rw [hContact] at hCharge
    simp only [card_empty, add_zero] at hOrd
    omega
  obtain ⟨J, m, hJ, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hUpper := hJ.card_le_indepNum
  have hm : 1 ≤ m ∧ m ≤ 5 := by
    constructor
    · by_contra! h
      have hm0 : m = 0 := by omega
      subst m
      cases hChain
      exact hNot hLocal
    · omega
  exact c.thirteen_low_eight_nonlocal hAlpha hGrade hu hC hCLow hOld hJ hChain hm hLocal

end
end Erdos151.Order67.TenHighThirteen

#print axioms Erdos151.Order67.TenHighThirteen.Context.thirteen_impossible
