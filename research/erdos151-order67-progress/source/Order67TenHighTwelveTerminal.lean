import Order67TenHighTwelveGradeTen

/-! The final eight-spoke exclusion and the independence-twelve contradiction. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.twelve_centered_eight_nonlocal (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI8 : I.card = 8)
    (hu : u ∉ I) (hContact : 8 ≤ bareContacts G (I \ H) u) : ¬ OrdinaryLocal G I := by
  intro hLocal
  have hBound := ordinary_local_deficit_private_excess_bound (P := ∅) c.fourFree hI hLocal
    (empty_subset _) (by simp) (fun v _ => c.degree v)
  have hSplit := bareContacts_partition (I := I) (H := H) (G := G) u
  have hCharge := single_le_sum (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, hu⟩)
  omega

open Classical in
private theorem Context.twelve_centered_ten_impossible (c : Context G H)
    (hAlpha : G.indepNum = 12) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hu : u ∈ H \ I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (hContact : 6 ≤ bareContacts G (I \ H) u)
    (hFloor : 63 ≤ effective G I) : False := by
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hMark := c.marked_spoke_budget hI hu
  have hRaw := c.effective_grade_spoke_sum hI (mem_sdiff.mp hu).2
  have hAt (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v + spokes G H v ≤ 16 :=
    c.twelve_grade_spoke_sum_le_sixteen hAlpha (mem_inter.mp hv).2
  have hCap : (∑ v ∈ I ∩ H, (bareDegree G v + spokes G H v)) ≤ 16 * (I ∩ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum hAt
  have hW4 : (I ∩ H).card = 4 := by omega
  have hSpokes : (∑ v ∈ I ∩ H, spokes G H v) = 27 := by omega
  have hFull (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v + spokes G H v = 16 := by
    by_contra hNe
    have hStrict := lt_of_le_of_ne (hAt v hv) hNe
    have hSum := sum_lt_sum hAt ⟨v, hv, hStrict⟩
    have hLess : (∑ w ∈ I ∩ H, (bareDegree G w + spokes G H w)) < 64 := by
      simpa [hW4] using hSum
    omega
  obtain ⟨v, hv, hSix⟩ : ∃ v ∈ I ∩ H, spokes G H v = 6 := by
    by_contra! hNone
    have hAtLeast (v : Fin 67) (hv : v ∈ I ∩ H) : 7 ≤ spokes G H v := by
      have := c.twelve_bare_grade_le_ten hAlpha v
      have := hFull v hv
      have := hNone v hv
      omega
    have hLower : 28 ≤ ∑ v ∈ I ∩ H, spokes G H v := by simpa [hW4] using sum_le_sum hAtLeast
    omega
  have hvH := (mem_inter.mp hv).2
  have hTen : bareDegree G v = 10 := by have := hFull v hv; omega
  refine c.twelve_grade_ten_six_spokes_small_peers_impossible hAlpha hvH hSix hTen ?_
  intro w hw hvw
  exact bare_neighbor_spokes_le_of_isolated_top hvH hvw
    (c.twelve_spokes_eight hAlpha w hw) (c.twelve_eight_spokes_grade hAlpha hw)

open Classical in
private theorem Context.twelve_centered_width_eight_impossible (c : Context G H)
    (hAlpha : G.indepNum = 12) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hu : u ∈ H \ I) (hI12 : I.card = 12)
    (hWidth : (I ∩ H).card ≤ 8) (hContact : 4 ≤ bareContacts G (I \ H) u)
    (hFloor : 84 ≤ effective G I) : False := by
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hMark := c.marked_spoke_shortfall_budget hI hu (s := 8)
    (fun v hv => c.twelve_spokes_eight hAlpha v (mem_inter.mp hv).2)
  have hW8 : (I ∩ H).card = 8 := by omega
  have hFull (v : Fin 67) (hv : v ∈ I ∩ H) : spokes G H v = 8 := by
    have hOne : 8 - spokes G H v ≤ ∑ w ∈ I ∩ H, (8 - spokes G H w) :=
      single_le_sum (fun w _ => Nat.zero_le (8 - spokes G H w)) hv
    have := c.twelve_spokes_eight hAlpha v (mem_inter.mp hv).2
    omega
  let U := (H \ I).erase u
  have hU : U.card = 1 := by
    have h : U.card = (H \ I).card - 1 := card_erase_of_mem hu
    omega
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < U.card by omega)
  have hReceive : 2 ≤ bareContacts G (I ∩ H) v := by
    have hOne : 2 - bareContacts G (I ∩ H) v ≤
        ∑ w ∈ (H \ I).erase u, (2 - bareContacts G (I ∩ H) w) :=
      single_le_sum (fun w _ => Nat.zero_le (2 - bareContacts G (I ∩ H) w)) hv
    omega
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < bareContacts G (I ∩ H) v by omega)
  have hvH := (mem_sdiff.mp (mem_erase.mp hv).2).1
  have hwH := (mem_inter.mp (mem_filter.mp hw).1).2
  have hBound := bare_neighbor_spokes_le_of_isolated_top hvH (mem_filter.mp hw).2
    (c.twelve_spokes_eight hAlpha w hwH) (c.twelve_eight_spokes_grade hAlpha hwH)
  have := hFull w (mem_filter.mp hw).1
  omega

open Classical in
/-- The last eight-spoke configuration cannot reach an ordinary local terminal. -/
theorem Context.twelve_spokes_seven (c : Context G H) (hAlpha : G.indepNum = 12) :
    ∀ u ∈ H, spokes G H u ≤ 7 := by
  intro u hu
  by_contra! hLarge
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := by
    change spokes G H u = 8
    have := c.twelve_spokes_eight hAlpha u hu
    omega
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hC
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := low_chain_high_bound hCL hChain
  have hMax := hI.card_le_indepNum
  have hSize : I.card = 8 + m := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  obtain ⟨huI, hContact⟩ := retained_low_spokes_of_chain hCL (Subset.refl C) hOld hI hChain (by omega)
  rw [hC8] at hContact
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact c.twelve_centered_eight_nonlocal hI (by omega) huI (by omega) hLocal
  · have hRaw := c.retained_raw_budget (s := 10) hOld hI hChain (by omega)
      (fun v _ => c.twelve_bare_grade_le_ten hAlpha v)
    rw [hC8] at hRaw
    have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal (by omega)
    change 52 ≤ effective G I at hFloor
    omega
  · have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal (by omega)
    exact c.twelve_centered_ten_impossible hAlpha hI huOut (by omega) (by omega) (by omega) hFloor
  · have hMark := c.marked_spoke_budget hI huOut
    have hRaw := c.effective_grade_spoke_sum hI huI
    have hCap : (∑ v ∈ I ∩ H, (bareDegree G v + spokes G H v)) ≤ 16 * (I ∩ H).card := by
      have h := sum_le_sum (s := I ∩ H)
        (fun v hv => c.twelve_grade_spoke_sum_le_sixteen hAlpha (mem_inter.mp hv).2)
      simpa [Nat.mul_comm] using h
    have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal (by omega)
    change 74 ≤ effective G I at hFloor
    omega
  · have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal (by omega)
    exact c.twelve_centered_width_eight_impossible hAlpha hI huOut (by omega) (by omega) (by omega) hFloor

open Classical in
theorem Context.twelve_impossible (c : Context G H) (hAlpha : G.indepNum = 12) : False := by
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.isIndepSet
  have hI12 : I.card = 12 := hMax.card_eq.trans hAlpha
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hCap := c.effective_rank_cap (s := 7) hI
    (fun v hv => c.twelve_spokes_seven hAlpha v (mem_inter.mp hv).2)
  have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI hMax.card_eq) hI12
  change 84 ≤ effective G I at hFloor
  omega

end
end Erdos151.Order67.TenHighThirteen

namespace Erdos151.Order67

open Finset SimpleGraph

/-- Ten highs at ordinary independence twelve force a safe fourteen-set. -/
theorem ten_highs_independence_twelve_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 10) (hAlpha : G.indepNum = 12)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5) : False :=
  (show TenHighThirteen.Context G H from ⟨hG, hNo14, hH, hHigh, hLow⟩).twelve_impossible hAlpha

#print axioms ten_highs_independence_twelve_impossible

end Erdos151.Order67
