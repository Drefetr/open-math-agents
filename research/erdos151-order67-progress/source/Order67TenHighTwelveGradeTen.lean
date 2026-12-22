import Order67TenHighTwelveRigidity

/-! A six-spoke grade-ten center whose bare high neighbors have at most seven spokes. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem off_center_bare_contacts {U : Finset (Fin 67)} {u v : Fin 67}
    (hu : u ∈ H) (huv : Bare G u v) (hU : U ⊆ H.erase u) :
    bareContacts G U v + 1 ≤ bareContacts G H v := by
  have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨w, hwv, hwu⟩ => huv.2 ⟨w, hwu, hwv⟩⟩
  have hSub : insert u (U.filter (Bare G v)) ⊆ H.filter (Bare G v) := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_filter.mpr ⟨hu, hvu⟩
    · exact mem_filter.mpr ⟨mem_of_mem_erase (hU (mem_filter.mp hw).1), (mem_filter.mp hw).2⟩
  have hOut : u ∉ U.filter (Bare G v) := fun h => (mem_erase.mp (hU (mem_filter.mp h).1)).1 rfl
  have hSize := card_le_card hSub
  rw [card_insert_of_notMem hOut] at hSize
  exact hSize

open Classical in
private theorem Context.twelve_grade_ten_not_local_of_small_peers (c : Context G H)
    (hAlpha : G.indepNum = 12) {u : Fin 67} (hu : u ∈ H)
    (hSix : spokes G H u = 6) (hTen : bareDegree G u = 10)
    (hPeers : ∀ v ∈ H, Bare G u v → spokes G H v ≤ 7) :
    ¬ OrdinaryLocal G (univ.filter (Bare G u)) := by
  intro hLocal
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  let S := B ∩ H
  let U := (H \ B).erase u
  let deficit := ∑ v ∈ S, (7 - spokes G H v)
  let shortage := ∑ v ∈ U, (2 - bareContacts G S v)
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB10 : B.card = 10 := hTen
  have hC6 : C.card = 6 := hSix
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  have hCSub : C ⊆ B := bare_center_low_subset u
  have hCL : C ⊆ lows H := filter_subset _ _
  have hInitial := bare_neighborhood_width (G := G) (H := H) u
  change S.card + spokes G H u = bareDegree G u at hInitial
  have hPart := card_sdiff_add_card_inter B H
  change (B \ H).card + S.card = B.card at hPart
  have hHigh := c.high_partition B
  change (H \ B).card + S.card = 10 at hHigh
  have hS4 : S.card = 4 := by omega
  obtain ⟨huB, hContact⟩ := retained_low_spokes_of_chain hCL hCSub hOld hB
    (EnlargementChain.refl B) (by omega)
  rw [hC6, Nat.sub_zero] at hContact
  have huOut : u ∈ H \ B := mem_sdiff.mpr ⟨hu, huB⟩
  have hU5 : U.card = 5 := by
    have h : U.card = (H \ B).card - 1 := card_erase_of_mem huOut
    omega
  have hU : U ⊆ H.erase u := fun v hv =>
    mem_erase.mpr ⟨(mem_erase.mp hv).1, (mem_sdiff.mp (mem_erase.mp hv).2).1⟩
  have hCap (v : Fin 67) (hv : v ∈ S) : spokes G H v ≤ 7 :=
    hPeers v (mem_inter.mp hv).2 (mem_filter.mp (mem_inter.mp hv).1).2
  have hBudget := c.marked_spoke_shortfall_budget hB huOut (s := 7) hCap
  change effective G B + bareContacts G (B \ H) u + deficit + shortage ≤
    5 * (B \ H).card + 7 * S.card + 2 * (H \ B).card at hBudget
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hB hLocal hB10
  change 63 ≤ effective G B at hFloor
  have hFew : deficit + shortage ≤ 1 := by omega
  have hAt (v : Fin 67) (hv : v ∈ S) : bareContacts G U v ≤ 1 + 2 * (7 - spokes G H v) := by
    have hvH := (mem_inter.mp hv).2
    have hOne : 7 - spokes G H v ≤ deficit := single_le_sum
      (fun w _ => Nat.zero_le (7 - spokes G H w)) hv
    have hCapV := hCap v hv
    have hCases : spokes G H v = 6 ∨ spokes G H v = 7 := by omega
    have hSplit := bare_grade_spoke_partition (G := G) (H := H) v
    have hUsed := off_center_bare_contacts hu (mem_filter.mp (mem_inter.mp hv).1).2 hU
    rcases hCases with h6 | h7
    · have := c.twelve_six_spokes_grade_le_ten hAlpha hvH h6
      omega
    · have := c.twelve_seven_spokes_grade_le_nine hAlpha hvH h7
      omega
  have hSupply : (∑ v ∈ S, bareContacts G U v) ≤ S.card + 2 * deficit := by
    have hSum := sum_le_sum hAt
    simpa [sum_add_distrib, ← mul_sum] using hSum
  have hDemand := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S U
  rw [sum_bareContacts_comm (G := G) U S] at hDemand
  change (∑ v ∈ S, bareContacts G U v) + shortage = 2 * U.card + _ at hDemand
  omega

open Classical in
/-- A six-spoke grade-ten high cannot have all its bare high neighbors below eight spokes. -/
theorem Context.twelve_grade_ten_six_spokes_small_peers_impossible (c : Context G H)
    (hAlpha : G.indepNum = 12) {u : Fin 67} (hu : u ∈ H)
    (hSix : spokes G H u = 6) (hTen : bareDegree G u = 10)
    (hPeers : ∀ v ∈ H, Bare G u v → spokes G H v ≤ 7) : False := by
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  let A := B ∩ H
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB10 : B.card = 10 := hTen
  have hC6 : C.card = 6 := hSix
  have hCL : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := bare_center_low_subset u
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  have hInitial := bare_neighborhood_width (G := G) (H := H) u
  change A.card + spokes G H u = bareDegree G u at hInitial
  have hA4 : A.card = 4 := by omega
  have hASpoke (v : Fin 67) (hv : v ∈ A) : spokes G H v ≤ 7 :=
    hPeers v (mem_inter.mp hv).2 (mem_filter.mp (mem_inter.mp hv).1).2
  have hNot := c.twelve_grade_ten_not_local_of_small_peers hAlpha hu hSix hTen hPeers
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hB
  have hBounds := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change (I ∩ H).card + (A \ I).card ≤ A.card + 2 * m at hWidth
  have hMax := hI.card_le_indepNum
  have hSize : I.card = 10 + m := by omega
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  obtain ⟨huI, hContact⟩ := retained_low_spokes_of_chain hCL hCB hOld hI hChain (by omega)
  rw [hC6] at hContact
  have hDeficit := retained_high_shortfall_of_chain (A := A) (H := H) inter_subset_left
    inter_subset_right hASpoke hChain
  have hBudget := c.marked_spoke_shortfall_budget hI (mem_sdiff.mpr ⟨hu, huI⟩) (s := 8)
    (fun v hv => c.twelve_spokes_eight hAlpha v (mem_inter.mp hv).2)
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hm with rfl | rfl | rfl
  · cases hChain
    exact hNot hLocal
  · simp [hSize, rankFloor] at hFloor
    omega
  · simp [hSize, rankFloor] at hFloor
    omega

#print axioms Context.twelve_grade_ten_six_spokes_small_peers_impossible

end
end Erdos151.Order67.TenHighThirteen
