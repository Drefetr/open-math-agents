import Order67ElevenHighTwelveSmallEightGrades

/-! The (10,6) case with few isolated eight-spoke highs. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- Conditional chain exclusion using the combined raw and marked bound. -/
theorem Context.twelve_ten_six_chain_nonlocal_of_caps (c : Context G H)
    (hAlpha : G.indepNum = 12)
    (hAtLeast : 2 ≤ (H.filter (fun v => spokes G H v = 8)).card)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    (hCombined : ∀ (I : Finset (Fin 67)) (u : Fin 67), G.IsIndepSet I →
      u ∈ H \ I → spokes G H u ≠ 8 →
      2 * effective G I + bareContacts G (I \ H) u +
        (bareContacts G I u - 2) +
        2 * ((H.filter (fun v => spokes G H v = 8)).card -
          (I ∩ H.filter (fun v => spokes G H v = 8)).card) ≤
      10 * I.card + 22 + 4 * (I ∩ H).card)
    {u : Fin 67} (hu : u ∈ H) (huGrade : bareDegree G u = 10)
    (huSpoke : spokes G H u = 6)
    {I : Finset (Fin 67)} {m : Nat} (hI : G.IsIndepSet I)
    (hChain : EnlargementChain (univ.filter (Bare G u)) I m) (hm : m ≤ 2) :
    ¬ OrdinaryLocal G I := by
  intro hLocal
  let B := univ.filter (Bare G u)
  let C := (lows H).filter (Bare G u)
  let A := H.filter fun v => spokes G H v = 8
  let S := I ∩ H
  let K := I ∩ A
  have hB : B.card = 10 := huGrade
  have hC : C.card = 6 := huSpoke
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hCB : C ⊆ B := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hBare (x : Fin 67) (hx : x ∈ B) : Bare G u x := (mem_filter.mp hx).2
  have hBH : (B ∩ H).card = 4 := by
    have hSplit : bareDegree G u = spokes G H u + bareContacts G H u := by
      simpa [bareDegree, bareContacts, spokes, lows] using
        (bareContacts_partition (I := univ) (H := H) (G := G) u).symm
    have hEq : B ∩ H = H.filter (Bare G u) := by ext x; simp [B, and_comm]
    rw [hEq]
    change bareContacts G H u = 4
    omega
  have hBounds := enlargement_chain_bounds hChain
  change I.card = B.card + m ∧ (B \ I).card ≤ m ∧ (I \ B).card ≤ 2 * m at hBounds
  have hUpper := hI.card_le_indepNum
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hBH] at hWidth
  change S.card + ((B ∩ H) \ I).card ≤ 4 + 2 * m at hWidth
  have hNew : K ⊆ I \ B := by
    intro x hx
    obtain ⟨hxI, hxA⟩ := mem_inter.mp hx
    refine mem_sdiff.mpr ⟨hxI, ?_⟩
    intro hxB
    have hxH := (mem_filter.mp hxA).1
    have hx8 := (mem_filter.mp hxA).2
    have hux := (mem_filter.mp hxB).2
    have hxu : Bare G x u := ⟨hux.1.symm, fun ⟨z, hzx, hzu⟩ => hux.2 ⟨z, hzu, hzx⟩⟩
    exact hIsolated x hxH hx8 u hu hxu
  have hKNew : K.card ≤ 2 * m := (card_le_card hNew).trans hBounds.2.2
  have hKCap : K.card ≤ A.card := card_le_card inter_subset_right
  have hRetain : C.card - m ≤ (C ∩ I).card := by
    have hSub : C \ I ⊆ B \ I := fun x hx =>
      mem_sdiff.mpr ⟨hCB (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    have hLoss := (card_le_card hSub).trans hBounds.2.1
    have hCut := card_sdiff_add_card_inter C I
    omega
  have hLowContact : 6 - m ≤ bareContacts G (I \ H) u := by
    apply (show 6 - m ≤ (C ∩ I).card by omega).trans
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).2,
      (mem_sdiff.mp (hCLow (mem_inter.mp hx).1)).2⟩, hOld x (mem_inter.mp hx).1⟩
  obtain ⟨huI, hAllContact⟩ := retained_center_contact hBare hI hChain (by omega)
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have huNot : spokes G H u ≠ 8 := by omega
  have hComb := hCombined I u hI huOut huNot
  change 2 * effective G I + bareContacts G (I \ H) u +
    (bareContacts G I u - 2) + 2 * (A.card - K.card) ≤
    10 * I.card + 22 + 4 * S.card at hComb
  change 2 ≤ A.card at hAtLeast
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hSize : I.card = 10 + m := by omega
  rw [hSize] at hFloor
  have hCases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hCases with rfl | rfl | rfl <;> simp [rankFloor] at hFloor <;> omega

open Classical in
theorem Context.twelve_ten_six_impossible_of_caps (c : Context G H)
    (hAlpha : G.indepNum = 12)
    (hAtLeast : 2 ≤ (H.filter (fun v => spokes G H v = 8)).card)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    (hCombined : ∀ (I : Finset (Fin 67)) (u : Fin 67), G.IsIndepSet I →
      u ∈ H \ I → spokes G H u ≠ 8 →
      2 * effective G I + bareContacts G (I \ H) u +
        (bareContacts G I u - 2) +
        2 * ((H.filter (fun v => spokes G H v = 8)).card -
          (I ∩ H.filter (fun v => spokes G H v = 8)).card) ≤
      10 * I.card + 22 + 4 * (I ∩ H).card)
    {u : Fin 67} (hu : u ∈ H) (huGrade : bareDegree G u = 10)
    (huSpoke : spokes G H u = 6) : False := by
  let B := univ.filter (Bare G u)
  have hB : B.card = 10 := huGrade
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hUpper := hI.card_le_indepNum
  have hm : m ≤ 2 := by omega
  exact c.twelve_ten_six_chain_nonlocal_of_caps hAlpha hAtLeast hIsolated
    hCombined hu huGrade huSpoke hI hChain hm hLocal

open Classical in
theorem Context.twelve_six_spoke_bare_grade_le_nine_of_isolation (c : Context G H)
    (hAlpha : G.indepNum = 12)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hMany : 2 ≤ (H.filter (fun v => spokes G H v = 8)).card)
    (hCombined : ∀ (I : Finset (Fin 67)) (u : Fin 67), G.IsIndepSet I →
      u ∈ H \ I → spokes G H u ≠ 8 →
      2 * effective G I + bareContacts G (I \ H) u +
        (bareContacts G I u - 2) +
        2 * ((H.filter (fun v => spokes G H v = 8)).card -
          (I ∩ H.filter (fun v => spokes G H v = 8)).card) ≤
      10 * I.card + 22 + 4 * (I ∩ H).card)
    {v : Fin 67} (hv : v ∈ H) (hv6 : spokes G H v = 6) :
    bareDegree G v ≤ 9 := by
  by_contra! hLarge
  have hv10 : bareDegree G v = 10 := by have := hGrade v hv; omega
  exact c.twelve_ten_six_impossible_of_caps hAlpha hMany hIsolated hCombined hv hv10 hv6

end
end Erdos151.Order67.ElevenHighThirteen

#print axioms Erdos151.Order67.ElevenHighThirteen.Context.twelve_ten_six_impossible_of_caps
#print axioms Erdos151.Order67.ElevenHighThirteen.Context.twelve_six_spoke_bare_grade_le_nine_of_isolation
