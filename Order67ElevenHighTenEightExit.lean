import Order67ElevenHighThirteenAfterNine
import Order67ElevenHighTwelveIsolatedRows
import Order67ElevenHighTwelveSmallEightTerminal

/-! Spoke and grade bounds before the rank-ten private-fiber arguments. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem grade_add_spokes_le_sixteen_of_eight_bounds
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hTen : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 5)
    (hEight : ∀ v ∈ H, spokes G H v = 8 → bareDegree G v = 8)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u + spokes G H u ≤ 16 := by
  have hb := bare_degree_le_independence_number G u
  have hc := hSpokes u hu
  by_cases hb10 : bareDegree G u = 10
  · have := hTen u hu hb10
    omega
  by_cases hc8 : spokes G H u = 8
  · have := hEight u hu hc8
    omega
  omega

open Classical in
theorem Context.ten_seven_spoke_grade_le_eight_of_eight_bounds (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hTen : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 5)
    (hEight : ∀ v ∈ H, spokes G H v = 8 → bareDegree G v = 8)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) : bareDegree G u ≤ 8 := by
  by_contra! hLarge
  have hTop := bare_degree_le_independence_number G u
  have hu9 : bareDegree G u = 9 := by
    by_contra hNe
    have := hTen u hu (by omega)
    omega
  let B := univ.filter (Bare G u)
  have hB9 : B.card = 9 := hu9
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hB
  have hSize := (enlargement_chain_bounds hChain).1
  have hUpper := hI.card_le_indepNum
  let S := I ∩ H
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hEq : B ∩ H = H.filter (Bare G u) := by ext v; simp [B, and_comm]
  rw [hEq] at hWidth
  change S.card + _ ≤ bareContacts G H u + 2 * m at hWidth
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  have hHigh : (H \ I).card + S.card = 11 := c.high_partition I
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hCases : I.card = 9 ∨ I.card = 10 := by omega
  rcases hCases with h | h
  · simp [rankFloor, h] at hFloor
    have hRaw := c.retained_raw_budget (C := B) (s := 10) hOld hI hChain (by omega)
      (fun v _ => (bare_degree_le_independence_number G v).trans hAlpha.le)
    change effective G I + (B.card - m - 2) ≤ 5 * (I \ H).card + 10 * S.card at hRaw
    omega
  · simp [rankFloor, h] at hFloor
    let D := S.filter fun v => bareDegree G v = 10
    have hEach (v : Fin 67) (hv : v ∈ S) :
        bareDegree G v + spokes G H v + (if bareDegree G v = 10 then 1 else 0) ≤ 16 := by
      have hvH := (mem_inter.mp hv).2
      by_cases hv10 : bareDegree G v = 10
      · have := hTen v hvH hv10
        simp [hv10]
        omega
      · simpa [hv10] using
          grade_add_spokes_le_sixteen_of_eight_bounds hAlpha hSpokes hTen hEight hvH
    have hSel := sum_le_sum (s := S) hEach
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter] at hSel
    have hSum : (∑ v ∈ S, bareDegree G v) + (∑ v ∈ S, spokes G H v) + D.card ≤
        16 * S.card := by
      simpa [D, Nat.mul_comm] using hSel
    have hm : m < bareDegree G u := by omega
    obtain ⟨huI, hRetain⟩ := bare_chain_retained_spoke_count (H := H) hI hChain hm
    obtain ⟨_, hKeep⟩ := retained_center_contact hOld hI hChain (by omega : m < B.card)
    rw [hB9] at hKeep
    have hMark := c.marked_spoke_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
    change effective G I + bareContacts G (I \ H) u + _ ≤
      5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMark
    have hRawSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
    rw [show I \ S = I \ H from sdiff_inter_self_left I H] at hRawSplit
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
    have hExtra := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
    have hLow := c.low_raw_cap (J := I \ H)
      (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
    have hD0 : D.card = 0 := by omega
    have hAt (v : Fin 67) (hv : v ∈ S) : bareDegree G v ≤ 9 := by
      have hBound := bare_degree_le_independence_number G v
      by_contra! hBad
      have hv10 : bareDegree G v = 10 := by omega
      have hPos : 0 < D.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hv10⟩⟩
      omega
    have hRawHigh := sum_le_sum (s := S) hAt
    rw [sum_const, smul_eq_mul] at hRawHigh
    omega

open Classical in
theorem Context.ten_spokes_le_seven_of_eight_bounds (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hTen : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 5)
    (hEight : ∀ v ∈ H, spokes G H v = 8 → bareDegree G v = 8)
    (hIsolated : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w)
    {u : Fin 67} (hu : u ∈ H) : spokes G H u ≤ 7 := by
  by_contra! hBig
  have hu8 : spokes G H u = 8 := by have := hSpokes u hu; omega
  let A := H.filter fun v => spokes G H v = 8
  have hMany : 1 ≤ A.card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hu8⟩⟩
  by_cases hFew : A.card ≤ 6
  · have hAdd (v : Fin 67) (hv : v ∈ H) (hvNot : spokes G H v ≠ 8) :
        bareDegree G v + spokes G H v ≤ 15 := by
      have hTop := bare_degree_le_independence_number G v
      have hC := hSpokes v hv
      by_cases hb10 : bareDegree G v = 10
      · have := hTen v hv hb10
        omega
      by_cases hc7 : spokes G H v = 7
      · have := c.ten_seven_spoke_grade_le_eight_of_eight_bounds hAlpha hSpokes hTen hEight hv hc7
        omega
      omega
    exact c.impossible_of_few_isolated_eights_and_low_grade_sum (by omega) hSpokes hIsolated
      hEight (fun v _ => (bare_degree_le_independence_number G v).trans hAlpha.le)
      hAdd hFew hMany
  · exact c.impossible_of_many_isolated_eight_spoke_highs (by omega) hSpokes hIsolated
      (show 7 ≤ A.card by omega) (Or.inl (by omega))

#print axioms Context.ten_seven_spoke_grade_le_eight_of_eight_bounds
#print axioms Context.ten_spokes_le_seven_of_eight_bounds

end Erdos151.Order67.ElevenHighThirteen
