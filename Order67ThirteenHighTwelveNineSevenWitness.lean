import Order67ThirteenHighTwelveTenSeven

/-! Shared (9,7) neighbor forced by a degree-twelve hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
/-- A degree-twelve, two-spoke high has a (9,7) high bare neighbor, which
has a second high bare neighbor distinct from the degree-twelve hub. -/
theorem rank_twelve_degree_twelve_two_spoke_forces_nine_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (huDegree : bareDegree G u = 12) (hu2 : spokes G H u = 2) :
    ∃ v q : Fin 67, v ∈ H ∧ q ∈ H ∧ q ≠ u ∧ Bare G u v ∧ Bare G v q ∧
      bareDegree G v = 9 ∧ spokes G H v = 7 := by
  classical
  obtain ⟨v, hvH, huv, hv7, hv9⟩ :=
    thirteen_high_twelve_degree_twelve_two_spoke_witness c hH hAlpha hSpokes huH huDegree hu2
  have hvB : bareDegree G v ≤ 12 := (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha)
  have hvExact : bareDegree G v = 9 := by
    by_contra hNot
    have hCases : bareDegree G v = 10 ∨ bareDegree G v = 11 ∨ bareDegree G v = 12 := by omega
    rcases hCases with h10 | h11 | h12
    · have h := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hvH h10
      omega
    · exact thirteen_high_twelve_no_eleven_seven c hH hAlpha hSpokes hvH h11 hv7
    · have h := thirteen_high_twelve_degree_twelve_spokes_le_two c hH hAlpha hSpokes hvH h12
      omega
  let N := H.filter (Bare G v)
  have hN2 : N.card = 2 := by
    have hCut := (bare_row_cut (G := G) (H := H) v).1
    have hCut2 := (bare_row_cut (G := G) (H := H) v).2
    change (bareRow G v ∩ H).card + spokes G H v = bareDegree G v at hCut
    change (bareRow G v ∩ H).card = bareContacts G H v at hCut2
    have hN : N.card = bareContacts G H v := rfl
    omega
  have huN : u ∈ N := by
    have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hvz, huz⟩ => huv.2 ⟨z, huz, hvz⟩⟩
    exact mem_filter.mpr ⟨huH, hvu⟩
  have hErase : (N.erase u).card = 1 := by rw [card_erase_of_mem huN, hN2]
  obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < (N.erase u).card)
  have hqu : q ≠ u := (mem_erase.mp hq).1
  have hqN := (mem_erase.mp hq).2
  exact ⟨v, q, hvH, (mem_filter.mp hqN).1, hqu, huv, (mem_filter.mp hqN).2, hvExact, hv7⟩

open Classical in
/-- A degree-twelve, one-spoke high also forces a (9,7) high bare neighbor. -/
theorem rank_twelve_degree_twelve_one_spoke_witness
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (huDegree : bareDegree G u = 12) (hu1 : spokes G H u = 1) :
    ∃ v ∈ H, Bare G u v ∧ bareDegree G v = 9 ∧ spokes G H v = 7 := by
  classical
  let B := bareRow G u
  have hB : G.IsIndepSet B := TwelveHighUpper.bare_row_independent u
  have hB12 : B.card = 12 := (TwelveHighUpper.bare_row_card u).trans huDegree
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hLocal := ordinary_local_of_maximum_independent hB (hB12.trans hAlpha.symm)
  have hFloor : 84 ≤ ElevenHighThirteen.effective G B :=
    effective_floor_at_local_twelve c.fourFree c.no14 hB hLocal hB12
  have hCenter : bareContacts G B u = 12 := by
    change (B.filter (Bare G u)).card = 12
    have hEq : B.filter (Bare G u) = B := by
      apply filter_eq_self.mpr
      intro v hv
      exact (mem_filter.mp hv).2
    rw [hEq, hB12]
  have hEx : 10 ≤ ∑ v ∈ univ \ B, (bareContacts G B v - 2) := by
    have h := single_le_sum (s := univ \ B) (f := fun v => bareContacts G B v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huB⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ v ∈ B, bareDegree G v) = ElevenHighThirteen.effective G B + _ at hRaw
  have hWidth : (B ∩ H).card = 11 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hOmitted : (H \ B).card = 2 := by
    have h := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hWidth, hH] at h
    omega
  have hHighContacts (v : Fin 67) (hv : v ∈ B ∩ H) : bareContacts G H v ≤ 2 := by
    have hSub : H.filter (Bare G v) ⊆ H \ B := by
      intro w hw
      have hwH := (mem_filter.mp hw).1
      have hvw := (mem_filter.mp hw).2
      have hwB : w ∉ B := fun hwB => hB (mem_inter.mp hv).1 hwB hvw.1.ne hvw.1
      exact mem_sdiff.mpr ⟨hwH, hwB⟩
    have h := card_le_card hSub
    change bareContacts G H v ≤ (H \ B).card at h
    omega
  by_contra! hNo
  have hEach : ∀ v ∈ B ∩ H, bareDegree G v ≤ 8 := by
    intro v hv
    have hvH := (mem_inter.mp hv).2
    have huv := (mem_filter.mp (mem_inter.mp hv).1).2
    have hsLower := thirteen_high_twelve_degree_twelve_neighbor_spokes c hH hAlpha hSpokes huH huDegree hvH huv
    have hsUpper := hSpokes v hvH
    by_cases hv7 : spokes G H v = 7
    · have hb := (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha)
      have hNot9 : bareDegree G v ≠ 9 := fun h9 => hNo v hvH huv h9 hv7
      by_contra! hLarge
      have hCases : bareDegree G v = 10 ∨ bareDegree G v = 11 ∨ bareDegree G v = 12 := by omega
      rcases hCases with h10 | h11 | h12
      · have h := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hvH h10
        omega
      · exact thirteen_high_twelve_no_eleven_seven c hH hAlpha hSpokes hvH h11 hv7
      · have h := thirteen_high_twelve_degree_twelve_spokes_le_two c hH hAlpha hSpokes hvH h12
        omega
    · have hContact := hHighContacts v hv
      have hCut := (bare_row_cut (G := G) (H := H) v).1
      have hCut2 := (bare_row_cut (G := G) (H := H) v).2
      change (bareRow G v ∩ H).card + spokes G H v = bareDegree G v at hCut
      change (bareRow G v ∩ H).card = bareContacts G H v at hCut2
      omega
  have hHigh := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, hWidth] at hHigh
  have hLow := sum_le_sum (s := B \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter B H
  have hPart := sum_sdiff (f := fun v => bareDegree G v) (show B ∩ H ⊆ B from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  omega

open Classical in
/-- Every positive-spoke degree-twelve hub forces a (9,7) bare high neighbor
with another high bare neighbor. -/
theorem rank_twelve_degree_twelve_positive_spokes_forces_nine_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (huDegree : bareDegree G u = 12) (huPositive : 0 < spokes G H u) :
    ∃ v q : Fin 67, v ∈ H ∧ q ∈ H ∧ q ≠ u ∧ Bare G u v ∧ Bare G v q ∧
      bareDegree G v = 9 ∧ spokes G H v = 7 := by
  classical
  have hCap := thirteen_high_twelve_degree_twelve_spokes_le_two c hH hAlpha hSpokes huH huDegree
  by_cases hu2 : spokes G H u = 2
  · exact rank_twelve_degree_twelve_two_spoke_forces_nine_seven c hH hAlpha hSpokes huH huDegree hu2
  have hu1 : spokes G H u = 1 := by omega
  obtain ⟨v, hvH, huv, hv9, hv7⟩ :=
    rank_twelve_degree_twelve_one_spoke_witness c hH hAlpha hSpokes huH huDegree hu1
  let N := H.filter (Bare G v)
  have hN2 : N.card = 2 := by
    have hCut := (bare_row_cut (G := G) (H := H) v).1
    have hCut2 := (bare_row_cut (G := G) (H := H) v).2
    change (bareRow G v ∩ H).card + spokes G H v = bareDegree G v at hCut
    change (bareRow G v ∩ H).card = bareContacts G H v at hCut2
    have hN : N.card = bareContacts G H v := rfl
    omega
  have huN : u ∈ N := by
    have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hvz, huz⟩ => huv.2 ⟨z, huz, hvz⟩⟩
    exact mem_filter.mpr ⟨huH, hvu⟩
  have hErase : (N.erase u).card = 1 := by rw [card_erase_of_mem huN, hN2]
  obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < (N.erase u).card)
  have hqN := (mem_erase.mp hq).2
  exact ⟨v, q, hvH, (mem_filter.mp hqN).1, (mem_erase.mp hq).1,
    huv, (mem_filter.mp hqN).2, hv9, hv7⟩

#print axioms rank_twelve_degree_twelve_positive_spokes_forces_nine_seven
#print axioms rank_twelve_degree_twelve_one_spoke_witness
#print axioms rank_twelve_degree_twelve_two_spoke_forces_nine_seven
end Erdos151.Order67
