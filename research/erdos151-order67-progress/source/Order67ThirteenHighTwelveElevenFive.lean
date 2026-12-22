import Order67ThirteenHighTwelveNineSevenWitness

/-! Grade envelopes and the (11,5) exclusion at rank twelve without eight spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
/-- All selected highs obey the degree/deficit envelope in the no-eight branch. -/
theorem rank_twelve_no_eight_grade_deficit_bound
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (hvH : v ∈ H) :
    bareDegree G v ≤ 9 + (7 - spokes G H v) := by
  have hs := hSpokes v hvH
  have hb := (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha)
  by_cases hb12 : bareDegree G v = 12
  · have h := thirteen_high_twelve_degree_twelve_spokes_le_two c hH hAlpha hSpokes hvH hb12
    omega
  · by_cases hb11 : bareDegree G v = 11
    · have h6 : spokes G H v ≠ 6 := fun hs6 => thirteen_high_twelve_no_eleven_six c hH hAlpha hSpokes hvH hb11 hs6
      have h7 : spokes G H v ≠ 7 := fun hs7 => thirteen_high_twelve_no_eleven_seven c hH hAlpha hSpokes hvH hb11 hs7
      omega
    · by_cases hb10 : bareDegree G v = 10
      · have h := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hvH hb10
        omega
      · omega

open Classical in
/-- The raw sum reflects the selected high shortfall from seven spokes. -/
theorem rank_twelve_no_eight_raw_deficit_bound
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * I.card + 4 * (I ∩ H).card +
      ∑ v ∈ I ∩ H, (7 - spokes G H v) := by
  classical
  have hHigh := sum_le_sum (s := I ∩ H) (fun v hv =>
    rank_twelve_no_eight_grade_deficit_bound c hH hAlpha hSpokes (mem_inter.mp hv).2)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  have hPart := sum_sdiff (f := fun v => bareDegree G v) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  omega

open Classical in
/-- A high of bare degree eleven has at most four low bare spokes. -/
theorem rank_twelve_grade_eleven_spokes_le_four
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (huH : u ∈ H)
    (huDegree : bareDegree G u = 11) : spokes G H u ≤ 4 := by
  classical
  by_contra! hLarge
  have hu5 : spokes G H u = 5 := by
    have h6 : spokes G H u ≠ 6 := fun h => thirteen_high_twelve_no_eleven_six c hH hAlpha hSpokes huH huDegree h
    have h7 : spokes G H u ≠ 7 := fun h => thirteen_high_twelve_no_eleven_seven c hH hAlpha hSpokes huH huDegree h
    have hs := hSpokes u huH
    omega
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB11 : B.card = 11 := (bare_row_card u).trans huDegree
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hWidth : (B ∩ H).card = 6 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hRet : bareContacts G (B \ H) u = 5 := by
    have hEq : bareContacts G (B \ H) u = spokes G H u := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hCenter : bareContacts G B u = 11 := by
    change (B.filter (Bare G u)).card = 11
    have hEq : B.filter (Bare G u) = B := by
      apply filter_eq_self.mpr
      intro v hv
      exact (mem_filter.mp hv).2
    rw [hEq, hB11]
  have hLocal : OrdinaryLocal G B :=
    retained_contacts_local_of_successor_cap huH hB (k := 2) (by omega)
      (fun J hJ hJsize huJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha
        hSpokes hJ (by omega) huJ)
  have hFloor : 74 ≤ effective G B := effective_floor_at_local_eleven c.fourFree c.no14 hB hLocal hB11
  have hBudget := c.marked_budget hB (mem_sdiff.mpr ⟨huH, huB⟩)
  change effective G B + bareContacts G (B \ H) u + spokeDeficit G H B +
    markedShortage G H B u ≤ 5 * B.card + 2 * H.card + (B ∩ H).card at hBudget
  rw [hB11, hH, hWidth, hRet] at hBudget
  have hDef : spokeDeficit G H B = (B ∩ H).card + ∑ v ∈ B ∩ H, (7 - spokes G H v) := by
    unfold spokeDeficit
    calc
      _ = ∑ v ∈ B ∩ H, (1 + (7 - spokes G H v)) := by
        apply sum_congr rfl
        intro v hv
        have h := hSpokes v (mem_inter.mp hv).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hDef, hWidth] at hBudget
  have hDelta : (∑ v ∈ B ∩ H, (7 - spokes G H v)) ≤ 2 := by omega
  have hUpper := rank_twelve_no_eight_raw_deficit_bound (I := B) c hH hAlpha hSpokes
  rw [hB11, hWidth] at hUpper
  have hEx : 9 ≤ ∑ v ∈ univ \ B, (bareContacts G B v - 2) := by
    have h := single_le_sum (s := univ \ B) (f := fun v => bareContacts G B v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huB⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ v ∈ B, bareDegree G v) = effective G B + _ at hRaw
  omega

#print axioms rank_twelve_no_eight_grade_deficit_bound
#print axioms rank_twelve_no_eight_raw_deficit_bound
#print axioms rank_twelve_grade_eleven_spokes_le_four
end Erdos151.Order67
