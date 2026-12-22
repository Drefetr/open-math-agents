import Order67ThirteenHighTwelveDegreeTwelve
import Order67SharedRetainedLocalityAudit

/-! Rank-twelve exclusion of a degree-ten high with seven low spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
/-- An eleven-set retaining six low and nine total bare contacts, with at most
five highs, is impossible in the no-eight-spoke rank-twelve branch. -/
theorem rank_twelve_no_eleven_width_five_six_low_nine_total
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (huH : u ∈ H)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (hWidth : (I ∩ H).card ≤ 5)
    (hRet : 6 ≤ bareContacts G (I \ H) u) (hTotal : 9 ≤ bareContacts G I u) : False := by
  classical
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal : OrdinaryLocal G I :=
    retained_contacts_local_of_successor_cap huH hI (k := 2) (by omega)
      (fun J hJ hJsize huJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha
        hSpokes hJ (by omega) huJ)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨huH, huI⟩)
  change effective G I + bareContacts G (I \ H) u + spokeDeficit G H I +
    markedShortage G H I u ≤ 5 * I.card + 2 * H.card + (I ∩ H).card at hBudget
  rw [hI11, hH] at hBudget
  have hDef : spokeDeficit G H I = (I ∩ H).card + ∑ v ∈ I ∩ H, (7 - spokes G H v) := by
    unfold spokeDeficit
    calc
      _ = ∑ v ∈ I ∩ H, (1 + (7 - spokes G H v)) := by
        apply sum_congr rfl
        intro v hv
        have hs := hSpokes v (mem_inter.mp hv).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hDef] at hBudget
  have hDelta : (∑ v ∈ I ∩ H, (7 - spokes G H v)) ≤ 1 := by omega
  have hGrade : ∀ v ∈ I ∩ H, bareDegree G v ≤ 10 := by
    intro v hv
    have hvH := (mem_inter.mp hv).2
    have hs := hSpokes v hvH
    have hTerm := single_le_sum (s := I ∩ H) (f := fun w => 7 - spokes G H w)
      (fun _ _ => Nat.zero_le _) hv
    have hv6 : 6 ≤ spokes G H v := by omega
    have hb : bareDegree G v ≤ 12 := (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha)
    by_contra! hLarge
    have hCases : bareDegree G v = 11 ∨ bareDegree G v = 12 := by omega
    rcases hCases with h11 | h12
    · have hv67 : spokes G H v = 6 ∨ spokes G H v = 7 := by omega
      rcases hv67 with h6 | h7
      · exact thirteen_high_twelve_no_eleven_six c hH hAlpha hSpokes hvH h11 h6
      · exact thirteen_high_twelve_no_eleven_seven c hH hAlpha hSpokes hvH h11 h7
    · have h := thirteen_high_twelve_degree_twelve_spokes_le_two c hH hAlpha hSpokes hvH h12
      omega
  have hHigh := sum_le_sum hGrade
  rw [sum_const, smul_eq_mul] at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  have hPart := sum_sdiff (f := fun v => bareDegree G v) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  have hEx : 7 ≤ ∑ v ∈ univ \ I, (bareContacts G I v - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  omega

open Classical in
/-- At independence twelve with no eight-spoke high, a bare-degree-ten
high has at most six low spokes. -/
theorem rank_twelve_grade_ten_spokes_le_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (huH : u ∈ H)
    (huDegree : bareDegree G u = 10) : spokes G H u ≤ 6 := by
  classical
  by_contra! hLarge
  have hu7 : spokes G H u = 7 := by have h := hSpokes u huH; omega
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB10 : B.card = 10 := (bare_row_card u).trans huDegree
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hWidth : (B ∩ H).card = 3 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hRet : bareContacts G (B \ H) u = 7 := by
    have hEq : bareContacts G (B \ H) u = spokes G H u := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hCenter : bareContacts G B u = 10 := by
    change (B.filter (Bare G u)).card = 10
    have hEq : B.filter (Bare G u) = B := by
      apply filter_eq_self.mpr
      intro v hv
      exact (mem_filter.mp hv).2
    rw [hEq, hB10]
  have hLocal : OrdinaryLocal G B := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hB hNot
    have hJ11 : J.card = 11 := by rw [hStep.size, hB10]
    have hDrop := low_contacts_drop_at_most_one (H := H) u hStep
    have hTotalDrop := low_contacts_drop_at_most_one (H := ∅) u hStep
    simp only [sdiff_empty] at hTotalDrop
    have hChain : EnlargementChain B J 1 := .step hStep.size hStep.lost (.refl J)
    have hJWidth := enlargement_chain_high_count (H := H) hChain
    exact rank_twelve_no_eleven_width_five_six_low_nine_total c hH hAlpha hSpokes huH hJ hJ11
      (by omega) (by omega) (by omega)
  have hFloor : 63 ≤ effective G B := effective_floor_at_local_ten c.fourFree c.no14 hB hLocal hB10
  have hEx : 8 ≤ ∑ v ∈ univ \ B, (bareContacts G B v - 2) := by
    have h := single_le_sum (s := univ \ B) (f := fun v => bareContacts G B v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huB⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ v ∈ B, bareDegree G v) = effective G B + _ at hRaw
  have hEach : ∀ v ∈ B ∩ H, bareDegree G v ≤ 12 := by
    intro v hv
    exact (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha)
  have hHigh := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, hWidth] at hHigh
  have hLow := sum_le_sum (s := B \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter B H
  have hPart := sum_sdiff (f := fun v => bareDegree G v) (show B ∩ H ⊆ B from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  have hHighEq : (∑ v ∈ B ∩ H, bareDegree G v) = 36 := by omega
  have hAll12 : ∀ v ∈ B ∩ H, bareDegree G v = 12 := by
    intro v hv
    have hZero : (∑ x ∈ B ∩ H, (12 - bareDegree G x)) = 0 := by
      have h := sum_congr rfl (fun x hx => Nat.add_sub_of_le (hEach x hx))
      have hSum : (∑ x ∈ B ∩ H, (bareDegree G x + (12 - bareDegree G x))) =
          (B ∩ H).card * 12 := by simpa using h
      rw [sum_add_distrib, hHighEq, hWidth] at hSum
      omega
    have hTerm := single_le_sum (s := B ∩ H) (f := fun x => 12 - bareDegree G x)
      (fun _ _ => Nat.zero_le _) hv
    have h := hEach v hv
    omega
  have hDef : 18 ≤ spokeDeficit G H B := by
    have hEachDef : ∀ v ∈ B ∩ H, 6 ≤ 8 - spokes G H v := by
      intro v hv
      have hs := thirteen_high_twelve_degree_twelve_spokes_le_two c hH hAlpha hSpokes
        (mem_inter.mp hv).2 (hAll12 v hv)
      omega
    have h := sum_le_sum hEachDef
    rw [sum_const, smul_eq_mul, hWidth] at h
    exact h
  have hBudget := c.marked_budget hB (mem_sdiff.mpr ⟨huH, huB⟩)
  change effective G B + bareContacts G (B \ H) u + spokeDeficit G H B +
    markedShortage G H B u ≤ 5 * B.card + 2 * H.card + (B ∩ H).card at hBudget
  rw [hB10, hH, hWidth, hRet] at hBudget
  omega

#print axioms rank_twelve_grade_ten_spokes_le_six
#print axioms rank_twelve_no_eleven_width_five_six_low_nine_total
end Erdos151.Order67
