import Order67ThirteenHighElevenZeroUniqueFourLocalRow

/-! The bare row of the unique four-spoke grade-eleven hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_zero_grade_eleven_center_profile
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (hpH : p ∈ H)
    (hp11 : bareDegree G p = 11)
    (hBhigh : bareRow G p ∩ H = S) :
    sevenDeficit G H (bareRow G p) + spokes G H p ≤ 7 ∧
      83 ≤ 5 * spokes G H p + ∑ x ∈ S, bareDegree G x := by
  let B := bareRow G p
  let I := isolates G H
  have hIempty : I = ∅ := card_eq_zero.mp hZero
  have hBInd : G.IsIndepSet B := TwelveHighUpper.bare_row_independent p
  have hBcard : B.card = 11 := (TwelveHighUpper.bare_row_card p).trans hp11
  have hpB : p ∉ B := by
    intro h
    exact (mem_filter.mp h).2.1.ne rfl
  have hBhigh' : B ∩ H = S := by simpa [B] using hBhigh
  have hBlowcard : (B \ H).card = spokes G H p := by
    have hh := card_sdiff_add_card_inter B H
    change (B \ H).card + (B ∩ H).card = B.card at hh
    have hCut := (bare_row_cut (G := G) (H := H) p).1
    change (B ∩ H).card + spokes G H p = bareDegree G p at hCut
    omega
  have hLocal : OrdinaryLocal G B :=
    ordinary_local_of_maximum_independent hBInd (hBcard.trans hAlpha.symm)
  have hEff : 74 ≤ effective G B :=
    effective_floor_at_local_eleven c.fourFree c.no14 hBInd hLocal hBcard
  have hContact : bareContacts G B p = 11 := by
    change (B.filter (Bare G p)).card = 11
    have hFilter : B.filter (Bare G p) = B := by
      ext x
      simp [B, bareRow]
    rw [hFilter, hBcard]
  have hLowContact : bareContacts G (B \ H) p = spokes G H p := by
    have hEq : bareContacts G (B \ H) p = spokes G H p := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hBInd
  change (∑ x ∈ B, bareDegree G x) = effective G B +
    ∑ x ∈ univ \ B, (bareContacts G B x - 2) at hRaw
  have hEx := single_le_sum (s := univ \ B) (f := fun x => bareContacts G B x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ p, hpB⟩)
  have hCenterEx : bareContacts G B p - 2 = 9 := by rw [hContact]
  have hRawLower : 83 ≤ ∑ x ∈ B, bareDegree G x := by
    have hExLower : 9 ≤ ∑ x ∈ univ \ B, (bareContacts G B x - 2) := by
      rw [← hCenterEx]
      exact hEx
    rw [hRaw]
    omega
  have hLowRaw : (∑ x ∈ B \ H, bareDegree G x) ≤ 5 * spokes G H p := by
    have h := sum_le_sum (s := B \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    simpa [hBlowcard, sum_const, smul_eq_mul, Nat.mul_comm] using h
  have hRawSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : B ∩ H ⊆ B)
  rw [sdiff_inter_self_left] at hRawSplit
  change (∑ x ∈ B \ H, bareDegree G x) + (∑ x ∈ B ∩ H, bareDegree G x) = _ at hRawSplit
  have hSsum : 83 ≤ 5 * spokes G H p + ∑ x ∈ S, bareDegree G x := by
    rw [hBhigh'] at hRawSplit
    omega
  have hIso : ∀ x ∈ isolates G H, ∀ y ∈ H, ¬ G.Adj x y := by
    intro x hx y hy
    change x ∈ I at hx
    rw [hIempty] at hx
    exact False.elim (notMem_empty _ hx)
  have hpNotIso : p ∉ I := by rw [hIempty]; simp
  have hMarked := rank_eleven_isolated_marked_budget c hH hIso hBInd
    (mem_sdiff.mpr ⟨hpH, hpB⟩)
  have hDef : sevenDeficit G H B = sevenDeficit G H (B ∩ H) := by
    simp [sevenDeficit]
  have hMarked' : effective G B + spokes G H p + sevenDeficit G H B ≤ 81 := by
    change effective G B + bareContacts G (B \ H) p + sevenDeficit G H B +
      2 * I.card ≤ 5 * B.card + 26 + 3 * (B ∩ I).card +
        (if p ∈ I then 2 else 0) at hMarked
    rw [hBcard, hIempty, hLowContact] at hMarked
    simpa [hIempty] using hMarked
  have hDelta : sevenDeficit G H B + spokes G H p ≤ 7 := by omega
  exact ⟨hDelta, hSsum⟩

#print axioms rank_eleven_zero_grade_eleven_center_profile

open Classical in
theorem rank_eleven_zero_unique_four_center_profile
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (hpH : p ∈ H)
    (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hSrow : S = H.filter (Bare G p)) (hS7 : S.card = 7)
    (hBhigh : bareRow G p ∩ H = S) :
    sevenDeficit G H (bareRow G p) ≤ 3 ∧
      63 ≤ ∑ x ∈ S, bareDegree G x := by
  have h := rank_eleven_zero_grade_eleven_center_profile c hH hAlpha hZero hpH hp11 hBhigh
  rw [hp4] at h
  exact ⟨by omega,by omega⟩

#print axioms rank_eleven_zero_unique_four_center_profile

open Classical in
theorem rank_eleven_zero_unique_four_at_most_one_ten
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSsub : S ⊆ H) (hDelta : (∑ x ∈ S, (7 - spokes G H x)) ≤ 3)
    (hNoD : ∀ x ∈ S, bareDegree G x = 10 → spokes G H x ≠ 6) :
    (S.filter (fun x => bareDegree G x = 10)).card ≤ 1 := by
  let T := S.filter (fun x => bareDegree G x = 10)
  have hCost (x : Fin 67) (hx : x ∈ T) : 2 ≤ 7 - spokes G H x := by
    have hxS := (mem_filter.mp hx).1
    have hxB := (mem_filter.mp hx).2
    have hxH := hSsub hxS
    have hRaw := rank_eleven_pointwise_raw_deficit_cap c hH hAlpha hxH
    have hc := c.spokesCap x hxH
    have hNo := hNoD x hxS hxB
    omega
  have hTlower : 2 * T.card ≤ ∑ x ∈ T, (7 - spokes G H x) := by
    have h := sum_le_sum (s := T) (f := fun _ => 2)
      (g := fun x => 7 - spokes G H x) (fun x hx => hCost x hx)
    simpa [sum_const, smul_eq_mul, Nat.mul_comm] using h
  have hTupper : (∑ x ∈ T, (7 - spokes G H x)) ≤ ∑ x ∈ S, (7 - spokes G H x) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  change T.card ≤ 1
  omega

#print axioms rank_eleven_zero_unique_four_at_most_one_ten
end Erdos151.Order67
