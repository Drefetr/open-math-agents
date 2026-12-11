import Order67ThirteenHighElevenZeroSixSpokeTenSmall
import Order67ThirteenHighElevenZeroUniqueFourColumns

/-! Two-spoke grade-ten centers allow at most one three-contact high column. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_eleven_six_spoke_ten_two_columns
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hDef : ∀ x ∈ H, bareDegree G x ≤ 9 + (6 - spokes G H x))
    (hu : u ∈ H) (hu10 : bareDegree G u = 10) (hu2 : spokes G H u = 2) :
    let S := bareRow G u ∩ H
    let W := (H \ bareRow G u).erase u
    (∀ w ∈ W, bareContacts G S w ≤ 3) ∧
      (W.filter (fun w => 3 ≤ bareContacts G S w)).card ≤ 1 ∧
      (∑ w ∈ W, bareContacts G S w) ≤ 9 := by
  intro S W
  let d := ∑ x ∈ S, (6 - spokes G H x)
  let K := ∑ w ∈ W, bareContacts G S w
  have hCap := rank_eleven_six_spoke_ten_cut_bare_budget c hH hAlpha hSp hu hu10
  change 2 * spokes G H u + 1 + d ≤ ∑ w ∈ W, min (bareContacts G S w) 2 at hCap
  have hEq := sum_bareContacts_comm (G := G) S W
  change _ = K at hEq
  have hProfiles := rank_eleven_six_spoke_ten_two_cut_profiles c hH hAlpha hSp hGrade hDef hu hu10 hu2
  change (∑ x ∈ S, bareContacts G W x = 7 ∧ d = 2) ∨
    (∑ x ∈ S, bareContacts G W x = 8 ∧ d = 3) ∨
    (∑ x ∈ S, bareContacts G W x = 9 ∧ d = 3) at hProfiles
  rw [hEq] at hProfiles
  have hK9 : K ≤ 9 := by rcases hProfiles with h | h | h <;> omega
  have hDemand : 7 + (d - 2) ≤ ∑ w ∈ W, min (bareContacts G S w) 2 := by
    rcases hProfiles with h | h | h <;> omega
  have hTotal : K ≤ 8 + (d - 2) := by rcases hProfiles with h | h | h <;> omega
  obtain ⟨hCol,hFew⟩ := capped_column_surplus_at_most_one W (bareContacts G S) (d - 2) hDemand hTotal
  exact ⟨hCol,hFew,hK9⟩

#print axioms rank_eleven_six_spoke_ten_two_columns
end Erdos151.Order67
