import Order67ThirteenHighTwelveAfterIsolationHighGrade
import Order67ThirteenHighTwelveAfterIsolationNoElevenFive

/-! The isolated grade envelope is attained only at (9,7) or (10,6). -/
namespace Erdos151.Order67.LocalEndpoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem gen03_isolated_grade_equality_boundary
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hm : 1 ≤ (H.filter (fun y => spokes G H y = 8)).card)
    (hIso : ∀ y ∈ H, spokes G H y = 8 → bareContacts G H y = 0)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y))
    {p : Fin 67} (hpH : p ∈ H)
    (hEq : bareDegree G p = 9 + (7 - spokes G H p)) :
    (bareDegree G p = 9 ∧ spokes G H p = 7) ∨
      (bareDegree G p = 10 ∧ spokes G H p = 6) := by
  have hpCap := (bare_degree_le_independence_number G p).trans hAlpha.le
  have hpSp := ctx.spokesCap p hpH
  have hpNot12 : bareDegree G p ≠ 12 := by
    intro h12
    have h := gen03_isolated_high_grade_restriction ctx hH hAlpha hP hIso hpH (by omega)
    have hz := h.1 h12
    omega
  have hpNot11 : bareDegree G p ≠ 11 := by
    intro h11
    have h5 : spokes G H p = 5 := by omega
    exact gen03_isolated_no_eleven_five ctx hH hAlpha hP hm hIso hGrade hpH h11 h5
  have hpNot8 : spokes G H p ≠ 8 := by
    intro h8
    have hZero := hIso p hpH h8
    obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) p
    rw [he] at hc
    omega
  omega

#print axioms gen03_isolated_grade_equality_boundary
end Erdos151.Order67.LocalEndpoint
