import Order67ThirteenHighTwelveTwoMarkOutsideNineSeven
import Order67ThirteenHighTwelveAfterIsolationLowPurity
import Order67GraphTerminalOverlap

namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

/-- A zero-excess receiver cannot share three pure newly chosen highs with
an eleven-vertex (9,7) source terminal containing its root. -/
theorem two_mark_outside_three_shared_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hm : (H.filter fun u => spokes G H u = 8).card = 2)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    {y : Fin 67} (f : LocalEndpoint.Endpoint G H (bareRow G y))
    (r : LocalEndpoint.Endpoint G H I) (shared : Finset (Fin 67))
    (hy9 : bareDegree G y = 9) (hy7 : spokes G H y = 7)
    (hyF : y ∉ f.J) (hyR : y ∈ r.J) (hrEx : r.lowExcess = 0)
    (hfSize : f.J.card = 11) (hfWidth : f.width = 6)
    (hSource : shared ⊆ f.J) (hShared : shared ⊆ r.J) (hThree : 3 ≤ shared.card)
    (hType : ∀ z ∈ shared, z ∈ H ∧
      ((bareDegree G z = 9 ∧ spokes G H z = 7) ∨
       (bareDegree G z = 10 ∧ spokes G H z = 6))) : False := by
  have hStep : f.steps = 2 := by
    have hh := f.size
    rw [TwelveHighUpper.bare_row_card y,hy9,hfSize] at hh
    omega
  have hOldWidth : (bareRow G y ∩ H).card = 2 := by
    obtain ⟨hc,_⟩ := ManyHigh.bare_row_cut (G := G) (H := H) y
    omega
  have hGain : (f.J ∩ H).card = (bareRow G y ∩ H).card + 2 * f.steps := by
    change f.width = _
    omega
  have hGood : ∀ z ∈ shared, ∀ l ∉ H, G.Adj z l → Bare G z l := by
    intro z hz l hl hzL
    obtain ⟨hzH,hzType⟩ := hType z hz
    exact gen03_boundary_high_low_pure ctx hH hAlpha hP (by omega) hGrade hzH hzType
      l (mem_sdiff.mpr ⟨mem_univ _,hl⟩) hzL
  have hBound := ordinary_terminal_shared_low_good_le f.chain hGain
    (fun l hl => (mem_filter.mp hl).2) r.independent hyR hyF hSource hShared hGood
  change shared.card ≤ f.steps + r.lowExcess at hBound
  omega

#print axioms two_mark_outside_three_shared_impossible
end Erdos151.Order67.AfterIsolation
