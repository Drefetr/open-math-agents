import Order67TwelveHighSevenElevenFour
import Order67TwelveHighSevenSpokeFinish

/-! Applying the shared seven-spoke reductions at independence twelve. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.no_eight_no_twelve_retaining_low (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hAlpha : G.indepNum = 12)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hu : u ∈ H \ I) (hKeep : 1 ≤ bareContacts G (I \ H) u) : False := by
  have hZero := (c.no_eight_twelve_selected_spokes hSpokes hAlpha hI hI12).2 u hu
  omega

open Classical in
theorem Context.no_eight_grade_eleven_spokes_le_three (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hAlpha : G.indepNum = 12)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 11) : spokes G H u ≤ 3 :=
  c.no_eight_eleven_spokes_le_three hSpokes
    (fun _ hv => c.no_eight_grade_le_eleven hSpokes hAlpha hv)
    (fun _ hv => c.no_eight_seven_spoke_grade_le_nine hSpokes hAlpha hv)
    (fun _ hv => c.no_eight_ten_spokes_le_five hSpokes hAlpha hv)
    (fun _ hv => c.no_eight_eleven_spokes_le_four hSpokes hAlpha hv)
    (fun hI hI12 hw hKeep => c.no_eight_no_twelve_retaining_low hSpokes hAlpha hI hI12 hw hKeep) hu hb

open Classical in
theorem Context.no_eight_seven_spoke_grade_le_eight (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hAlpha : G.indepNum = 12)
    {u : Fin 67} (hu : u ∈ H) (hs : spokes G H u = 7) : bareDegree G u ≤ 8 :=
  c.seven_spoke_grade_le_eight_after_eleven_four hSpokes
    (fun _ hv => c.no_eight_grade_le_eleven hSpokes hAlpha hv)
    (fun _ hv => c.no_eight_seven_spoke_grade_le_nine hSpokes hAlpha hv)
    (fun _ hv => c.no_eight_ten_spokes_le_five hSpokes hAlpha hv)
    (fun _ hv => c.no_eight_grade_eleven_spokes_le_three hSpokes hAlpha hv) hAlpha.le
    (fun _ hI hI12 _ hw hKeep => c.no_eight_no_twelve_retaining_low hSpokes hAlpha hI hI12 hw hKeep) hu hs

#print axioms Context.no_eight_seven_spoke_grade_le_eight

end Erdos151.Order67.TwelveHighUpper
