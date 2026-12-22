import Order67TwelveHighElevenSevenInitial
import Order67TwelveHighSevenElevenFour
import Order67TwelveHighSevenSpokeFinish

/-! Apply the shared seven-spoke grade restrictions at independence eleven. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

def Context.seven_upper (c : Context G H) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) :
    TwelveHighUpper.Context G H :=
  ⟨⟨c.fourFree, c.no14, c.twelve.le.trans (by decide), c.lowGrade,
    fun v hv => (hSpokes v hv).trans (by decide)⟩, c.twelve, by rw [c.eleven]; decide⟩

open Classical in
theorem Context.seven_initial_grade_caps (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) :
    (∀ v ∈ H, bareDegree G v = 11 → spokes G H v ≤ 3) ∧
    (∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8) := by
  let upper := c.seven_upper hSpokes
  have hTop (v : Fin 67) (_ : v ∈ H) : bareDegree G v ≤ 11 :=
    (bare_degree_le_independence_number G v).trans_eq c.eleven
  have hSeven (v : Fin 67) (hv : v ∈ H) (hv7 : spokes G H v = 7) : bareDegree G v ≤ 9 :=
    c.seven_spoke_grade_at_most_nine hv hv7
  have hTen (v : Fin 67) (hv : v ∈ H) (hv10 : bareDegree G v = 10) : spokes G H v ≤ 5 :=
    c.seven_ten_spokes_le_five hSpokes hv hv10
  have hEleven (v : Fin 67) (hv : v ∈ H) (hv11 : bareDegree G v = 11) : spokes G H v ≤ 4 :=
    c.seven_eleven_spokes_le_four hSpokes hv hv11
  have hNoTwelve (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hI12 : I.card = 12) : False := by
    have h := hI.card_le_indepNum
    rw [c.eleven] at h
    omega
  have hEleven3 (v : Fin 67) (hv : v ∈ H) (hv11 : bareDegree G v = 11) : spokes G H v ≤ 3 :=
    upper.no_eight_eleven_spokes_le_three hSpokes hTop hSeven hTen hEleven
      (fun hI hI12 _ _ => hNoTwelve _ hI hI12) hv hv11
  exact ⟨hEleven3, fun _ hv hv7 =>
    upper.seven_spoke_grade_le_eight_after_eleven_four hSpokes hTop hSeven hTen hEleven3
      (c.eleven.le.trans (by decide)) (fun I hI hI12 _ _ _ => hNoTwelve I hI hI12) hv hv7⟩

#print axioms Context.seven_initial_grade_caps

end Erdos151.Order67.TwelveHighEleven
