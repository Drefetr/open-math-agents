import Order67ThirteenHighTwelveNoEightNineSevenAtLeastSix

/-! A grade-ten high exhausts the deficit in a six-high A terminal. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_nine_seven_terminal_ten_profile
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hvH : v ∈ H) (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6) (hRet : 5 ≤ bareContacts G (J \ H) v)
    (hTotal : 7 ≤ bareContacts G J v) (hpH : p ∈ H) (hpJ : p ∈ J) (hp10 : bareDegree G p = 10) :
    spokes G H p = 5 ∧
    (∀ z ∈ (J ∩ H).erase p, spokes G H z = 7 ∧ bareDegree G z ≤ 9) ∧
    4 ≤ ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card := by
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hvH hJ hJ11 hRet
  have hpTerm := single_le_sum (s := J ∩ H) (f := fun z => 7 - spokes G H z)
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨ hpJ, hpH ⟩)
  have hpCap := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hpH hp10
  have hp5 : spokes G H p = 5 := by omega
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hSat := rank_twelve_local_eleven_five_spoke_saturation c hH hAlpha hSpokes
    hJ hLocal hJ11 hpH hpJ hp5 hvH hvJ hRet
  have hFour := rank_twelve_no_eight_nine_seven_terminal_four_a c hH hAlpha hSpokes
    hvH hJ hJ11 hWidth hRet hTotal
  refine ⟨ hp5, ?_, hFour ⟩
  intro z hz
  have hz7 := hSat.1 z hz
  have hzH := (mem_inter.mp (mem_of_mem_erase hz)).2
  have hzCap := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hzH
  have hz9 : bareDegree G z ≤ 9 := by
    by_contra! hn
    have he : bareDegree G z = 10 := by omega
    have hc := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hzH he
    omega
  exact ⟨ hz7, hz9 ⟩

#print axioms rank_twelve_no_eight_nine_seven_terminal_ten_profile
end Erdos151.Order67
