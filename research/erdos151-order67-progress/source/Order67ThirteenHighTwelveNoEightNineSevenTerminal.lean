import Order67ThirteenHighTwelveNoEightNineSevenNoRetainedTen

/-! Every (9,7) high has the six-high retained eleven terminal. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_nine_seven_six_high_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 11 ∧
      (J ∩ H).card = 6 ∧ (bareRow G v ∩ H) ⊆ J ∧
      5 ≤ bareContacts G (J \ H) v ∧ 7 ≤ bareContacts G J v := by
  rcases rank_twelve_no_eight_nine_seven_successor_dichotomy c hH hAlpha hSpokes hvH hv9 hv7 with hTen | hEleven
  . obtain ⟨ I, hI, hLocal, hI10, hWidth, hKeep, hRet, hTotal ⟩ := hTen
    exact False.elim (rank_twelve_no_eight_nine_seven_no_retained_local_ten c hH hAlpha hSpokes
      hvH hv9 hv7 hI hLocal hI10 hWidth hKeep hRet hTotal)
  . exact hEleven

open Classical in
theorem rank_twelve_no_eight_nine_seven_high_neighbor_spokes_ge_five
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hzH : z ∈ H) (hvz : Bare G v z) : 5 ≤ spokes G H z := by
  obtain ⟨ J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal ⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes hvH hv9 hv7
  have hzOld : z ∈ bareRow G v ∩ H := mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hvz ⟩, hzH ⟩
  have hzJ := hKeep hzOld
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hvH hJ hJ11 hRet
  have hzTerm := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨ hzJ, hzH ⟩)
  have hzCap := hSpokes z hzH
  omega

#print axioms rank_twelve_no_eight_nine_seven_six_high_terminal
#print axioms rank_twelve_no_eight_nine_seven_high_neighbor_spokes_ge_five
end Erdos151.Order67
