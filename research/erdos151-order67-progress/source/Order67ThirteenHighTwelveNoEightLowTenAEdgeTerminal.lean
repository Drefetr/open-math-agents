import Order67ThirteenHighTwelveNoEightLowTenFourATerminalNoANeighbor

/-! An A--A bare edge forces each endpoint terminal to select all other A highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_low_ten_a_edge_terminal_keeps_other_five
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6) (hKeep : (ManyHigh.bareRow G v ∩ H) ⊆ J)
    (hRet : 5 ≤ bareContacts G (J \ H) v) (hTotal : 7 ≤ bareContacts G J v)
    (hzH : z ∈ H) (hz9 : bareDegree G z = 9) (hz7 : spokes G H z = 7) (hvz : Bare G v z) :
    ((H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)).erase v) ⊆ J := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let X := J ∩ A
  have hvA : v ∈ A := mem_filter.mpr ⟨ hvH, hv9, hv7 ⟩
  have hForced := rank_twelve_no_eight_low_spoke_ten_forces_six_a c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7
  have hA6 : A.card = 6 := hForced.2
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hFour := rank_twelve_no_eight_nine_seven_terminal_four_a c hH hAlpha hSpokes
    hvH hJ hJ11 hWidth hRet hTotal
  have he : (J ∩ H).filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7) = X := by
    ext t
    simp [X, A, and_assoc]
  rw [he] at hFour
  have hNotFour : X.card ≠ 4 := by
    intro he4
    have hFour' : ((J ∩ H).filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)).card = 4 := by rw [he, he4]
    exact (rank_twelve_no_eight_low_ten_four_a_terminal_no_a_neighbor c hH hAlpha hSpokes
      hpH hp10 hp4 hvH hv9 hv7 hJ hLocal hJ11 hWidth hKeep hRet hTotal hFour' hzH hz9 hz7) hvz
  have hSub : X ⊆ A.erase v := by
    intro t ht
    have htJ := (mem_inter.mp ht).1
    have htA := (mem_inter.mp ht).2
    have htv : t ≠ v := by intro he; subst t; exact hvJ htJ
    exact mem_erase.mpr ⟨ htv, htA ⟩
  have hCard : (A.erase v).card = 5 := by rw [card_erase_of_mem hvA, hA6]
  have hLe := card_le_card hSub
  have hEq : X = A.erase v := eq_of_subset_of_card_le hSub (by omega)
  change A.erase v ⊆ J
  intro t ht
  have htX : t ∈ X := hEq.symm ▸ ht
  exact (mem_inter.mp htX).1

#print axioms rank_twelve_no_eight_low_ten_a_edge_terminal_keeps_other_five
end Erdos151.Order67
