import Order67ThirteenHighTwelveNoEightLowTenOmittedATwins

/-! Every A has another A with the same two high spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_low_ten_six_a_has_twin
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    ∃ u ∈ H, u ≠ v ∧ bareDegree G u = 9 ∧ spokes G H u = 7 ∧
      bareRow G u ∩ H = bareRow G v ∩ H := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  have hvA : v ∈ A := mem_filter.mpr ⟨ hvH, hv9, hv7 ⟩
  have hA6 : A.card = 6 := (rank_twelve_no_eight_low_spoke_ten_forces_six_a c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7).2
  obtain ⟨ J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal ⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes hvH hv9 hv7
  have hTerm := rank_twelve_no_eight_low_ten_a_terminal_four_a_two_d c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 hJ hLocal hJ11 hWidth hKeep hRet hTotal
  have hFour := hTerm.1
  have he : (J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7) = A ∩ J := by
    ext z
    simp [A, and_assoc, and_left_comm, and_comm]
  rw [he] at hFour
  have hPart := card_sdiff_add_card_inter A J
  have hO2 : (A \ J).card = 2 := by omega
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hvO : v ∈ A \ J := mem_sdiff.mpr ⟨ hvA, hvJ ⟩
  have hOther : ((A \ J).erase v).Nonempty := card_pos.mp (by rw [card_erase_of_mem hvO, hO2]; omega)
  obtain ⟨ u, hu ⟩ := hOther
  have huNe := ne_of_mem_erase hu
  have huO := mem_of_mem_erase hu
  have huA := (mem_sdiff.mp huO).1
  have huJ := (mem_sdiff.mp huO).2
  have huH := (mem_filter.mp huA).1
  have huType := (mem_filter.mp huA).2
  have hSame := rank_twelve_no_eight_low_ten_omitted_a_have_same_high_row c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7 huH huType.1 huType.2 huJ hJ hLocal hJ11 hWidth hKeep hRet hTotal
  exact ⟨ u, huH, huNe, huType.1, huType.2, hSame ⟩

#print axioms rank_twelve_no_eight_low_ten_six_a_has_twin
end Erdos151.Order67
