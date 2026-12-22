import Order67ThirteenHighTwelveNoEightNineSevenTerminalFourA

/-! Any (9,7) high forces at least five such highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_nine_seven_at_least_five
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    5 ≤ (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  obtain ⟨ J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal ⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes hvH hv9 hv7
  have hFour := rank_twelve_no_eight_nine_seven_terminal_four_a c hH hAlpha hSpokes
    hvH hJ hJ11 hWidth hRet hTotal
  have he : (J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7) = J ∩ A := by
    ext z
    simp [A, and_assoc]
  rw [he] at hFour
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hvNot : v ∉ J ∩ A := fun hv => hvJ (mem_inter.mp hv).1
  have hvA : v ∈ A := mem_filter.mpr ⟨ hvH, hv9, hv7 ⟩
  have hSub : insert v (J ∩ A) ⊆ A := insert_subset hvA inter_subset_right
  have hc := card_le_card hSub
  rw [card_insert_of_notMem hvNot] at hc
  change 5 ≤ A.card
  omega

#print axioms rank_twelve_no_eight_nine_seven_at_least_five
end Erdos151.Order67
