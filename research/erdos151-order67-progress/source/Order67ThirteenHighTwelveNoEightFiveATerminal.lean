import Order67ThirteenHighTwelveNoEightNineSevenAtLeastFive

/-! If there are exactly five A highs, every A terminal retains the other four. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_five_a_terminal_keeps_others
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hA5 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 5)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ v ∉ J ∧
      ((H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).erase v) ⊆ J ∧
      (bareRow G v ∩ H) ⊆ J := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  have hvA : v ∈ A := mem_filter.mpr ⟨ hvH, hv9, hv7 ⟩
  obtain ⟨ J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal ⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes hvH hv9 hv7
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hFour := rank_twelve_no_eight_nine_seven_terminal_four_a c hH hAlpha hSpokes
    hvH hJ hJ11 hWidth hRet hTotal
  have he : (J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7) = J ∩ A := by
    ext z
    simp [A, and_assoc]
  rw [he] at hFour
  have hSub : J ∩ A ⊆ A.erase v := by
    intro z hz
    have hzJ := (mem_inter.mp hz).1
    have hzA := (mem_inter.mp hz).2
    have hzNe : z ≠ v := by intro he; subst z; exact hvJ hzJ
    exact mem_erase.mpr ⟨ hzNe, hzA ⟩
  have hCard : (A.erase v).card = 4 := by rw [card_erase_of_mem hvA, hA5]
  have hEq : J ∩ A = A.erase v := eq_of_subset_of_card_le hSub (by omega)
  have hOthers : A.erase v ⊆ J := by
    intro z hz
    have hzJA : z ∈ J ∩ A := hEq.symm ▸ hz
    exact (mem_inter.mp hzJA).1
  exact ⟨ J, hJ, hvJ, hOthers, hKeep ⟩

#print axioms rank_twelve_no_eight_five_a_terminal_keeps_others
end Erdos151.Order67
