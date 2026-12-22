import Order67ThirteenHighTwelveElevenThreeTenFiveNonlocal

/-! The (10,5) survivor has a local eleven successor retaining four low spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
theorem rank_twelve_eleven_three_one_new_high_ten_five_local_eleven
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwJ : w ∉ J)
    (hw10 : bareDegree G w = 10) (hw5 : spokes G H w = 5) :
    ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ OrdinaryLocal G K ∧ K.card = 11 ∧
      4 ≤ bareContacts G (K \ H) w ∧ OrdinaryEnlargementStep G (bareRow G w) K := by
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
  have hNonlocal := rank_twelve_eleven_three_one_new_high_ten_five_bare_row_not_local c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ hw10 hw5
  have hC : G.IsIndepSet (bareRow G w) := bare_row_independent w
  obtain ⟨K, hK, hStepK⟩ := exists_ordinary_enlargement_step hC hNonlocal
  have hC10 : (bareRow G w).card = 10 := (bare_row_card w).trans hw10
  have hK11 : K.card = 11 := by rw [hStepK.size, hC10]
  have hOld : bareContacts G (bareRow G w \ H) w = 5 := by
    have he : bareContacts G (bareRow G w \ H) w = spokes G H w := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hLoss := low_contacts_drop_at_most_one (H := H) w hStepK
  have hRet : 4 ≤ bareContacts G (K \ H) w := by omega
  have hLocal := retained_contacts_local_of_successor_cap hwH hK (k := 2) (by omega)
    (fun L hL hLsize hwL => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hL (by omega) hwL)
  exact ⟨K, hK, hLocal, hK11, hRet, hStepK⟩

#print axioms rank_twelve_eleven_three_one_new_high_ten_five_local_eleven
end Erdos151.Order67
