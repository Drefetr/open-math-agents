import Order67ThirteenHighTwelveElevenThreeTenFiveSevenHighs

/-! Seven high anchors force retention of all five original high spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_ten_to_eleven_five_to_seven_retains_highs
    {C K H : Finset (Fin 67)} (hC : C.card = 10) (hK : K.card = 11)
    (hC5 : (C ∩ H).card = 5) (hK7 : (K ∩ H).card = 7)
    (hLost : (C \ K).card ≤ 1) : C ∩ H ⊆ K := by
  let A := C ∩ H
  let T := K ∩ H
  have hCut := card_sdiff_add_card_inter C K
  have hAdd := card_sdiff_add_card_inter K C
  rw [inter_comm K C] at hAdd
  have hNew : (K \ C).card ≤ 2 := by omega
  have hSub : T \ C ⊆ K \ C := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩
  have hNewT : (T \ C).card ≤ 2 := (card_le_card hSub).trans hNew
  have hPart := card_sdiff_add_card_inter T C
  have hEq : T ∩ C = A ∩ K := by ext x; simp [T, A, and_left_comm, and_assoc, and_comm]
  rw [hEq] at hPart
  have hKeep : (A ∩ K).card = A.card := by
    have hBound := card_le_card (inter_subset_left : A ∩ K ⊆ A)
    change A.card = 5 at hC5
    change T.card = 7 at hK7
    omega
  have hSubset : A ⊆ K := by
    have he : A ∩ K = A := eq_of_subset_of_card_le inter_subset_left (by omega)
    intro x hx
    exact (mem_inter.mp (he.symm ▸ hx)).2
  exact hSubset

open Classical in
theorem rank_twelve_eleven_three_one_new_high_ten_five_eleven_retains_highs
    {G : SimpleGraph (Fin 67)} {H J K : Finset (Fin 67)} {u q w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwJ : w ∉ J)
    (hw10 : bareDegree G w = 10) (hw5 : spokes G H w = 5)
    (hK : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hK11 : K.card = 11)
    (hRet : 4 ≤ bareContacts G (K \ H) w)
    (hStepK : OrdinaryEnlargementStep G (bareRow G w) K) : bareRow G w ∩ H ⊆ K := by
  have hK7 := rank_twelve_eleven_three_one_new_high_ten_five_eleven_seven_highs c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ hw10 hw5 hK hLocal hK11 hRet hStepK
  have hC10 : (bareRow G w).card = 10 := (TwelveHighUpper.bare_row_card w).trans hw10
  have hCut := (bare_row_cut (G := G) (H := H) w).1
  have hC5 : (bareRow G w ∩ H).card = 5 := by omega
  exact rank_twelve_ten_to_eleven_five_to_seven_retains_highs hC10 hK11 hC5 hK7 hStepK.lost

#print axioms rank_twelve_eleven_three_one_new_high_ten_five_eleven_retains_highs
end Erdos151.Order67
