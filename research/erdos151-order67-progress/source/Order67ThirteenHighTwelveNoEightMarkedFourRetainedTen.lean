import Order67ThirteenHighTwelveNoEightMarkedFourLocalTen

/-! A retained ten cannot lose enough non-ten high spokes to meet its grade floor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_retained_two_non_tens_no_local_ten
    {G : SimpleGraph (Fin 67)} {H B I : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hvI : v ∉ I) (hTotal : 8 ≤ bareContacts G I v)
    (hOld2 : (B ∩ H).card = 2)
    (hOldGrade : ∀ x ∈ B ∩ H, bareDegree G x ≠ 10)
    (hWidthLost : (I ∩ H).card + ((B ∩ H) \ I).card ≤ 4) : False := by
  let S := I ∩ H
  let P := S.filter (fun x => bareDegree G x = 10)
  let V := (B ∩ H) ∩ I
  let L := (B ∩ H) \ I
  change S.card + L.card ≤ 4 at hWidthLost
  have hWidth : S.card ≤ 4 := by omega
  have hP3 := rank_twelve_no_eight_local_ten_at_least_three_grade_ten c hH hAlpha hSpokes
    hI hLocal hI10 hWidth hvI hTotal
  change 3 ≤ P.card at hP3
  have hVsub : V ⊆ S := by
    intro x hx
    exact mem_inter.mpr ⟨ (mem_inter.mp hx).2, (mem_inter.mp (mem_inter.mp hx).1).2 ⟩
  have hPsub : P ⊆ S := filter_subset _ _
  have hDisj : Disjoint P V := by
    apply Finset.disjoint_left.mpr
    intro x hp hv
    have hx10 := (mem_filter.mp hp).2
    have hxOld := (mem_inter.mp hv).1
    exact (hOldGrade x hxOld) hx10
  have hPV := card_le_card (union_subset hPsub hVsub)
  rw [card_union_of_disjoint hDisj] at hPV
  have hPart := card_sdiff_add_card_inter (B ∩ H) I
  change L.card + V.card = (B ∩ H).card at hPart
  change S.card + L.card ≤ 4 at hWidthLost
  omega

#print axioms rank_twelve_no_eight_retained_two_non_tens_no_local_ten
end Erdos151.Order67
