import Order67ThirteenHighTwelveNoEightFourASaturatedCrossing

/-! Under a low-spoke ten, a four-A terminal cannot see an A neighbor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_low_ten_four_a_terminal_no_a_neighbor
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6) (hKeep : (bareRow G v ∩ H) ⊆ J)
    (hRet : 5 ≤ bareContacts G (J \ H) v) (hTotal : 7 ≤ bareContacts G J v)
    (hFour : ((J ∩ H).filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)).card = 4)
    (hzH : z ∈ H) (hz9 : bareDegree G z = 9) (hz7 : spokes G H z = 7) : ¬ Bare G v z := by
  intro hvz
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let S := (H \ A).erase p
  let X := J ∩ A
  let Y := J ∩ S
  let O := S \ J
  have hvA : v ∈ A := mem_filter.mpr ⟨ hvH, hv9, hv7 ⟩
  have hzA : z ∈ A := mem_filter.mpr ⟨ hzH, hz9, hz7 ⟩
  have hRow := rank_twelve_no_eight_low_ten_six_a_high_row c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7
  change bareRow G p ∩ H = S ∧ G.IsIndepSet S at hRow
  have hForced := rank_twelve_no_eight_low_spoke_ten_forces_six_a c hH hAlpha hSpokes
    hpH hp10 hp4 hvH hv9 hv7
  have hS6 : S.card = 6 := by
    have hc := (ManyHigh.bare_row_cut (G := G) (H := H) p).1
    rw [hRow.1] at hc
    omega
  have hSat := rank_twelve_no_eight_nine_seven_terminal_four_a_saturated c hH hAlpha hSpokes
    hvH hJ hLocal hJ11 hWidth hRet hTotal hFour
  have hpJ : p ∉ J := by
    intro hpJ
    have ht := single_le_sum (s := J ∩ H) (f := fun t => 7 - spokes G H t)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨ hpJ, hpH ⟩)
    have hd := hSat.1
    omega
  have hX4 : X.card = 4 := by
    have he : (J ∩ H).filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7) = X := by
      ext t
      simp [X, A, and_assoc]
    rw [he] at hFour
    exact hFour
  have hSH : S ⊆ H := fun t ht => (mem_sdiff.mp (mem_of_mem_erase ht)).1
  have hYH : Y ⊆ H := inter_subset_right.trans hSH
  have hUnion : X ∪ Y = J ∩ H := by
    ext t
    simp only [X, Y, S, A, mem_union, mem_inter, mem_erase, mem_sdiff, mem_filter]
    constructor
    . intro ht
      rcases ht with h | h
      . exact ⟨ h.1, h.2.1 ⟩
      . exact ⟨ h.1, h.2.2.1 ⟩
    . intro ht
      by_cases he : bareDegree G t = 9 ∧ spokes G H t = 7
      . exact Or.inl ⟨ ht.1, ht.2, he ⟩
      . have htp : t ≠ p := by intro eq; subst t; exact hpJ ht.1
        exact Or.inr ⟨ ht.1, htp, ht.2, fun ha => he ha.2 ⟩
  have hXY : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro t htX htY
    have htA := (mem_inter.mp htX).2
    have htS := (mem_inter.mp htY).2
    exact (mem_sdiff.mp (mem_of_mem_erase htS)).2 htA
  have hXYcard := card_union_of_disjoint hXY
  rw [hUnion, hWidth, hX4] at hXYcard
  have hY2 : Y.card = 2 := by omega
  have hO4 : O.card = 4 := by
    have hc := card_sdiff_add_card_inter S J
    change O.card + (S ∩ J).card = S.card at hc
    rw [inter_comm S J] at hc
    change O.card + Y.card = S.card at hc
    omega
  have hvO : v ∉ O := by
    intro hv
    have hvS := (mem_sdiff.mp hv).1
    exact (mem_sdiff.mp (mem_of_mem_erase hvS)).2 hvA
  have hOH : O ⊆ H := sdiff_subset.trans hSH
  have hCross : ∀ t ∈ O, bareContacts G X t = 2 := by
    intro t ht
    have htS := (mem_sdiff.mp ht).1
    have htJ := (mem_sdiff.mp ht).2
    have htH := hSH htS
    have htv : t ≠ v := by intro he; subst t; exact hvO ht
    have hc := hSat.2.2.2.2 t (mem_sdiff.mpr ⟨ htH, htJ ⟩) htv
    have he : (J ∩ H).filter (Bare G t) = X.filter (Bare G t) := by
      ext q
      simp only [mem_filter]
      constructor
      . intro hq
        have hqUnion : q ∈ X ∪ Y := hUnion.symm ▸ hq.1
        rcases mem_union.mp hqUnion with hqX | hqY
        . exact ⟨ hqX, hq.2 ⟩
        . have hqS := (mem_inter.mp hqY).2
          exact False.elim ((hRow.2 htS hqS hq.2.1.ne) hq.2.1)
      . intro hq
        exact ⟨ hUnion ▸ mem_union_left Y hq.1, hq.2 ⟩
    unfold bareContacts at hc ⊢
    rw [he] at hc
    exact hc
  have hzJ := hKeep (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hvz ⟩, hzH ⟩)
  have hzX : z ∈ X := mem_inter.mpr ⟨ hzJ, hzA ⟩
  have hType : ∀ t ∈ X, bareDegree G t = 9 ∧ spokes G H t = 7 := by
    intro t ht
    exact (mem_filter.mp (mem_inter.mp ht).2).2
  have hzv : Bare G z v := ⟨ hvz.1.symm, fun ⟨ r, hzr, hvr ⟩ => hvz.2 ⟨ r, hvr, hzr ⟩ ⟩
  exact (rank_twelve_four_a_saturated_crossing_no_extra hX4 hO4 hOH hvH hvO hzX hType hCross) hzv

#print axioms rank_twelve_no_eight_low_ten_four_a_terminal_no_a_neighbor
end Erdos151.Order67
