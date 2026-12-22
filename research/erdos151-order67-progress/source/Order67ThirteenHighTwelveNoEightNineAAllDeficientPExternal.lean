import Order67ThirteenHighTwelveNoEightNineATwoDeficientExterior

/-! If all three other exterior highs are deficient, P has an exterior bare neighbor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_a_all_deficient_p_has_exterior_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hExterior : ∀ z ∈ H, z ≠ p → ¬ (bareDegree G z = 9 ∧ spokes G H z = 7) →
      spokes G H z ≤ 6) :
    ∃ z ∈ H, z ≠ p ∧ ¬ (bareDegree G z = 9 ∧ spokes G H z = 7) ∧ Bare G p z := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let N := A.filter (Bare G p)
  have hA9' : A.card = 9 := hA9
  obtain ⟨v, hvA⟩ := card_pos.mp (by omega : 0 < A.card)
  have hvH := (mem_filter.mp hvA).1
  have hvType := (mem_filter.mp hvA).2
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes
    hpH hp10 hvH hvType.1 hvType.2).2
  have hNbr := rank_twelve_no_eight_nine_a_grade_ten_two_a_neighbors c hH hAlpha hSpokes hA9
    hpH hp10 hvH hvType.1 hvType.2
  change 2 ≤ N.card at hNbr
  obtain ⟨a, haN⟩ := card_pos.mp (by omega : 0 < N.card)
  have haA := (mem_filter.mp haN).1
  have haH := (mem_filter.mp haA).1
  have haType := (mem_filter.mp haA).2
  have hpa := (mem_filter.mp haN).2
  have hap : Bare G a p := ⟨hpa.1.symm, fun ⟨t, hat, hpt⟩ => hpa.2 ⟨t, hpt, hat⟩⟩
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes haH haType.1 haType.2
  have hpJ : p ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hap⟩,hpH⟩)
  let S := (J ∩ H).erase p
  have hpT : p ∈ J ∩ H := mem_inter.mpr ⟨hpJ,hpH⟩
  have hS5 : S.card = 5 := by rw [card_erase_of_mem hpT, hWidth]
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes haH hJ hJ11 hRet
  have hSelected7 (z : Fin 67) (hzS : z ∈ S) : spokes G H z = 7 := by
    have hzT := (mem_erase.mp hzS).2
    have hzp := (mem_erase.mp hzS).1
    have hPair := sum_le_sum_of_subset_of_nonneg (s := ({p,z} : Finset (Fin 67))) (t := J ∩ H)
      (f := fun t => 7 - spokes G H t)
      (by intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl
          . exact hpT
          . exact hzT)
      (by intros; omega)
    simp [Ne.symm hzp, hp5] at hPair
    have hzCap := hSpokes z (mem_inter.mp hzT).2
    omega
  have hSA : S ⊆ A := by
    intro z hz
    have hzT := (mem_erase.mp hz).2
    have hzH := (mem_inter.mp hzT).2
    have hz7 := hSelected7 z hz
    by_contra hzA
    have hzNot : ¬ (bareDegree G z = 9 ∧ spokes G H z = 7) := by
      intro ht; exact hzA (mem_filter.mpr ⟨hzH,ht⟩)
    have hz6 := hExterior z hzH (mem_erase.mp hz).1 hzNot
    omega
  have hDisj : Disjoint S N := by
    apply Finset.disjoint_left.mpr
    intro z hzS hzN
    have hzJ := (mem_inter.mp (mem_erase.mp hzS).2).1
    have hpz := (mem_filter.mp hzN).2
    exact (hJ hpJ hzJ hpz.1.ne) hpz.1
  have hUnion : (S ∪ N).card = 5 + N.card := by rw [card_union_of_disjoint hDisj, hS5]
  have hCap : (S ∪ N).card ≤ A.card := card_le_card (union_subset hSA (filter_subset _ _))
  have hN4 : N.card ≤ 4 := by rw [hUnion, hA9'] at hCap; omega
  by_contra hn
  push Not at hn
  have hSub : bareRow G p ∩ H ⊆ N := by
    intro z hz
    have hzH := (mem_inter.mp hz).2
    have hpz := (mem_filter.mp (mem_inter.mp hz).1).2
    have hzp : z ≠ p := hpz.1.ne.symm
    have hzA : z ∈ A := by
      by_contra hzNot
      have ht : ¬ (bareDegree G z = 9 ∧ spokes G H z = 7) := by
        intro hh; exact hzNot (mem_filter.mpr ⟨hzH,hh⟩)
      exact hn z hzH hzp (fun h9 h7 => ht ⟨h9,h7⟩) hpz
    exact mem_filter.mpr ⟨hzA,hpz⟩
  have hRow5 : (bareRow G p ∩ H).card = 5 := by
    have hc := (bare_row_cut (G := G) (H := H) p).1
    omega
  have hc := card_le_card hSub
  omega

#print axioms rank_twelve_no_eight_nine_a_all_deficient_p_has_exterior_neighbor
end Erdos151.Order67
