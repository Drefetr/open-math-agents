import Order67ThirteenHighTwelveNoEightNineSevenTerminal

/-! A retained six-high terminal contains at least four (9,7) highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_twelve_no_eight_nine_seven_terminal_four_a
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hvH : v ∈ H) (hJ : G.IsIndepSet J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6) (hRet : 5 ≤ bareContacts G (J \ H) v)
    (hTotal : 7 ≤ bareContacts G J v) :
    4 ≤ ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card := by
  let S := J ∩ H
  let A := S.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let N := S \ A
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hvH hJ hJ11 hRet
  change (∑ z ∈ S, (7 - spokes G H z)) ≤ 2 at hDelta
  have hEach : ∀ z ∈ S, bareDegree G z + (if z ∈ N then 1 else 0) ≤ 9 + (7 - spokes G H z) := by
    intro z hz
    have hzH := (mem_inter.mp hz).2
    have hb := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hzH
    have hs := hSpokes z hzH
    by_cases hzA : z ∈ A
    . have hp := (mem_filter.mp hzA).2
      have hzN : z ∉ N := fun hn => (mem_sdiff.mp hn).2 hzA
      simp [hzN, hp.1, hp.2]
    . have hzN : z ∈ N := mem_sdiff.mpr ⟨ hz, hzA ⟩
      have hn : ¬ (bareDegree G z = 9 ∧ spokes G H z = 7) := fun hp => hzA (mem_filter.mpr ⟨ hz, hp ⟩)
      by_cases he : bareDegree G z = 10
      . have hc := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hzH he
        simp [hzN]
        omega
      . simp [hzN]
        omega
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul] at hSum
  have hInd : (∑ z ∈ S, if z ∈ N then 1 else 0) = N.card := by
    have he : S.filter (fun z => z ∈ N) = N := by ext z; simp [N, and_assoc]
    rw [← sum_filter, he]
    simp
  rw [hInd] at hSum
  have hLow := sum_le_sum (s := J \ H) (fun z hz => c.lowGrade z (mem_sdiff.mp hz).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hCards
  have hPart := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ z ∈ J \ H, bareDegree G z) + (∑ z ∈ S, bareDegree G z) = _ at hPart
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hEx := single_le_sum (s := univ \ J) (f := fun z => bareContacts G J z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ mem_univ _, hvJ ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ z ∈ J, bareDegree G z) = effective G J + _ at hRaw
  have hLocal := retained_contacts_local_of_successor_cap hvH hJ (k := 2) (by omega)
    (fun K hK hKsize hvK => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hK (by omega) hvK)
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  change S.card = 6 at hWidth
  have hN2 : N.card ≤ 2 := by omega
  have hPartCard : N.card + A.card = S.card := by
    change (S \ A).card + A.card = S.card
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  change 4 ≤ A.card
  omega

#print axioms rank_twelve_no_eight_nine_seven_terminal_four_a
end Erdos151.Order67
