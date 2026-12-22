import Order67ThirteenHighElevenTwoNearTen

/-! Grade and deficit bounds for four selected highs in the near-ten case. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_two_eights_near_ten_grades
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2) (hn : J.card = 10)
    (hS : (J ∩ H).card = 4) (hRaw : 67 ≤ (∑ z ∈ J, bareDegree G z)) :
    (∀ a ∈ J ∩ H, ∀ b ∈ J ∩ H, a ≠ b →
      ¬ (bareDegree G a ≤ 8 ∧ bareDegree G b ≤ 8)) ∧
    (sevenDeficit G H J ≤ 5 →
      ∀ a ∈ J ∩ H, bareDegree G a = 8 + (7 - spokes G H a)) := by
  let S := J ∩ H
  let d := fun z => 7 - spokes G H z
  let δ := sevenDeficit G H J
  change S.card = 4 at hS
  obtain ⟨hCap,_⟩ := rank_eleven_two_eights_grade_caps c hH hAlpha hTwo
  have hPoint (z : Fin 67) (hz : z ∈ S) : bareDegree G z ≤ 8 + d z :=
    rank_eleven_two_eights_pointwise_eight_deficit c hH hAlpha hTwo (mem_inter.mp hz).2
  have hHi : 37 ≤ ∑ z ∈ S, bareDegree G z := by
    have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun z hz => c.lowGrade z (mem_sdiff.mp hz).2)
    rw [sum_const,smul_eq_mul] at hLo
    have hPart := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
    rw [sdiff_inter_self_left] at hPart
    change (∑ z ∈ J \ H, bareDegree G z) + (∑ z ∈ S, bareDegree G z) = _ at hPart
    have hCards := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hCards
    omega
  constructor
  · intro a ha b hb hab ⟨hA,hB⟩
    have hb' : b ∈ S.erase a := mem_erase.mpr ⟨Ne.symm hab,hb⟩
    have hAeq := sum_erase_add (f := bareDegree G) S ha
    have hBeq := sum_erase_add (f := bareDegree G) (S.erase a) hb'
    have hRest := sum_le_sum (s := (S.erase a).erase b) (g := fun _ => 10)
      (fun z hz => hCap z (mem_inter.mp (mem_erase.mp (mem_erase.mp hz).2).2).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hb',card_erase_of_mem ha,hS] at hRest
    omega
  · intro hδ z hz
    change δ ≤ 5 at hδ
    change z ∈ S at hz
    have hRest := sum_le_sum (s := S.erase z) (fun w hw => hPoint w (mem_erase.mp hw).2)
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hz,hS] at hRest
    have he := sum_erase_add (f := d) S hz
    change (∑ w ∈ S.erase z, d w) + d z = δ at he
    have hb := sum_erase_add (f := bareDegree G) S hz
    have hp := hPoint z hz
    change bareDegree G z = 8 + d z
    omega

#print axioms rank_eleven_two_eights_near_ten_grades
end Erdos151.Order67
