import Order67ThirteenHighTwelveSevenElevenImpossible

/-! Exact high grade budget for rank-twelve sets of spoke deficit at most two. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (spokeDeficit)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_eight_ten_high_sum_cap
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hD : spokeDeficit G H J ≤ 2) :
    (∑ x ∈ J ∩ H, bareDegree G x) ≤ 9 * (J ∩ H).card + spokeDeficit G H J + (J ∩ eightTenHighs G H).card := by
  let P := eightTenHighs G H
  let S := J ∩ H
  have hP : P ⊆ H := filter_subset _ _
  have hCap (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 9 + (8 - spokes G H x) + (if x ∈ P then 1 else 0) := by
    have hxH := (mem_inter.mp hx).2
    have h8 := ctx.spokesCap x hxH
    have h18 := ctx.grade_add_spokes_le_eighteen (hAlpha ▸ (by decide : 12 ≤ 13)) hxH
    have hb := (bare_degree_le_independence_number G x).trans hAlpha.le
    have hInd := single_le_sum (s := S) (f := fun q => 8 - spokes G H q) (fun _ _ => Nat.zero_le _) hx
    change 8 - spokes G H x ≤ spokeDeficit G H J at hInd
    by_cases hp : x ∈ P
    · have hh := (mem_filter.mp hp).2.2
      simp [hp,hh]
    · have hNo10 : ¬ (spokes G H x = 8 ∧ bareDegree G x = 10) := fun h => hp (mem_filter.mpr ⟨hxH,h.1,h.2⟩)
      have hNo12 : bareDegree G x ≠ 12 := fun h => by
        have hc := rank_twelve_eight_degree_twelve_spokes_le_five ctx hH hAlpha hxH h
        omega
      have hNo11 : ¬ (bareDegree G x = 11 ∧ spokes G H x = 7) :=
        fun h => rank_twelve_seven_eleven_impossible ctx hH hAlpha hxH h.1 h.2
      simp only [if_neg hp,add_zero]
      omega
  have hSum := sum_le_sum hCap
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sum_boole] at hSum
  have hFilter : S.filter (· ∈ P) = J ∩ P := by
    ext x
    simp only [S,mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hP h.2⟩,h.2⟩⟩
  rw [hFilter] at hSum
  change _ ≤ S.card * 9 + spokeDeficit G H J + (J ∩ P).card at hSum
  simpa only [S,P,Nat.mul_comm S.card 9] using hSum

#print axioms rank_twelve_eight_ten_high_sum_cap
end Erdos151.Order67
