import Order67ThirteenHighTenSelectedMateFiveSpokeGivenSuccessorRound4
/-! A small high-grade sum produces an actual low-grade mate and purity. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_nine_five_row_32_actual_mate_pure_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {y : Fin 67} (hyH : y ∈ H) (hy9 : bareDegree G y = 9)
    (hy5 : spokes G H y = 5)
    (hSum : (∑ x ∈ bareRow G y ∩ H, bareDegree G x) ≤ 32) :
    ∃ t ∈ H, Bare G y t ∧ bareDegree G t ≤ 8 ∧ PureAt G y := by
  let R := bareRow G y ∩ H
  have hR4 : R.card = 4 := by
    have hh := (Erdos151.Order67.ManyHigh.bare_row_cut (G := G) (H := H) y).1
    change R.card + spokes G H y = bareDegree G y at hh
    omega
  have hExists : ∃ t ∈ R, bareDegree G t ≤ 8 := by
    by_contra hn
    have hEach (t : Fin 67) (ht : t ∈ R) : 9 ≤ bareDegree G t := by
      by_contra hh
      exact hn ⟨t,ht,by omega⟩
    have hLower := sum_le_sum (s := R) (f := fun _ => (9 : ℕ)) hEach
    simp [hR4] at hLower
    change (∑ t ∈ R, bareDegree G t) ≤ 32 at hSum
    omega
  obtain ⟨t,ht,ht8⟩ := hExists
  have htH := (mem_inter.mp ht).2
  have hyt := (mem_filter.mp (mem_inter.mp ht).1).2
  exact ⟨t,htH,hyt,ht8,thirteen_ten_nine_five_low_mate_pure_of_seven_spoke_cap
    hG hNo14 hAlpha hLow hGrade hH hSpokes hyH hy9 hy5 htH hyt ht8⟩

#print axioms thirteen_ten_nine_five_row_32_actual_mate_pure_round4
end
end Erdos151.Order67.ElevenHighThirteen
