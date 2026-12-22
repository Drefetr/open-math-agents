import Order67ThirteenHighTenMAtMostTwoNoSelectedRootLowRound4
import Order67ThirteenHighTenMAtMostTwoNoSelectedRootMarkRound4
import Order67ThirteenHighTenSevenGradeEightPure
/-! Root-bare marks sharing their selected mate cannot occur twice. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open AtMostFiveHigh (swap_two)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_root_bare_pinned_mark_private_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9)
    {K : Finset (Fin 67)} {v z w : Fin 67}
    (hRootLow : ∀ x ∈ K \ H, Bare G v x)
    (hzH : z ∈ H) (hzK : z ∉ K) (hz7 : spokes G H z = 7) (hz8 : bareDegree G z = 8)
    (hwK : w ∈ K) (hwH : w ∈ H) (hzw : Bare G z w) (hvz : Bare G v z) :
    OrdinaryPrivateAt G K w z := by
  have hOne := thirteen_ten_pinned_mark_root_bare_one_contact_round4 hRootLow hz7 hz8 hwK hwH hzw hvz
  have hEq : K.filter (Bare G z) = {w} := by
    have hCard : (K.filter (Bare G z)).card = 1 := hOne
    obtain ⟨a,ha⟩ := card_eq_one.mp hCard
    have hwMem : w ∈ K.filter (Bare G z) := mem_filter.mpr ⟨hwK,hzw⟩
    have he : w = a := by simpa [ha] using hwMem
    simpa [he] using ha
  have hPure := thirteen_ten_seven_spoke_grade_eight_pure hG hNo14 hAlpha hLow hB hzH hz7 hz8
  refine ⟨hzK,hzw.1,?_⟩
  intro x hxK hxne hzx
  have hxMem : x ∈ K.filter (Bare G z) := mem_filter.mpr ⟨hxK,hPure x hzx⟩
  have he : x = w := by simpa [hEq] using hxMem
  exact hxne he

open Classical in
theorem thirteen_ten_two_root_bare_pinned_marks_impossible_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9)
    {K : Finset (Fin 67)} {v z₁ z₂ w : Fin 67}
    (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    (hRootLow : ∀ x ∈ K \ H, Bare G v x) (hwK : w ∈ K) (hwH : w ∈ H)
    (hz₁H : z₁ ∈ H) (hz₁K : z₁ ∉ K) (hz₁7 : spokes G H z₁ = 7) (hz₁8 : bareDegree G z₁ = 8)
    (hz₂H : z₂ ∈ H) (hz₂K : z₂ ∉ K) (hz₂7 : spokes G H z₂ = 7) (hz₂8 : bareDegree G z₂ = 8)
    (hz₁w : Bare G z₁ w) (hz₂w : Bare G z₂ w) (hne : z₁ ≠ z₂)
    (hvz₁ : Bare G v z₁) (hvz₂ : Bare G v z₂) : False := by
  have hPriv₁ := thirteen_ten_root_bare_pinned_mark_private_round4 hG hNo14 hAlpha hLow hB hRootLow hz₁H hz₁K hz₁7 hz₁8 hwK hwH hz₁w hvz₁
  have hPriv₂ := thirteen_ten_root_bare_pinned_mark_private_round4 hG hNo14 hAlpha hLow hB hRootLow hz₂H hz₂K hz₂7 hz₂8 hwK hwH hz₂w hvz₂
  have hNoAdj : ¬ G.Adj z₁ z₂ := by
    intro ha
    exact hvz₁.2 ⟨z₂,hvz₂.1.symm,ha.symm⟩
  obtain ⟨hJ,hJcard⟩ := swap_two hK hwK hPriv₁ hPriv₂ hne hNoAdj
  have hBound := hJ.card_le_indepNum
  omega
#print axioms thirteen_ten_root_bare_pinned_mark_private_round4
#print axioms thirteen_ten_two_root_bare_pinned_marks_impossible_round4
end
end Erdos151.Order67.ElevenHighThirteen
