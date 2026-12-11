import Order67ThirteenHighTenMAtMostTwoNoSelectedRootMateContactsRound4
/-! The root misses the pinned mark in the ordinary graph. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_pinned_mark_root_ordinary_nonadjacent_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9)
    {K : Finset (Fin 67)} {v z w : Fin 67}
    (hvH : v ∈ H) (hvK : v ∉ K) (hwK : w ∈ K) (hwH : w ∈ H)
    (hzH : z ∈ H) (hz7 : spokes G H z = 7) (hz8 : bareDegree G z = 8)
    (hzw : Bare G z w) : ¬ G.Adj z v := by
  have hHighCard : (H.filter (Bare G z)).card = 1 := by
    have hh := bare_grade_spoke_split (G := G) (H := H) z
    change bareDegree G z = spokes G H z + (H.filter (Bare G z)).card at hh
    omega
  have hwZ : w ∈ H.filter (Bare G z) := mem_filter.mpr ⟨hwH,hzw⟩
  have hHighEq : H.filter (Bare G z) = {w} := by
    obtain ⟨a,ha⟩ := card_eq_one.mp hHighCard
    have he : w = a := by simpa [ha] using hwZ
    simpa [he] using ha
  intro hzv
  have hPure := thirteen_ten_seven_spoke_grade_eight_pure hG hNo14 hAlpha hLow hB hzH hz7 hz8
  have hvZ : v ∈ H.filter (Bare G z) := mem_filter.mpr ⟨hvH,hPure v hzv⟩
  have hvw : v = w := by simpa [hHighEq] using hvZ
  exact hvK (hvw ▸ hwK)
#print axioms thirteen_ten_pinned_mark_root_ordinary_nonadjacent_round4
end
end Erdos151.Order67.ElevenHighThirteen
