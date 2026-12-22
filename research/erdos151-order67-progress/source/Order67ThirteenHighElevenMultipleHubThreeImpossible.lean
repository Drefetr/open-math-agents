import Order67ThirteenHighElevenMultipleHubThreeFourD
import Order67ThirteenHighElevenMultipleHubThreeAllThree
import Order67ThirteenHighElevenMultipleHubThreeSmallImpossible
/-! Three eleven hubs force twelve disjoint degree-ten spokes among ten highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open Classical in
theorem rank_eleven_three_grade_eleven_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hM3 : (H.filter (fun x => bareDegree G x = 11)).card = 3)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) : False := by
  let M := H.filter (fun x => bareDegree G x = 11)
  let F := fun x => (H.filter (Bare G x)).filter (fun y => bareDegree G y = 10 ∧ spokes G H y = 6)
  have hAll3 : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x = 3 := by
    by_cases hh : ∃ x ∈ H, bareDegree G x = 11 ∧ spokes G H x = 3
    · obtain ⟨x,hxH,hx11,hx3⟩ := hh
      exact rank_eleven_three_hub_spoke_three_all_three c hH hAlpha hM3 hxH hx11 hx3
    · have hAll2 : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≤ 2 := by
        intro x hxH hx11
        have hr := rank_eleven_three_grade_eleven_spokes_range c hH hAlpha hM3 hxH hx11
        have hne : spokes G H x ≠ 3 := by
          intro he
          exact hh ⟨x,hxH,hx11,he⟩
        omega
      exact False.elim (rank_eleven_three_small_hubs_impossible c hH hAlpha hM3 hAll2 hpH hp11)
  have hF4 : ∀ x ∈ M, (F x).card = 4 := by
    intro x hx
    have hxH := (mem_filter.mp hx).1
    have hx11 := (mem_filter.mp hx).2
    exact rank_eleven_three_hub_spoke_three_four_D c hH hAlpha hM3 hxH hx11 (hAll3 x hxH hx11)
  have hDisj : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → Disjoint (F x) (F y) := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro s hsx hsy
    have hsBase := (mem_filter.mp hsx).1
    have hsH := (mem_filter.mp hsBase).1
    have hxs := (mem_filter.mp hsBase).2
    have hs10 := (mem_filter.mp hsx).2.1
    have hs6 := (mem_filter.mp hsx).2.2
    have hys := (mem_filter.mp (mem_filter.mp hsy).1).2
    have hsx' : Bare G s x := ⟨hxs.1.symm, fun ⟨z,hzs,hzx⟩ => hxs.2 ⟨z,hzx,hzs⟩⟩
    have hsy' : Bare G s y := ⟨hys.1.symm, fun ⟨z,hzs,hzy⟩ => hys.2 ⟨z,hzy,hzs⟩⟩
    have hxH := (mem_filter.mp hx).1
    have hx11 := (mem_filter.mp hx).2
    have hyH := (mem_filter.mp hy).1
    have hy11 := (mem_filter.mp hy).2
    exact rank_eleven_ten_six_no_two_small_eleven_neighbors c hH hAlpha hxH hx11
      (by rw [hAll3 x hxH hx11]) hyH hy11 (by rw [hAll3 y hyH hy11]) hxy hsH hs10 hs6 hsx' hsy'
  have hSub : M.biUnion F ⊆ H \ M := by
    intro s hs
    obtain ⟨x,hxM,hxs⟩ := mem_biUnion.mp hs
    have hs' := mem_filter.mp hxs
    have hsH := (mem_filter.mp hs'.1).1
    have hs10 := hs'.2.1
    have hsnot : s ∉ M := by
      intro hm
      have hs11 := (mem_filter.mp hm).2
      omega
    exact mem_sdiff.mpr ⟨hsH,hsnot⟩
  have hUnion : (M.biUnion F).card = 12 := by
    rw [card_biUnion hDisj]
    calc
      _ = ∑ _x ∈ M, (4 : ℕ) := by apply sum_congr rfl; exact hF4
      _ = 12 := by simp [M,hM3]
  have hRest : (H \ M).card = 10 := by
    have hmH : M ⊆ H := filter_subset _ _
    have hh := card_sdiff_add_card_inter H M
    have hInter : H ∩ M = M := inter_eq_right.mpr hmH
    rw [hInter,hH] at hh
    change M.card = 3 at hM3
    omega
  have := card_le_card hSub
  omega
#print axioms rank_eleven_three_grade_eleven_impossible
end Erdos151.Order67
