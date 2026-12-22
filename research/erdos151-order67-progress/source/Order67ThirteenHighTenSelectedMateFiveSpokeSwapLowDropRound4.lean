import Order67ThirteenHighTenSelectedMateFiveSpokeSwapBudgetRound4
/-! A low-grade high row forces its real successor to drop a low anchor and add a high. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_nine_five_row_32_low_drop_high_add_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    {y : Fin 67} (hy9 : bareDegree G y = 9) (hy5 : spokes G H y = 5)
    (hHighSum : (∑ x ∈ bareRow G y ∩ H, bareDegree G x) ≤ 32)
    (hHighLower : ∀ a ∈ bareRow G y ∩ H, 7 ≤ bareDegree G a) :
    ∃ a ∈ bareRow G y \ H, ∃ x z,
      OrdinaryPrivateAt G (bareRow G y) a x ∧
      OrdinaryPrivateAt G (bareRow G y) a z ∧ x ≠ z ∧ ¬ G.Adj x z ∧
      G.IsIndepSet (insert x (insert z ((bareRow G y).erase a)) : Finset (Fin 67)) ∧
      (insert x (insert z ((bareRow G y).erase a))).card = 10 ∧
      (x ∈ H ∨ z ∈ H) ∧ bareDegree G a + 12 ≤ bareDegree G x + bareDegree G z ∧
      (bareDegree G a = 5 → x ∈ H ∧ z ∈ H ∧ 8 ≤ bareDegree G x ∧ 8 ≤ bareDegree G z) := by
  obtain ⟨a,ha,x,z,hx,hz,hxz,hMiss,hI,hI10,hBudget,ha6,hIf5⟩ :=
    thirteen_ten_nine_five_row_32_private_swap_budget_round4
      hG hNo14 hAlpha hLow hGrade hy9 hy5 hHighSum
  have haLow : a ∉ H := by
    intro haH
    have hh := hHighLower a (mem_inter.mpr ⟨ha,haH⟩)
    omega
  have hOneHigh : x ∈ H ∨ z ∈ H := by
    by_contra hn
    have hxLow : x ∉ H := fun h => hn (Or.inl h)
    have hzLow : z ∉ H := fun h => hn (Or.inr h)
    have hx5 := hLow x hxLow
    have hz5 := hLow z hzLow
    omega
  exact ⟨a,mem_sdiff.mpr ⟨ha,haLow⟩,x,z,hx,hz,hxz,hMiss,hI,hI10,hOneHigh,hBudget,hIf5⟩

#print axioms thirteen_ten_nine_five_row_32_low_drop_high_add_round4
end
end Erdos151.Order67.ElevenHighThirteen
