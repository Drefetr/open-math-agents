import Order67PrivateGroups

/-! Private holders at a dominating ordinary independent eight-set. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- At order 67, an independent dominating eight with an outside common
neighbor has at least twenty ordinary private holders. -/
theorem dominating_eight_private_holders
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {x : Fin 67}
    (hI : I.card = 8) (hInd : G.IsIndepSet I) (hx : x ∉ I)
    (hDom : ∀ y ∉ I, ∃ a ∈ I, G.Adj y a)
    (hCenter : ∀ a ∈ I, G.Adj x a)
    (hDegree : ∀ a ∈ I, G.degree a ≤ 13) :
    20 ≤ ((univ \ I).filter fun y => (I.filter (G.Adj y)).card = 1).card := by
  have hCount := ordinary_private_card_add_degree_sum hInd hDom
  have hCap : (∑ a ∈ I, G.degree a) ≤ 104 := by
    calc
      _ ≤ ∑ _a ∈ I, (13 : Nat) := sum_le_sum hDegree
      _ = _ := by simp [hI]
  have hFilter : I.filter (G.Adj x) = I := filter_true_of_mem hCenter
  have hxOut : x ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ x, hx⟩
  have hExcess : 6 ≤ ∑ y ∈ univ \ I, ((I.filter (G.Adj y)).card - 2) := by
    have h := single_le_sum (f := fun y => (I.filter (G.Adj y)).card - 2)
      (fun _ _ => Nat.zero_le _) hxOut
    simpa [hFilter, hI] using h
  omega

open Classical in
/-- A common neighbor of an ordinary independent eight rules out
ordinary locality in the order-67 packing setup. -/
theorem common_neighbor_eight_not_ordinary_local
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {x : Fin 67}
    (hK4 : G.CliqueFree 4) (hI : I.card = 8) (hInd : G.IsIndepSet I) (hx : x ∉ I)
    (hCenter : ∀ a ∈ I, G.Adj x a)
    (hDegree : ∀ a ∈ I, G.degree a ≤ 13) :
    ¬ OrdinaryLocal G I := by
  intro hLocal
  have hCount := dominating_eight_private_holders hI hInd hx hLocal.1 hCenter hDegree
  have hCap := ordinary_private_budget_of_local (P := ∅) hK4 hLocal
    (by simp) (by simp)
  simp [hI] at hCap
  omega

end Erdos151.Order67
