import Order67PrivateGroups
import Order67SoleIsolateDomination

/-! An ordinary local terminal from a bare neighborhood of size at least seven
has order at least nine in the order-67 branch with ordinary degree at most thirteen. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem order67_bare_terminal_size_ge_nine {G : SimpleGraph (Fin 67)} {x : Fin 67}
    {K : Finset (Fin 67)} {m : Nat} (hK4 : G.CliqueFree 4) (hDegree : ∀ v, G.degree v ≤ 13)
    (hGrade : 7 ≤ bareDegree G x) (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K)
    (hChain : OrdinaryEnlargementChain G (bareNeighborhood G x) K m) :
    9 ≤ K.card := by
  classical
  by_contra! hSmall
  let I := bareNeighborhood G x
  have hCard : I.card = bareDegree G x := by simp [I, bareNeighborhood, bareDegree]
  obtain ⟨hSize, hLost, _⟩ := enlargement_chain_bounds hChain.toEnlargementChain
  change K.card = I.card + m at hSize
  change (I \ K).card ≤ m at hLost
  have hRetained : 6 ≤ (I ∩ K).card := by
    have hPartition := card_sdiff_add_card_inter I K
    omega
  have hContacts : 6 ≤ (K.filter (G.Adj x)).card := by
    refine hRetained.trans (card_le_card fun y hy => ?_)
    obtain ⟨hyI, hyK⟩ := mem_inter.mp hy
    have hxy : Bare G x y := by simpa [I, bareNeighborhood] using hyI
    exact mem_filter.mpr ⟨hyK, hxy.1⟩
  have hOmitted : x ∉ K := by
    intro hxK
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (K.filter (G.Adj x)).card by omega)
    obtain ⟨hyK, hxy⟩ := mem_filter.mp hy
    exact hInd hxK hyK hxy.ne hxy
  have hExcess : 4 ≤ ∑ v ∈ univ \ K, ((K.filter (G.Adj v)).card - 2) := by
    exact (show 4 ≤ (K.filter (G.Adj x)).card - 2 by omega).trans
      (single_le_sum (f := fun v => (K.filter (G.Adj v)).card - 2)
        (fun _ _ => Nat.zero_le _) (a := x) (by simp [hOmitted]))
  have hSum : (∑ v ∈ K, G.degree v) ≤ 13 * K.card := by
    calc
      _ ≤ ∑ _ ∈ K, (13 : Nat) := sum_le_sum (fun v _ => hDegree v)
      _ = _ := by simp [Nat.mul_comm]
  have hPrivate := ordinary_private_budget_of_local (P := ∅) hK4 hLocal (empty_subset _)
    (by simp)
  simp only [card_empty, add_zero] at hPrivate
  have hBudget := ordinary_private_card_add_degree_sum hInd hLocal.1
  omega

end Erdos151.Order67
