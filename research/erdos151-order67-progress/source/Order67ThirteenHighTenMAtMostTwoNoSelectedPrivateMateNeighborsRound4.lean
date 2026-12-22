import Order67ThirteenHighTenMAtMostTwoNoSelectedRootPrivateRound4
/-! A bare private mate excludes all other private vertices at the same anchor. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)}
open Classical in
theorem thirteen_ten_bare_private_mate_other_neighbor_has_second_anchor_round4
    {K : Finset (Fin 67)} {w z u : Fin 67}
    (hLocal : OrdinaryLocal G K) (hwK : w ∈ K)
    (hzPrivate : OrdinaryPrivateAt G K w z) (hzw : Bare G z w)
    (huK : u ∉ K) (huw : G.Adj u w) (hzu : z ≠ u) :
    ∃ a ∈ K.erase w, G.Adj u a := by
  by_contra hn
  have huPrivate : OrdinaryPrivateAt G K w u := by
    refine ⟨huK,huw,?_⟩
    intro a haK haw hua
    apply hn
    exact ⟨a,mem_erase.mpr ⟨haw,haK⟩,hua⟩
  have hzuAdj := hLocal.2 w hwK z u hzPrivate huPrivate hzu
  exact hzw.2 ⟨u,hzuAdj.symm,huw⟩
#print axioms thirteen_ten_bare_private_mate_other_neighbor_has_second_anchor_round4
end
end Erdos151.Order67.ElevenHighThirteen
