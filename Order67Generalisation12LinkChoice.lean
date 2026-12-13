import Order67Generalisation12LinkLedger

/-! Select an actual saturated supergraph and a maximum retention set on its original vertices. -/
namespace Erdos151.Order67.LinkBounds
open Finset SimpleGraph
open scoped Classical

theorem choose_link {n : Nat} (H : SimpleGraph (Fin n)) (ht : H.CliqueFree 3) :
    ∃ (G : SimpleGraph (Fin n)) (I : Finset (Fin n)), H≤G ∧ G.CliqueFree 3 ∧
      (∀ F : SimpleGraph (Fin n), G≤F → F.CliqueFree 3 → F≤G) ∧
      G.IsIndepSet I ∧ (∀ A : Finset (Fin n), G.IsIndepSet A → A.card≤I.card) ∧ H.IsIndepSet I := by
  classical
  let N := (univ : Finset (Sym2 (Fin n))).card
  let P (k : Nat) := ∃ G : SimpleGraph (Fin n), H≤G ∧ G.CliqueFree 3 ∧ N-G.edgeFinset.card=k
  have hp : ∃ k, P k := ⟨_,H,le_rfl,ht,rfl⟩
  obtain ⟨G,hg,h3,eq⟩ := Nat.find_spec hp
  have sat (F : SimpleGraph (Fin n)) (sub : G≤F) (hF : F.CliqueFree 3) : F≤G := by
    by_contra ne
    have lt := card_lt_card (edgeFinset_ssubset_edgeFinset.mpr (lt_of_le_not_ge sub ne))
    have bound : F.edgeFinset.card≤N := card_le_card (subset_univ _)
    have low := Nat.find_min' hp (show P (N-F.edgeFinset.card) from ⟨F,hg.trans sub,hF,rfl⟩)
    omega
  let pool := (univ : Finset (Finset (Fin n))).filter fun A : Finset (Fin n) => G.IsIndepSet (A : Set (Fin n))
  have he : pool.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro x hx
    simp at hx
  obtain ⟨I,hi,largest⟩ := exists_max_image pool Finset.card he
  have ind := (mem_filter.mp hi).2
  refine ⟨G,I,hg,h3,sat,ind,fun A h => largest A (mem_filter.mpr ⟨mem_univ _,h⟩),?_⟩
  exact fun _ hx _ hy ne e => ind hx hy ne (hg e)

#print axioms choose_link
end Erdos151.Order67.LinkBounds
