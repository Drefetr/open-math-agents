import Order67Generalisation13DegreeTwoLinkCount

/-! A degree-two link gives the squared correction in the deterministic deletion score. -/
namespace Erdos151.Order67.LinkBounds
open Finset SimpleGraph
open scoped Classical

private theorem missing_side_large {n k : Nat} (G : SimpleGraph (Fin n)) (r a b : Fin n)
    (rb : G.Adj r b) (hk : G.degree b≤k) :
    n-2-k ≤ ((univ \ ({r,a,b} : Finset (Fin n))).filter fun x => ¬G.Adj b x).card := by
  classical
  let L := (univ \ ({r,a,b} : Finset (Fin n))).filter fun x => ¬G.Adj b x
  let B := G.neighborFinset b
  have sub : (univ : Finset (Fin n))⊆insert a (insert b (L∪B)) := by
    intro x _
    by_cases xa : x=a
    · exact mem_insert.mpr (Or.inl xa)
    by_cases xb : x=b
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl xb))
    apply mem_insert_of_mem
    apply mem_insert_of_mem
    by_cases bx : G.Adj b x
    · exact mem_union_right _ ((G.mem_neighborFinset _ _).mpr bx)
    · have xr : x≠r := fun h => bx (h.symm ▸ rb.symm)
      exact mem_union_left _ (mem_filter.mpr ⟨by simp [xr,xa,xb],bx⟩)
  have hs := card_le_card sub
  rw [card_univ,Fintype.card_fin] at hs
  have h1 := card_insert_le a (insert b (L∪B))
  have h2 := card_insert_le b (L∪B)
  have h3 := card_union_le L B
  have h4 : B.card≤k := by simpa [B] using hk
  change n-2-k≤L.card
  omega

theorem degree_two_squared_floor {n k : Nat} (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3) (h2 : DiameterTwo G)
    (r a b : Fin n) (hab : a≠b) (row : ∀ z, G.Adj r z ↔ z=a ∨ z=b)
    (ka : G.degree a≤k) (kb : G.degree b≤k) :
    n-1+(n-2-k)^2≤G.edgeFinset.card := by
  classical
  have hb := missing_side_large G r a b ((row b).mpr (Or.inr rfl)) kb
  have ha := missing_side_large G r b a ((row a).mpr (Or.inl rfl)) ka
  have eq : ({r,b,a} : Finset (Fin n))={r,a,b} := by ext z; simp [or_comm,or_left_comm]
  rw [eq] at ha
  have h := Nat.mul_le_mul hb ha
  have edge := degree_two_link_edge_floor G ht h2 r a b hab row
  dsimp only at edge
  rw [pow_two]
  omega

#print axioms degree_two_squared_floor
end Erdos151.Order67.LinkBounds