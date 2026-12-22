import Order67ResidualRootTriplePhysical

/-! Reassemble a rooted crossing model as a labeled simple graph. -/
namespace Erdos151.Order67

open Finset SimpleGraph

abbrev ResidualRootLabel (s d : Nat) := Option (Fin d ⊕ Fin s)

def residualRootGraphAdj {s d : Nat} (outside neighbors : Array Nat) (masks : Nat → Nat) :
    ResidualRootLabel s d → ResidualRootLabel s d → Prop
  | none, some (.inl _) | some (.inl _), none => True
  | some (.inl i), some (.inl j) => (atlasGraphOfRows neighbors).Adj i j
  | some (.inr i), some (.inr j) => (atlasGraphOfRows outside)ᶜ.Adj i j
  | some (.inl i), some (.inr j) | some (.inr j), some (.inl i) =>
      (masks i.val).testBit j.val = true
  | _, _ => False

def residualRootGraph (s d : Nat) (outside neighbors : Array Nat) (masks : Nat → Nat) :
    SimpleGraph (ResidualRootLabel s d) where
  Adj := residualRootGraphAdj outside neighbors masks
  symm := by
    refine ⟨?_⟩
    intro a b
    cases a with
    | none => cases b with
      | none => exact id
      | some t => cases t <;> exact id
    | some t => cases b with
      | none => cases t <;> exact id
      | some u => cases t with
        | inl i => cases u with
          | inl j => exact (atlasGraphOfRows neighbors).adj_symm
          | inr j => exact id
        | inr i => cases u with
          | inl j => exact id
          | inr j => exact (atlasGraphOfRows outside)ᶜ.adj_symm
  loopless := by
    refine ⟨?_⟩
    intro a
    cases a with
    | none => exact id
    | some t => cases t with
      | inl i => exact (atlasGraphOfRows neighbors).irrefl
      | inr i => exact (atlasGraphOfRows outside)ᶜ.irrefl

instance residualRootGraphDecidableAdj (s d : Nat) (outside neighbors : Array Nat) (masks : Nat → Nat) :
    DecidableRel (residualRootGraph s d outside neighbors masks).Adj := by
  intro a b
  cases a with
  | none => cases b with
    | none => exact inferInstanceAs (Decidable False)
    | some u => cases u with
      | inl i => exact inferInstanceAs (Decidable True)
      | inr j => exact inferInstanceAs (Decidable False)
  | some t => cases b with
    | none => cases t with
      | inl i => exact inferInstanceAs (Decidable True)
      | inr j => exact inferInstanceAs (Decidable False)
    | some u => cases t with
      | inl i => cases u with
        | inl j => exact inferInstanceAs (Decidable ((atlasGraphOfRows neighbors).Adj i j))
        | inr j => exact inferInstanceAs (Decidable ((masks i.val).testBit j.val = true))
      | inr i => cases u with
        | inl j => exact inferInstanceAs (Decidable ((masks j.val).testBit i.val = true))
        | inr j => exact inferInstanceAs (Decidable ((atlasGraphOfRows outside)ᶜ.Adj i j))

private def residualRootLabelMap {n s d : Nat} (v : Fin n) (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n) :
    ResidualRootLabel s d → Fin n
  | none => v
  | some (.inl i) => eN i
  | some (.inr j) => eS j

open Classical in
/-- A physical cut and its labeled reconstruction have the same adjacency. -/
noncomputable def residual_root_graph_iso {n s d : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (outside neighbors : Array Nat) (eS : Fin s ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hS : univ.map eS = Gᶜ.neighborFinset v) (hN : univ.map eN = G.neighborFinset v)
    (hOut : ∀ a b, G.Adj (eS a) (eS b) ↔ (atlasGraphOfRows outside)ᶜ.Adj a b)
    (hIn : ∀ a b, G.Adj (eN a) (eN b) ↔ (atlasGraphOfRows neighbors).Adj a b) :
    residualRootGraph s d outside neighbors
      (fun i => rootMaskCode (residualRootLabeledSelection G eS eN i)) ≃g G := by
  have hNear (i : Fin d) : G.Adj v (eN i) := by
    apply (G.mem_neighborFinset _ _).mp
    rw [← hN]
    exact mem_map.mpr ⟨i, mem_univ _, rfl⟩
  have hFar (j : Fin s) : v ≠ eS j ∧ ¬ G.Adj v (eS j) := by
    apply (G.compl_adj _ _).mp
    apply (Gᶜ.mem_neighborFinset _ _).mp
    rw [← hS]
    exact mem_map.mpr ⟨j, mem_univ _, rfl⟩
  have hNearNe (i : Fin d) : v ≠ eN i := (hNear i).ne
  let f := residualRootLabelMap v eS eN
  have hBij : Function.Bijective f := by
    constructor
    · intro a b h
      cases a with
      | none => cases b with
        | none => rfl
        | some t => cases t with
          | inl i => exact False.elim (hNearNe i h)
          | inr j => exact False.elim ((hFar j).1 h)
      | some t => cases b with
        | none => cases t with
          | inl i => exact False.elim (hNearNe i h.symm)
          | inr j => exact False.elim ((hFar j).1 h.symm)
        | some u => cases t with
          | inl i => cases u with
            | inl j => exact congrArg (fun k => some (Sum.inl k)) (eN.injective h)
            | inr j => exact False.elim (residual_root_labeled_side_separation hS hN i j h.symm)
          | inr j => cases u with
            | inl i => exact False.elim (residual_root_labeled_side_separation hS hN i j h)
            | inr k => exact congrArg (fun u => some (Sum.inr u)) (eS.injective h)
    · intro x
      by_cases hRoot : x = v
      · exact ⟨none, hRoot.symm⟩
      by_cases he : G.Adj v x
      · have hx : x ∈ univ.map eN := by
          rw [hN]
          exact (G.mem_neighborFinset _ _).mpr he
        obtain ⟨i, _, hi⟩ := mem_map.mp hx
        exact ⟨some (.inl i), hi⟩
      · have hx : x ∈ univ.map eS := by
          rw [hS]
          exact (Gᶜ.mem_neighborFinset _ _).mpr ((G.compl_adj _ _).mpr ⟨Ne.symm hRoot, he⟩)
        obtain ⟨j, _, hj⟩ := mem_map.mp hx
        exact ⟨some (.inr j), hj⟩
  refine ⟨Equiv.ofBijective f hBij, ?_⟩
  intro a b
  change G.Adj (f a) (f b) ↔ residualRootGraphAdj outside neighbors
    (fun i => rootMaskCode (residualRootLabeledSelection G eS eN i)) a b
  cases a with
  | none => cases b with
    | none => exact iff_false_intro (G.irrefl)
    | some t => cases t with
      | inl i => exact iff_true_intro (hNear i)
      | inr j => exact iff_false_intro (hFar j).2
  | some t => cases b with
    | none => cases t with
      | inl i => exact iff_true_intro (hNear i).symm
      | inr j => exact iff_false_intro fun h => (hFar j).2 h.symm
    | some u => cases t with
      | inl i => cases u with
        | inl j => exact hIn i j
        | inr j => exact (residual_root_labeled_cross_bit eS eN i j).symm
      | inr j => cases u with
        | inl i => exact (G.adj_comm (eS j) (eN i)).trans (residual_root_labeled_cross_bit eS eN i j).symm
        | inr k => exact hOut j k

theorem residual_root_graph_masks_eq {s d : Nat} (outside neighbors : Array Nat) {masks other : Nat → Nat}
    (h : ∀ i < d, masks i = other i) :
    residualRootGraph s d outside neighbors masks = residualRootGraph s d outside neighbors other := by
  ext a b
  cases a with
  | none => cases b with
    | none => rfl
    | some b => cases b <;> rfl
  | some a => cases b with
    | none => cases a <;> rfl
    | some b => cases a with
      | inl i => cases b with
        | inl j => rfl
        | inr j =>
          change (masks i.val).testBit j.val = true ↔ (other i.val).testBit j.val = true
          rw [h i.val i.isLt]
      | inr j => cases b with
        | inl i =>
          change (masks i.val).testBit j.val = true ↔ (other i.val).testBit j.val = true
          rw [h i.val i.isLt]
        | inr k => rfl

end Erdos151.Order67
