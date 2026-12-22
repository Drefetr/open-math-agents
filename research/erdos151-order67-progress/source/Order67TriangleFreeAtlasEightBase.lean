import Order67TriangleFreeAtlasCoverage

/-! Shared checked representation for the eight-vertex triangle-free atlas
certificate. Atlas rows are packed adjacency bitmasks; insertion witnesses
carry the forward and inverse vertex permutations and a kernel-checked graph
isomorphism. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- Decode a packed adjacency row table into a simple graph. The relation is
symmetrized and has loops removed by construction. -/
def atlasGraphOfRows {n : Nat} (rows : Array Nat) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧
    ((rows[i.val]?.getD 0).testBit j.val = true ∨
      (rows[j.val]?.getD 0).testBit i.val = true)
  symm := ⟨fun i j h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

instance {n : Nat} (rows : Array Nat) : DecidableRel (atlasGraphOfRows (n := n) rows).Adj := by
  intro i j
  change Decidable (i ≠ j ∧
    ((rows[i.val]?.getD 0).testBit j.val = true ∨
      (rows[j.val]?.getD 0).testBit i.val = true))
  infer_instance


def atlasLastAdj {n : Nat} (G : SimpleGraph (Fin n)) (M : Finset (Fin n))
    (i j : Fin (n + 1)) : Prop :=
  Fin.lastCases
    (Fin.lastCases False (fun j => j ∈ M) j)
    (fun i => Fin.lastCases (i ∈ M) (fun j => G.Adj i j) j)
    i

/-- Computable version of the insertion graph, used for finite certificate
checking. It is definitionally the same graph as `insertLastGraph`. -/
def atlasInsertGraph {n : Nat} (G : SimpleGraph (Fin n)) (M : Finset (Fin n)) :
    SimpleGraph (Fin (n + 1)) where
  Adj := atlasLastAdj G M
  symm := ⟨by
    intro i j h
    cases i using Fin.lastCases with
    | last => cases j using Fin.lastCases <;> simpa [atlasLastAdj] using h
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa [atlasLastAdj] using h
      | cast j =>
        have h' : G.Adj i j := by simpa [atlasLastAdj] using h
        simpa [atlasLastAdj] using G.adj_symm h'⟩
  loopless := ⟨by
    intro i
    cases i using Fin.lastCases with
    | last => simp [atlasLastAdj]
    | cast i => simp [atlasLastAdj, G.irrefl]⟩

instance {n : Nat} (G : SimpleGraph (Fin n)) (M : Finset (Fin n))
    [DecidableRel G.Adj] : DecidableRel (atlasInsertGraph G M).Adj := by
  intro i j
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases <;> simp [atlasInsertGraph, atlasLastAdj] <;> infer_instance
  | cast i =>
    cases j using Fin.lastCases <;> simp [atlasInsertGraph, atlasLastAdj] <;> infer_instance

def atlasInsertGraphIso {n : Nat} (G : SimpleGraph (Fin n)) (M : Finset (Fin n)) :
    atlasInsertGraph G M ≃g insertLastGraph G M where
  toEquiv := Equiv.refl _
  map_rel_iff' := by intro i j; rfl

/-- Decode an integer bitmask as a finite set of vertex labels. -/
def atlasMaskOfNat (n : Nat) (mask : Nat) : Finset (Fin n) :=
  univ.filter fun i => mask.testBit i.val = true

/-- A permutation value read from the emitted compact array data. The modulus
makes the function total before its permutation certificate is used. -/
def atlasPermAt (N : Nat) (p : Array Nat) (i : Nat) : Nat :=
  (p[i]?.getD 0) % N

/-- Build a finite equivalence from checked forward and inverse permutation
arrays. The proofs supplied by the emitter check the two compositions on all
vertices using kernel reduction. -/
def atlasArrayEquiv {N : Nat} (hN : 0 < N) (p inv : Array Nat)
    (hLeft : ∀ i : Fin N, atlasPermAt N inv (atlasPermAt N p i.val) = i.val)
    (hRight : ∀ i : Fin N, atlasPermAt N p (atlasPermAt N inv i.val) = i.val) :
    Fin N ≃ Fin N where
  toFun i := ⟨atlasPermAt N p i.val, Nat.mod_lt _ hN⟩
  invFun i := ⟨atlasPermAt N inv i.val, Nat.mod_lt _ hN⟩
  left_inv := by
    intro i
    apply Fin.ext
    exact hLeft i
  right_inv := by
    intro i
    apply Fin.ext
    exact hRight i

/-- One certified insertion from a fixed current representative to a next
representative family. -/
structure AtlasInsertionWitness {n q : Nat} (G : SimpleGraph (Fin n))
    (next : Fin q → SimpleGraph (Fin (n + 1))) where
  mask : Finset (Fin n)
  child : Fin q
  iso : atlasInsertGraph G mask ≃g next child

/-- A parent is covered when every independent last-neighbor mask occurs in
its finite witness list. -/
def AtlasParentCovered {n q : Nat} (G : SimpleGraph (Fin n))
    (next : Fin q → SimpleGraph (Fin (n + 1)))
    (witnesses : List (AtlasInsertionWitness G next)) : Prop :=
  ∀ M : Finset (Fin n), AtlasIndependentMask G M →
    ∃ w ∈ witnesses, w.mask = M

/-- Generic composition of a per-parent witness list into the insertion
cover required by `triangle_free_atlas_coverage_step`. -/
theorem atlas_insertion_cover_of_parent_witnesses {n p q : Nat}
    (current : Fin p → SimpleGraph (Fin n))
    (next : Fin q → SimpleGraph (Fin (n + 1)))
    (witnesses : (i : Fin p) → List (AtlasInsertionWitness (current i) next))
    (hCovered : ∀ i M, AtlasIndependentMask (current i) M →
      ∃ w ∈ witnesses i, w.mask = M) :
    ∀ R, R ∈ (List.finRange p).map current → ∀ M,
      AtlasIndependentMask R M →
      ∃ Q, Q ∈ (List.finRange q).map next ∧
        Nonempty (insertLastGraph R M ≃g Q) := by
  intro R hR M hM
  obtain ⟨i, hi, hEq⟩ := List.mem_map.mp hR
  subst R
  obtain ⟨w, hw, hMask⟩ := hCovered i M hM
  have hChild : next w.child ∈ (List.finRange q).map next :=
    List.mem_map.mpr ⟨w.child, List.mem_finRange w.child, rfl⟩
  refine ⟨next w.child, hChild, ?_⟩
  exact ⟨(atlasInsertGraphIso (current i) M).symm.trans
    (by simpa [hMask] using w.iso)⟩

end Erdos151.Order67
