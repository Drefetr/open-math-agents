import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-! Relabeling the outside graph and the old neighbors of a rooted graph. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- The root is `none`; the two summands distinguish its old neighbors
from the vertices outside its closed neighborhood. -/
abbrev RootMaskVertex (Old Outside : Type*) := Option (Old ⊕ Outside)

private def rootMaskAdj {Old Outside : Type*} (B : SimpleGraph Outside)
    (rows : Old → Finset Outside) : RootMaskVertex Old Outside → RootMaskVertex Old Outside → Prop
  | none, some (.inl _) | some (.inl _), none => True
  | some (.inl i), some (.inr j) | some (.inr j), some (.inl i) => j ∈ rows i
  | some (.inr i), some (.inr j) => B.Adj i j
  | _, _ => False

/-- Insert independent old neighbors with the given outside masks, and
attach the root to exactly those neighbors. -/
def rootMaskGraph {Old Outside : Type*} (B : SimpleGraph Outside)
    (rows : Old → Finset Outside) : SimpleGraph (RootMaskVertex Old Outside) where
  Adj := rootMaskAdj B rows
  symm := ⟨by
    rintro (_ | (_ | _)) (_ | (_ | _)) h <;> try exact h
    exact B.adj_symm h⟩
  loopless := ⟨by
    rintro (_ | (_ | _)) <;> first | exact id | exact B.irrefl⟩

instance {Old Outside : Type*} [DecidableEq Outside] (B : SimpleGraph Outside)
    [DecidableRel B.Adj] (rows : Old → Finset Outside) :
    DecidableRel (rootMaskGraph B rows).Adj := fun x y => by
  change Decidable (rootMaskAdj B rows x y)
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> unfold rootMaskAdj <;> infer_instance

private theorem mem_mapped_mask {Outside Outside' : Type*} (e : Outside ≃ Outside')
    (row : Finset Outside) (j : Outside) : e j ∈ row.map e.toEmbedding ↔ j ∈ row := by
  constructor
  · intro h
    obtain ⟨k, hk, hkj⟩ := mem_map.mp h
    exact e.injective hkj ▸ hk
  · intro h
    exact mem_map.mpr ⟨j, h, rfl⟩

/-- A row match along one outside isomorphism and one old permutation
already determines an isomorphism of the full rooted graphs. -/
def rootMaskGraphIso {Old Outside Outside' : Type*} {B : SimpleGraph Outside}
    {B' : SimpleGraph Outside'} {rows : Old → Finset Outside} {rows' : Old → Finset Outside'}
    (e : B ≃g B') (p : Equiv.Perm Old)
    (hRows : ∀ i, (rows i).map e.toEquiv.toEmbedding = rows' (p i)) :
    rootMaskGraph B rows ≃g rootMaskGraph B' rows' where
  toEquiv := Equiv.optionCongr (Equiv.sumCongr p e.toEquiv)
  map_rel_iff' := by
    have hMem (i : Old) (j : Outside) : e j ∈ rows' (p i) ↔ j ∈ rows i := by
      rw [← hRows i]
      exact mem_mapped_mask e.toEquiv (rows i) j
    rintro (_ | (_ | _)) (_ | (_ | _)) <;>
      first | rfl | apply hMem | apply e.map_rel_iff

@[simp] theorem rootMaskGraphIso_root {Old Outside Outside' : Type*}
    {B : SimpleGraph Outside} {B' : SimpleGraph Outside'} {rows : Old → Finset Outside}
    {rows' : Old → Finset Outside'} (e : B ≃g B') (p : Equiv.Perm Old)
    (hRows : ∀ i, (rows i).map e.toEquiv.toEmbedding = rows' (p i)) :
    rootMaskGraphIso e p hRows none = none := rfl

/-- The census numbering, with the old coordinates first, then the
outside coordinates, and the root last. -/
def rootMaskLabelEquiv (old outside : Nat) :
    Fin (old + outside + 1) ≃ RootMaskVertex (Fin old) (Fin outside) :=
  finSuccEquivLast.trans (Equiv.optionCongr finSumFinEquiv.symm)

@[simp] theorem rootMaskLabelEquiv_old {old outside : Nat} (i : Fin old) :
    rootMaskLabelEquiv old outside ((Fin.castAdd outside i).castSucc) = some (.inl i) := by
  simp [rootMaskLabelEquiv, Equiv.optionCongr]

@[simp] theorem rootMaskLabelEquiv_outside {old outside : Nat} (j : Fin outside) :
    rootMaskLabelEquiv old outside ((Fin.natAdd old j).castSucc) = some (.inr j) := by
  unfold rootMaskLabelEquiv
  rw [Equiv.trans_apply, finSuccEquivLast_castSucc]
  simp [Equiv.optionCongr]

@[simp] theorem rootMaskLabelEquiv_root (old outside : Nat) :
    rootMaskLabelEquiv old outside (Fin.last (old + outside)) = none := by
  simp [rootMaskLabelEquiv, Equiv.optionCongr]

/-- The graph reconstructed in numeric census coordinates. -/
def rootMaskFinGraph {old outside : Nat} (B : SimpleGraph (Fin outside))
    (rows : Fin old → Finset (Fin outside)) : SimpleGraph (Fin (old + outside + 1)) :=
  (rootMaskGraph B rows).comap (rootMaskLabelEquiv old outside)

instance {old outside : Nat} (B : SimpleGraph (Fin outside)) [DecidableRel B.Adj]
    (rows : Fin old → Finset (Fin outside)) : DecidableRel (rootMaskFinGraph B rows).Adj :=
  fun x y => inferInstanceAs (Decidable ((rootMaskGraph B rows).Adj
    (rootMaskLabelEquiv old outside x) (rootMaskLabelEquiv old outside y)))

@[simp] theorem rootMaskFinGraph_adj_old_outside {old outside : Nat}
    (B : SimpleGraph (Fin outside)) (rows : Fin old → Finset (Fin outside))
    (i : Fin old) (j : Fin outside) :
    (rootMaskFinGraph B rows).Adj (Fin.castAdd outside i).castSucc (Fin.natAdd old j).castSucc ↔
      j ∈ rows i := by
  simp only [rootMaskFinGraph, SimpleGraph.comap_adj, rootMaskLabelEquiv_old,
    rootMaskLabelEquiv_outside]
  rfl

/-- Finite-coordinate version of the single-blocker isomorphism witness. -/
def rootMaskFinGraphIso {old outside : Nat} {B B' : SimpleGraph (Fin outside)}
    {rows rows' : Fin old → Finset (Fin outside)} (e : B ≃g B')
    (p : Equiv.Perm (Fin old))
    (hRows : ∀ i, (rows i).map e.toEquiv.toEmbedding = rows' (p i)) :
    rootMaskFinGraph B rows ≃g rootMaskFinGraph B' rows' :=
  ((SimpleGraph.Iso.comap (rootMaskLabelEquiv old outside) _).trans
    (rootMaskGraphIso e p hRows)).trans
      (SimpleGraph.Iso.comap (rootMaskLabelEquiv old outside) _).symm

@[simp] theorem rootMaskFinGraphIso_root {old outside : Nat}
    {B B' : SimpleGraph (Fin outside)} {rows rows' : Fin old → Finset (Fin outside)}
    (e : B ≃g B') (p : Equiv.Perm (Fin old))
    (hRows : ∀ i, (rows i).map e.toEquiv.toEmbedding = rows' (p i)) :
    rootMaskFinGraphIso e p hRows (Fin.last (old + outside)) = Fin.last (old + outside) := by
  change (rootMaskLabelEquiv old outside).symm
    (rootMaskGraphIso e p hRows (rootMaskLabelEquiv old outside (Fin.last (old + outside)))) = _
  simp [← Equiv.apply_eq_iff_eq (rootMaskLabelEquiv old outside)]

/-- If the input does not represent this orbit, the proposed image has
at least one different cross-edge bit. Thus the image's exclusion clause
holds independently of any other outside or old permutations. -/
theorem root_mask_blocker_has_mismatch {old outside : Nat} {B B' : SimpleGraph (Fin outside)}
    {rows rows' : Fin old → Finset (Fin outside)} (e : B ≃g B')
    (p : Equiv.Perm (Fin old))
    (hNotIso : ¬ Nonempty (rootMaskFinGraph B rows ≃g rootMaskFinGraph B' rows')) :
    ∃ i j, ¬ (e j ∈ rows' (p i) ↔ j ∈ rows i) := by
  classical
  by_contra! hSame
  apply hNotIso
  refine ⟨rootMaskFinGraphIso e p fun i => ?_⟩
  ext j
  obtain ⟨k, rfl⟩ := e.toEquiv.surjective j
  exact (mem_mapped_mask e.toEquiv (rows i) k).trans (hSame i k).symm

/-- Little-endian numeric mask of a row, as used by the variable ordering
of the coverage formula. -/
def rootMaskCode {outside : Nat} (row : Finset (Fin outside)) : Nat :=
  (BitVec.ofBoolListLE (List.ofFn fun j : Fin outside => decide (j ∈ row))).toNat

@[simp] theorem rootMaskCode_testBit {outside : Nat} (row : Finset (Fin outside))
    (j : Fin outside) : (rootMaskCode row).testBit j.val = decide (j ∈ row) := by
  rw [rootMaskCode, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  simp [j.isLt]

theorem rootMaskCode_injective {outside : Nat} :
    Function.Injective (rootMaskCode (outside := outside)) := by
  intro row row' h
  ext j
  have hBit := congrArg (fun k : Nat => k.testBit j.val) h
  simpa only [rootMaskCode_testBit, decide_eq_decide] using hBit

/-- An outside isomorphism followed by sorting the numeric masks gives
a valid sorted relabeling. Repeated rows are allowed. -/
theorem root_mask_exists_sorted_rows {old outside : Nat} {B B' : SimpleGraph (Fin outside)}
    (e : B ≃g B') (rows : Fin old → Finset (Fin outside)) :
    ∃ (rows' : Fin old → Finset (Fin outside)) (p : Equiv.Perm (Fin old)),
      (∀ i, (rows i).map e.toEquiv.toEmbedding = rows' (p i)) ∧
      Monotone (rootMaskCode ∘ rows') := by
  let moved := fun i => (rows i).map e.toEquiv.toEmbedding
  let sort := Tuple.sort (rootMaskCode ∘ moved)
  refine ⟨moved ∘ sort, sort.symm, ?_, ?_⟩
  · intro i
    simp [moved]
  · change Monotone ((rootMaskCode ∘ moved) ∘ sort)
    exact Tuple.monotone_sort (rootMaskCode ∘ moved)

end Erdos151.Order67
