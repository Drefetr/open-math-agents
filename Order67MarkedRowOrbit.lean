import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Lex
import Order67SupportMembershipReplay

/-! Width-preserving relabeling of the five marked high rows. -/

namespace Erdos151.Order67

open scoped BigOperators

abbrev FiveMarkedRows := Fin 5 → Finset (Fin 5)

/-- The numeric row mask used by `support_patterns`. -/
def markedRowMask (row : Finset (Fin 5)) : ℕ :=
  ∑ j ∈ row, 2 ^ j.val

private theorem toNat_ofFn_bits (n : ℕ) (bits : Fin n → Bool) :
    (BitVec.ofBoolListLE (List.ofFn bits)).toNat =
      ∑ i : Fin n, 2 ^ i.val * (bits i).toNat := by
  induction n with
  | zero =>
      rw [congrArg (fun bs : List Bool => (BitVec.ofBoolListLE bs).toNat)
        (List.ofFn_zero (f := bits))]
      simp [BitVec.ofBoolListLE]
  | succ n ih =>
      rw [congrArg (fun bs : List Bool => (BitVec.ofBoolListLE bs).toNat)
        (List.ofFn_succ (f := bits))]
      change (BitVec.concat (BitVec.ofBoolListLE (List.ofFn fun i => bits i.succ)) (bits 0)).toNat = _
      rw [BitVec.toNat_concat, ih]
      simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
      rw [Finset.sum_mul, Nat.add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ac_rfl

/-- The numeric row mask and the previously verified bit representation agree. -/
theorem markedRowMask_eq_fiveMembershipMask (row : Finset (Fin 5)) :
    markedRowMask row = (fiveMembershipMask fun i => decide (i ∈ row)).val := by
  symm
  change (BitVec.ofBoolListLE (List.ofFn fun i => decide (i ∈ row))).toNat = markedRowMask row
  have filter_row : Finset.univ.filter (fun i => i ∈ row) = row := by ext i; simp
  calc
    _ = ∑ i : Fin 5, 2 ^ i.val * (decide (i ∈ row)).toNat := toNat_ofFn_bits _ _
    _ = ∑ i : Fin 5, if i ∈ row then 2 ^ i.val else 0 :=
      Finset.sum_congr rfl fun i _ => by by_cases hi : i ∈ row <;> simp [hi]
    _ = markedRowMask row := by rw [← Finset.sum_filter, filter_row]; rfl

/-- Row masks in increasing mark order. The list order is lexicographic. -/
def markedRowMasks (rows : FiveMarkedRows) : List ℕ :=
  List.ofFn fun i => markedRowMask (rows i)

def PreservesMarkedWidths (width : Fin 5 → ℕ) (p : Equiv.Perm (Fin 5)) : Prop :=
  ∀ i, width (p i) = width i

/-- Rename the row position and every mark inside it by the same permutation. -/
def relabelMarkedRows (p : Equiv.Perm (Fin 5)) (rows : FiveMarkedRows) : FiveMarkedRows :=
  fun i => (rows (p.symm i)).map p.toEmbedding

@[simp] theorem mem_relabelMarkedRows_apply (p : Equiv.Perm (Fin 5)) (rows : FiveMarkedRows)
    (i j : Fin 5) : p j ∈ relabelMarkedRows p rows (p i) ↔ j ∈ rows i := by
  simp [relabelMarkedRows]

@[simp] theorem card_relabelMarkedRows_apply (p : Equiv.Perm (Fin 5)) (rows : FiveMarkedRows)
    (i : Fin 5) : (relabelMarkedRows p rows (p i)).card = (rows i).card := by
  simp [relabelMarkedRows]

theorem relabelMarkedRows_comp (p q : Equiv.Perm (Fin 5)) (rows : FiveMarkedRows) :
    relabelMarkedRows q (relabelMarkedRows p rows) = relabelMarkedRows (p.trans q) rows := by
  funext i
  simp [relabelMarkedRows, Equiv.trans_toEmbedding, Finset.map_map]

/-- The relabeled row remains among the combinations used for that position. -/
theorem relabelMarkedRows_mem_options (rows : FiveMarkedRows) (width : Fin 5 → ℕ)
    (proper : ∀ i, i ∉ rows i ∧ (rows i).card = width i)
    (p : Equiv.Perm (Fin 5)) (preserves : PreservesMarkedWidths width p) (i : Fin 5) :
    relabelMarkedRows p rows i ∈ (Finset.univ.erase i).powersetCard (width i) := by
  obtain ⟨j, rfl⟩ := p.surjective i
  apply Finset.mem_powersetCard.mpr
  refine ⟨?_, (card_relabelMarkedRows_apply p rows j).trans ((proper j).2.trans (preserves j).symm)⟩
  intro k hk
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ k⟩
  rintro rfl
  exact (proper j).1 ((mem_relabelMarkedRows_apply p rows j j).mp hk)

/-- A width-preserving renaming produces admissible rows whose mask list is least
in their orbit. It passes the smaller-renaming test from the representative itself. -/
theorem exists_canonical_marked_rows (rows : FiveMarkedRows) (width : Fin 5 → ℕ)
    (proper : ∀ i, i ∉ rows i ∧ (rows i).card = width i) :
    ∃ p : Equiv.Perm (Fin 5),
      PreservesMarkedWidths width p ∧
      (∀ i, relabelMarkedRows p rows i ∈ (Finset.univ.erase i).powersetCard (width i)) ∧
      (∀ q, PreservesMarkedWidths width q →
        markedRowMasks (relabelMarkedRows p rows) ≤ markedRowMasks (relabelMarkedRows q rows)) ∧
      (∀ q, PreservesMarkedWidths width q →
        ¬ markedRowMasks (relabelMarkedRows q (relabelMarkedRows p rows)) <
          markedRowMasks (relabelMarkedRows p rows)) := by
  classical
  let perms := (Finset.univ : Finset (Equiv.Perm (Fin 5))).filter (PreservesMarkedWidths width)
  let value := fun p => markedRowMasks (relabelMarkedRows p rows)
  let orbit := perms.image value
  have allowed (q : Equiv.Perm (Fin 5)) (hq : PreservesMarkedWidths width q) : q ∈ perms :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
  have inOrbit (q : Equiv.Perm (Fin 5)) (hq : PreservesMarkedWidths width q) : value q ∈ orbit :=
    Finset.mem_image.mpr ⟨q, allowed q hq, rfl⟩
  have nonempty : orbit.Nonempty :=
    ⟨value (Equiv.refl _), inOrbit (Equiv.refl _) (fun _ => rfl)⟩
  obtain ⟨p, hp, leastValue⟩ := Finset.mem_image.mp (Finset.min'_mem orbit nonempty)
  have preserves : PreservesMarkedWidths width p := (Finset.mem_filter.mp hp).2
  have least (q : Equiv.Perm (Fin 5)) (hq : PreservesMarkedWidths width q) :
      value p ≤ value q := leastValue ▸ Finset.min'_le orbit _ (inOrbit q hq)
  refine ⟨p, preserves, relabelMarkedRows_mem_options rows width proper p preserves, least, ?_⟩
  intro q hq
  rw [relabelMarkedRows_comp]
  exact not_lt_of_ge (least (p.trans q) (fun i => (hq (p i)).trans (preserves i)))

end Erdos151.Order67
