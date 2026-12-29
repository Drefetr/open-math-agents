import Threshold

/-! Interfaces between the extremal input argument and the merge. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons)
open Erdos151.RamseyRelative.Four

variable {α : Type} {k p n : Nat}

def indices (k : Nat) : Enumeration (Fin k) :=
  ⟨List.finRange k, List.nodup_finRange k, List.mem_finRange⟩

theorem card_labels (d : Enumeration α) : d.card allV = d.labels.length := by
  unfold Enumeration.card
  induction d.labels with
  | nil => rfl
  | cons a l ih => simp [allV] at ih ⊢; omega

theorem card_indices (k : Nat) : (indices k).card allV = k := by
  rw [card_labels]
  exact List.length_finRange

/-- Enumerate k distinct elements of a predicate, including k = 0. -/
theorem index_set {d : Enumeration α} {S : α → Prop} (le : k ≤ d.card S) :
    ∃ x : Fin k → α, Function.Injective x ∧ ∀ i, S (x i) := by
  let t := select d S
  have bound : k ≤ t.labels.length := by
    rw [← card_labels, select_card]
    exact le
  have lt (i : Fin k) : i.val < t.labels.length := Nat.lt_of_lt_of_le i.isLt bound
  let f := fun i : Fin k => t.labels[i.val]'(lt i)
  refine ⟨fun i => (f i).val, ?_, fun i => (f i).property⟩
  intro i j eq
  have same : f i = f j := Subtype.ext eq
  have pairwise := List.pairwise_iff_getElem.mp t.nodup
  rcases Nat.lt_trichotomy i.val j.val with h|h|h
  · exact (pairwise _ _ (lt i) (lt j) h same).elim
  · exact Fin.ext h
  · exact (pairwise _ _ (lt j) (lt i) h same.symm).elim

/-- An exposed edge of a cap-p graph of order n with k independent
anchors on the exterior, all clear of both endpoint rows. -/
structure Block (p n k : Nat) where
  V : Type
  d : Enumeration V
  K : V → V → Prop
  U : Bool → V → Prop
  good : Good (d.sum ends) p (graph K pair U)
  size : (d.sum ends).card allV = n
  x : Fin k → V
  inj : Function.Injective x
  ind : ∀ i j, ¬ K (x i) (x j)
  free : ∀ i b, ¬ U b (x i)

/-- The second block carries the two witnesses of Four.four_more. -/
structure Witness (B : Block p n k) where
  z : B.V
  w : B.V
  hz : ∃ i, B.U i z
  hw : ∃ i, B.U i w
  sep : Apart (outer B.K B.U z) (outer B.K B.U w)

theorem block_order (B : Block p n k) : B.d.card allV + 2 = n := by
  have eq := B.size
  rw [Enumeration.card_sum] at eq
  change B.d.card allV + ends.card allV = n at eq
  rw [card_labels ends] at eq
  exact eq

/-- The complete bipartite graph works also at the two small positive caps. -/
theorem double_lower (p : Nat) : 2*p ≤ M p := by
  let t := indices p
  let O := fun (_ _ : Fin p) => False
  let R := fun (_ _ : Fin p) => True
  have host : Host O := ⟨fun _ _ h => h, fun _ h => h⟩
  have tf : TriangleFreeOn O allV := fun _ _ _ _ _ _ h => h.elim
  have good : Good (t.sum t) p (graph O O R) := by
    refine ⟨graph_host host host, triangle_iff.mpr ⟨tf, tf,
      fun _ _ _ _ _ h => h, fun _ _ h => h.elim⟩, cap_iff.mpr ?_⟩
    intro S I _ _ avoid
    have ub (T : Fin p → Prop) : t.card T ≤ p :=
      Nat.le_trans (t.mono T allV (fun _ _ => trivial)) (Nat.le_of_eq (card_indices p))
    by_cases hit : ∃ i, S i
    · obtain ⟨i, si⟩ := hit
      have zero := t.mono I (fun _ => False) (fun x ix => avoid i si x ix trivial)
      rw [card_empty] at zero
      have := ub S
      omega
    · have zero := t.mono S (fun _ => False) (fun i si => hit ⟨i, si⟩)
      rw [card_empty] at zero
      have := ub I
      omega
  refine realized_iff.mp ⟨_, _, _, good, ?_⟩
  rw [Enumeration.card_sum]
  change (indices p).card allV + (indices p).card allV = 2*p
  rw [card_indices]
  omega

end Erdos151.RamseyRelative.Gap
