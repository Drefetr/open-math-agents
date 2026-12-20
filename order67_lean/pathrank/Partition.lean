import order67_lean.pathrank.Pivot
import order67_lean.pathrank.Restoration

/-! A useful precondition for the pivot placement search. In a graph
partitioned into two triangle-free sets, any triangle-free prescription
can be satisfied at once. Make the prescribed crossings blue along
with all internal edges. -/
namespace Erdos151.Order67.PathRank
open Reduction Exterior41
open scoped Classical

variable {H Q : Host} {X S : Set67} {v x y z w : V}

theorem blue_partition (tf : NoTriangle H X) (a : NoTriangle H S)
    (b : NoTriangle H (complement S)) : Blue H X := by
  let c : Paint := fun i j => decide ((S i ↔ S j) ∨ (X i ∧ X j))
  refine ⟨c,⟨?_,?_⟩,fun i j hi hj _ => decide_eq_true (Or.inr ⟨hi,hj⟩)⟩
  · intro i j
    exact decide_eq_decide.mpr (or_congr Iff.comm and_comm)
  rintro i j k ij jk ki ⟨s,t⟩
  have tr : Tri H i j k := ⟨ij,jk,ki⟩
  by_cases blue : c i j = true
  · have e := of_decide_eq_true blue
    have f := of_decide_eq_true (s.symm.trans blue)
    have g := of_decide_eq_true (t.symm.trans (s.symm.trans blue))
    have mixed : ¬ ((S i ↔ S j) ∧ (S j ↔ S k)) := by
      rintro ⟨p,q⟩
      by_cases h : S i
      · exact a i j k h (p.mp h) (q.mp (p.mp h)) tr
      · exact b i j k h (mt p.mpr h) (mt (p.trans q).mpr h) tr
    apply tf i j k _ _ _ tr
    all_goals grind
  have same : ¬ ((S i ↔ S j) ∨ (S j ↔ S k) ∨ (S k ↔ S i)) := by
    rintro (p|p|p)
    · exact blue (decide_eq_true (.inl p))
    · exact blue (s.trans (decide_eq_true (.inl p)))
    · exact blue ((s.trans t).trans (decide_eq_true (.inl p)))
  grind

/-- For every proposed move of residual vertices into the rows, if
the enlarged rows are triangle-free then the remaining residual must
contain a triangle. The empty move is included. -/
def ResidualTest (H : Host) (w : V) : Prop :=
  ∀ U : Set67, (∀ i, U i → residual H w i) →
    NoTriangle H (fun i => H.adj w i ∨ U i) →
    ¬ NoTriangle H (fun i => residual H w i ∧ ¬ U i)

theorem residual_test (crit : Failure.Critical H X) (w : V) : ResidualTest H w := by
  intro U _ rows rest
  apply crit.bad
  apply blue_partition crit.triangle rows
  intro i j k a b c t
  have outside {u r : V} (h : complement (fun i => H.adj w i ∨ U i) u)
      (g : complement (fun i => H.adj w i ∨ U i) r) (e : H.adj u r) :
      residual H w u ∧ ¬ U u :=
    ⟨⟨⟨r,e⟩,fun eq => g (.inl (eq ▸ e)),fun f => h (.inl f)⟩,fun f => h (.inr f)⟩
  exact rest i j k (outside a b t.1) (outside b c t.2.1) (outside c a t.2.2) t

theorem residual_triangle (crit : Failure.Critical H X) (w : V) :
    ¬ NoTriangle H (residual H w) := by
  intro small
  apply residual_test crit w (fun _ => False) (fun _ h => h.elim)
  · intro i j k a b c
    exact crit.four w i j k (a.resolve_right id) (b.resolve_right id) (c.resolve_right id)
  exact fun i j k a b c => small i j k a.1 b.1 c.1

def PivotCensus (H : Host) (x y z : V) : Prop :=
  order H ≤ 19 → ∀ w, support H w → ¬ pathSet x y z w → 8 ≤ degree H w →
    count (residual H w) ≤ 9 → (count (residual H w) = 9 → degree H w ≤ 9) →
    ¬ NoTriangle H (residual H w) → ResidualTest H w → RowPlacement H w x y z

theorem PivotCensus.test (p : PivotCensus H x y z) (crit : Failure.Critical H X) :
    NinePositionTest H x y z :=
  fun n w hw off low size lim => p n w hw off low size lim
    (residual_triangle crit w) (residual_test crit w)

#print axioms blue_partition
#print axioms residual_test
#print axioms residual_triangle
end Erdos151.Order67.PathRank
