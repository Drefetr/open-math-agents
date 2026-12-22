import order67_lean.master.Wide37Mass
import order67_lean.master.Wide39Geometry

/-! Delete the closed neighbourhood of a pure high. Measure the
surviving vertices that carried marks in the original graph.
The mixed high neighbours are counted separately from the lows. -/
namespace Erdos151.Order67.Master.Wide39
open Reduction Exterior41 LowerPrices Lower33
open Wide36 (core mixed support_core positive)
open Small35 (low weight lows low_eq)
open scoped Classical
noncomputable section
variable {G F : Host} {x : V} {ia m : Nat} {z : Int}

open Wide37 (stay hits debit)
open private Wide37.remove Wide37.spoke from order67_lean.master.Wide37Mass

theorem stay_size (f : Facts G) (done : Complete G) (d : Data G m z)
    (p : degree G x = Reduction.bareDegree G x) :
    count (stay G x) + low G x + hits G x = 28 + m := by
  rw [Nat.add_assoc,low_eq,← d.countC]
  have eq : into (Trim.bare G) (lows G) x + hits G x = into (Trim.bare G) (core G) x := by
    refine Nat.le_antisymm (count_disjoint_le
      (fun i a => ⟨positive f.free f.cap done i a.1,a.2⟩) (fun _ a => ⟨a.1.2,a.2⟩)
      (fun _ a b => a.1 b.1.1)) (count_cover_le ?_)
    intro y h
    by_cases u : high G y
    · exact .inr ⟨⟨u,h.1⟩,h.2⟩
    exact .inl ⟨u,h.2⟩
  rw [eq]
  refine Nat.le_antisymm (count_disjoint_le (fun _ a => a.1) (fun _ a => a.1)
    (fun _ a b => a.2.2.2 b.2.1)) (count_cover_le ?_)
  intro y hy
  by_cases e : G.adj x y
  · exact .inr ⟨hy,Wide37.spoke p e⟩
  have off : ¬ core G x := fun u => u p
  exact .inl ⟨hy,trivial,fun a => off (a ▸ hy),e⟩

theorem core_mass (f : Facts G) (done : Complete G) (a : Data G m z)
    (p : degree G x = Reduction.bareDegree G x) :
    2 * mass (Trim.bare G) (stay G x) (highExterior G x) +
      mass (marked G) (stay G x) (highExterior G x) ≤
      504-z+21*(m:Int) - 2 * neighbours (Selection.bareNet G) (debit G) x := by
  have b := Wide37.remove p (F := Trim.bare G) (fun _ _ e => e.1)
  have q := Wide37.remove p (marked_sub G)
  have price : 2 * Exterior41.total (fun y => keep (core G y) (degree (Trim.bare G) y : Int)) +
      Exterior41.total (fun y => keep (core G y) (degree (marked G) y : Int)) ≤
      504-z+21*(m:Int) := by
    apply Int.le_trans _ a.light
    rw [← total_mul,← total_add]
    apply Exterior41.total_le
    intro y
    have := degree_split G y
    change 2 * keep _ (Reduction.bareDegree G y : Int) + _ ≤ _
    unfold Small35.weight keep
    split <;> omega
  have bill : 2 * neighbours (Selection.bareNet G) (debit G) x ≤
      2 * neighbours G (fun y => (into (Trim.bare G) (core G) y : Int) +
        keep (core G y) (degree (Trim.bare G) y : Int)) x +
      neighbours G (fun y => (into (marked G) (core G) y : Int) +
        keep (core G y) (degree (marked G) y : Int)) x := by
    rw [pure_neighbours p,← neighbours_mul,← neighbours_mul,← neighbours_add]
    apply Exterior41.total_le
    intro y
    have z : into (marked G) (core G) y = degree (marked G) y := by
      refine Nat.le_antisymm (count_mono fun _ h => h.2) (count_mono ?_)
      intro i h
      exact ⟨(support_core G i).mpr ⟨y,(marked G).symm h⟩,h⟩
    have le : low G y ≤ into (Trim.bare G) (core G) y := by
      rw [low_eq]
      exact count_mono fun i t => ⟨positive f.free f.cap done i t.1,t.2⟩
    have := degree_split G y
    change keep _ _ ≤ keep _ (2*(_ + keep _ (Reduction.bareDegree G y:Int)) + _)
    rw [z]
    by_cases e : degree G y = Reduction.bareDegree G y <;>
      simp only [debit,core,keep,e,if_false,if_true] <;>
      split <;> omega
  omega

end
end Erdos151.Order67.Master.Wide39
