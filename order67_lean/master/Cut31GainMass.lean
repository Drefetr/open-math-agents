import order67_lean.master.Cut31Mass
import order67_lean.master.Mixed34

/-! All marks incident to an exterior vertex lead back into the active
set. Count precisely the lost incidences at the unique mixed vertex. -/
namespace Erdos151.Order67.Master.Cut31
open Reduction Exterior41 LowerPrices Lower33
open scoped Classical
open private remove from order67_lean.master.Cut31Mass
variable {G : Host} {M : Int} {x q : V}

noncomputable def hits (G : Host) (x q : V) : Nat :=
  count (fun y => G.adj x y ∧ (marked G).adj q y)

theorem active_gain (f : Facts G) (p : Data M G) (stop : NoSigning G)
    (five : crossing G = 5)
    (unique : ∀ v, ¬ active G v → v ≠ q → degree G v = Reduction.bareDegree G v)
    (off : ¬ active G x) (pure : degree G x = Reduction.bareDegree G x) :
    2 * mass (Trim.bare G) (stay G x) (highExterior G x) +
      mass (marked G) (stay G x) (highExterior G x) ≤
      (806-M) + (hits G x q:Int) - neighbours (Selection.bareNet G) (fun y =>
        2*(Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then
          (degree G y:Int)-Reduction.bareDegree G y else 2*(degree G y:Int))) x := by
  have b := remove off pure (F := Trim.bare G) (fun _ _ e => e.1)
  have m := remove off pure (marked_sub G)
  have price : 2 * Exterior41.total (fun y => keep (active G y) (degree (Trim.bare G) y : Int)) +
      Exterior41.total (fun y => keep (active G y) (degree (marked G) y : Int)) ≤ (806-M) := by
    have q : 2 * Exterior41.total (fun y => keep (active G y) (degree (Trim.bare G) y : Int)) +
        2 * Exterior41.total (fun y => keep (active G y) (degree (marked G) y : Int)) ≤
        (count (active G) : Int) * 26 := by
      rw [←total_keep,←total_mul,←total_mul,←total_add]
      apply Exterior41.total_le
      intro y
      have := degree_split G y
      have := degree_le f.free f.cap y
      change 2 * keep _ (Reduction.bareDegree G y : Int) + _ ≤ _
      by_cases a : active G y
      · simp only [keep,if_pos a]
        omega
      simp [keep,a]
    rw [show count (active G) = 31 from p.size] at q
    have := p.marks
    omega
  have debit : neighbours (Selection.bareNet G) (fun y =>
        2*(Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then
          (degree G y:Int)-Reduction.bareDegree G y else 2*(degree G y:Int))) x ≤
      2 * neighbours G (fun y => (into (Trim.bare G) (active G) y : Int) +
        keep (active G y) (degree (Trim.bare G) y : Int)) x +
      neighbours G (fun y => (into (marked G) (active G) y : Int) +
        keep (active G y) (degree (marked G) y : Int)) x + (hits G x q:Int) := by
    rw [pure_neighbours pure]
    unfold neighbours hits
    rw [←indicator,←total_mul,←total_add,←total_add]
    apply Exterior41.total_le
    intro y
    have := degree_split G y
    change _ ≤ 2 * keep _ ((Selection.r G y:Int) + keep _ (Reduction.bareDegree G y:Int)) + _ + _
    by_cases g : G.adj x y
    · by_cases a : active G y
      · have := WitnessCore.active_low f.free f.cap a
        have z : degree (marked G) y ≤ into (marked G) (active G) y + 1 := by
          rw [← p.s.count]
          apply count_cover_le
          intro i e
          by_cases u : active G i
          · exact .inl ⟨u,e⟩
          exact .inr ⟨(p.s.part i).mp u,y,(marked G).symm e⟩
        simp only [keep,if_pos a,if_pos g,if_neg (show ¬ 6 ≤ Reduction.bareDegree G y by omega)]
        split
        · omega
        next absent =>
          have le : degree (marked G) y ≤ into (marked G) (active G) y := by
            apply count_mono
            intro i hi
            refine ⟨?_,hi⟩
            apply Classical.byContradiction
            intro n
            have ne : i ≠ q := fun h => absent ⟨g,h ▸ (marked G).symm hi⟩
            have := unique i n ne
            have := degree_split G i
            have pos := WitnessCore.support_iff_degree_pos.mp
              (show support (marked G) i from ⟨y,(marked G).symm hi⟩)
            omega
          omega
      have high : 6 ≤ Reduction.bareDegree G y := (p.s.part y).mp a
      have h := seven_degree f.free stop (by omega) y a
      unfold Selection.a at h
      simp only [keep,if_neg a,if_pos high,if_pos g]
      split <;> omega
    simp only [keep,if_neg g]
    split <;> omega
  omega

end Erdos151.Order67.Master.Cut31
