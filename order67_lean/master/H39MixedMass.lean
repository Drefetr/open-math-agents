import order67_lean.master.Slope34
import order67_lean.master.H39MixedGeometry
import order67_lean.master.PriceRoot33

/-! Count surviving active degrees in the two comparisons after a pure deletion. -/
namespace Erdos151.Order67.Master.H39Mixed
open Reduction Exterior41 Lower33 LowerPrices
open scoped Classical
variable {top : Nat} {z : Int}
variable {G F : Host} {x : V}

def stay (G : Host) (x : V) : Set67 := fun y => active G y ∧ highExterior G x y

private theorem spoke (pure : degree G x = Reduction.bareDegree G x) {y : V}
    (h : G.adj x y) : Reduction.Bare G x y := by
  have z : degree (marked G) x = 0 := by have := degree_split G x; omega
  exact ⟨h,fun c => (Nat.ne_of_gt (WitnessCore.support_iff_degree_pos.mp
    (show support (marked G) x from ⟨y,h,c⟩))) z⟩

theorem stay_size (p : Data G z top) (off : ¬ active G x) (pure : degree G x = Reduction.bareDegree G x) :
    count (stay G x) + Selection.r G x = 28 := by
  rw [← p.size]
  refine Nat.le_antisymm (count_disjoint_le (fun _ h => h.1) (fun _ h => h.1)
    (fun _ a b => a.2.2.2 b.2.1)) (count_cover_le ?_)
  intro y hy
  by_cases h : G.adj x y
  · exact .inr ⟨hy,spoke pure h⟩
  exact .inl ⟨hy,trivial,fun e => off (e ▸ hy),h⟩

private theorem remove (off : ¬ active G x) (pure : degree G x = Reduction.bareDegree G x) (sub : Sub F G) :
    mass F (stay G x) (highExterior G x) +
      neighbours G (fun y => (into F (active G) y : Int) + keep (active G y) (degree F y : Int)) x =
    Exterior41.total (fun y => keep (active G y) (degree F y : Int)) := by
  have one : mass F (G.adj x) (active G) = mass F (stay G x) (G.adj x) := by
    rw [mass_symm F (stay G x)]
    apply total_congr
    intro y
    by_cases h : G.adj x y
    · have eq : into F (active G) y = into F (stay G x) y := by
        apply Nat.le_antisymm _ (count_mono (fun _ a => ⟨a.1.1,a.2⟩))
        apply count_mono
        intro z a
        exact ⟨⟨a.1,trivial,fun e => off (e ▸ a.1),
          fun t => (spoke pure h).2 ⟨z,G.symm t,G.symm (sub a.2)⟩⟩,a.2⟩
      rw [eq]
    · simp [keep,h]
  rw [neighbours_add,show neighbours G (fun y => (into F (active G) y : Int)) x =
    mass F (G.adj x) (active G) from rfl,one]
  unfold mass neighbours
  rw [← total_add,← total_add]
  apply total_congr
  intro y
  by_cases e : G.adj x y
  · simp [stay,highExterior,Weighted27.Ramsey.far,e,keep]
  by_cases a : active G y
  · have s : stay G x y := ⟨a,trivial,fun h => off (h ▸ a),e⟩
    have d : into F (highExterior G x) y + into F (G.adj x) y = degree F y := by
      refine Nat.le_antisymm (count_disjoint_le (fun _ h => h.2) (fun _ h => h.2)
        (fun _ i j => i.1.2.2 j.1)) (count_cover_le ?_)
      intro z h
      by_cases t : G.adj x z
      · exact .inr ⟨t,h⟩
      exact .inl ⟨⟨trivial,fun q => e (q ▸ G.symm (sub h)),t⟩,h⟩
    simp only [keep,if_pos a,if_pos s,if_neg e]
    omega
  simp [stay,keep,a]

theorem active_mass (f : Facts G) (p : Data G z top) (off : ¬ active G x) (pure : degree G x = Reduction.bareDegree G x) :
    2 * mass (Trim.bare G) (stay G x) (highExterior G x) +
      mass (marked G) (stay G x) (highExterior G x) ≤
      471 + (Selection.r G x:Int) - 2 * neighbours (Selection.bareNet G) (fun y =>
        (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x := by
  have b := remove off pure (F := Trim.bare G) (fun _ _ e => e.1)
  have m := remove off pure (marked_sub G)
  have price : 2 * Exterior41.total (fun y => keep (active G y) (degree (Trim.bare G) y : Int)) +
      Exterior41.total (fun y => keep (active G y) (degree (marked G) y : Int)) ≤ 471 := by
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
    rw [show count (active G) = 28 from p.size] at q
    have := p.marks
    have := p.pos
    omega
  have debit : 2 * neighbours (Selection.bareNet G) (fun y =>
        (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x ≤
      2 * neighbours G (fun y => (into (Trim.bare G) (active G) y : Int) +
        keep (active G y) (degree (Trim.bare G) y : Int)) x +
      neighbours G (fun y => (into (marked G) (active G) y : Int) +
        keep (active G y) (degree (marked G) y : Int)) x + (Selection.r G x:Int) := by
    rw [pure_neighbours pure]
    change _ ≤ _ + (count (fun y => active G y ∧ Reduction.Bare G x y) : Int)
    unfold neighbours
    rw [←indicator,←total_mul,←total_mul,←total_add,←total_add]
    apply Exterior41.total_le
    intro y
    have z : degree (marked G) y ≤ into (marked G) (active G) y + 1 := by
      rw [← p.s.count]
      apply count_cover_le
      intro i e
      by_cases a : active G i
      · exact .inl ⟨a,e⟩
      exact .inr ⟨(p.s.part i).mp a,y,(marked G).symm e⟩
    have := degree_split G y
    change _ ≤ 2 * keep _ ((Selection.r G y:Int) + keep _ (Reduction.bareDegree G y:Int)) + _ + _
    by_cases g : G.adj x y
    · by_cases a : active G y
      · have := WitnessCore.active_low f.free f.cap a
        simp only [keep,if_pos a,if_pos g,if_pos (show active G y ∧ Reduction.Bare G x y from
          ⟨a,spoke pure g⟩),if_neg (show ¬ 6 ≤ Reduction.bareDegree G y by omega)]
        omega
      have high : 6 ≤ Reduction.bareDegree G y := (p.s.part y).mp a
      simp only [keep,if_neg a,if_pos high,if_pos g,if_neg
        (show ¬ (active G y ∧ Reduction.Bare G x y) from fun h => a h.1)]
      omega
    simp only [keep,if_neg g]
    split <;> omega
  omega

end Erdos151.Order67.Master.H39Mixed
