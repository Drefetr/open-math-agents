import order67_lean.master.Spend34
import order67_lean.master.PriceRoot33

/-! Count surviving active degrees in the two comparisons after a pure deletion. -/
namespace Erdos151.Order67.Master.Spend34
open Reduction Exterior41 Lower33 LowerPrices
open scoped Classical
variable {G F : Host} {x : V}

def stay (G : Host) (x : V) : Set67 := fun y => active G y ∧ highExterior G x y

private theorem spoke (p : Exterior G) (off : ¬ active G x) {y : V}
    (h : G.adj x y) : Reduction.Bare G x y :=
  ⟨h,fun t => off (pure_no_mark p.pure (show (marked G).adj x y from ⟨h,t⟩))⟩

theorem stay_size (p : Exterior G) (off : ¬ active G x) :
    count (stay G x) + Selection.r G x = 33 := by
  rw [← p.size]
  refine Nat.le_antisymm (count_disjoint_le (fun _ h => h.1) (fun _ h => h.1)
    (fun _ a b => a.2.2.2 b.2.1)) (count_cover_le ?_)
  intro y hy
  by_cases h : G.adj x y
  · exact .inr ⟨hy,spoke p off h⟩
  exact .inl ⟨hy,trivial,fun e => off (e ▸ hy),h⟩

private theorem remove (p : Exterior G) (off : ¬ active G x) (sub : Sub F G) :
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
          fun t => (spoke p off h).2 ⟨z,G.symm t,G.symm (sub a.2)⟩⟩,a.2⟩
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

theorem active_mass (f : Facts G) (done : Complete G) (p : Exterior G) (off : ¬ active G x) :
    2 * mass (Trim.bare G) (stay G x) (highExterior G x) +
      mass (marked G) (stay G x) (highExterior G x) ≤
      594 - exc (J G) - 2 * neighbours (Selection.bareNet G) (fun y =>
        (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x := by
  have b := remove p off (F := Trim.bare G) (fun _ _ e => e.1)
  have m := remove p off (marked_sub G)
  have parity : twice (marked G) = 264 + exc (J G) := by
    unfold exc
    rw [orderJ f.free,p.exactMarks,p.size]
    omega
  have price : 2 * Exterior41.total (fun y => keep (active G y) (degree (Trim.bare G) y : Int)) +
      Exterior41.total (fun y => keep (active G y) (degree (marked G) y : Int)) +
      twice (marked G) ≤ (supportSize G : Int) * 26 := by
    unfold supportSize
    rw [← sum_degree,← total_keep,← total_mul,← total_add,← total_add]
    apply Exterior41.total_le
    intro y
    have := degree_split G y
    have := degree_le f.free f.cap y
    change 2 * keep _ (Reduction.bareDegree G y : Int) + _ + _ ≤ _
    by_cases h : active G y
    · simp only [keep,if_pos h]
      omega
    have := p.pure y h
    simp only [keep,if_neg h]
    omega
  rw [p.size] at price
  have debit : 2 * neighbours G (fun y => (into (Trim.bare G) (active G) y : Int) +
        keep (active G y) (degree (Trim.bare G) y : Int)) x +
      neighbours G (fun y => (into (marked G) (active G) y : Int) +
        keep (active G y) (degree (marked G) y : Int)) x =
      2 * neighbours (Selection.bareNet G) (fun y =>
        (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x := by
    rw [pure_neighbours (p.pure _ off),← neighbours_mul,← neighbours_mul,← neighbours_add]
    apply congrArg (fun w => neighbours G w x)
    funext y
    have z : into (marked G) (active G) y = degree (marked G) y :=
      Nat.le_antisymm (count_mono fun _ h => h.2)
        (count_mono fun _ h => ⟨pure_no_mark p.pure ((marked G).symm h),h⟩)
    rw [z]
    have := degree_split G y
    change 2 * ((Selection.r G y:Int) + keep _ (Reduction.bareDegree G y:Int)) + _ = _
    by_cases a : active G y
    · have := WitnessCore.active_low f.free f.cap a
      simp only [keep,if_pos a,if_neg (show ¬ 6 ≤ Reduction.bareDegree G y by omega)]
      omega
    have s : 6 ≤ Reduction.bareDegree G y := by
      rw [← p.pure y a]
      exact degree_ge f.free f.cap done y
    have := p.pure y a
    simp only [keep,if_neg a,if_pos s]
    omega
  omega

end Erdos151.Order67.Master.Spend34
