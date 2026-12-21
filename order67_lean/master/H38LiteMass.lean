import order67_lean.master.H38LiteBill

/-! The two comparison graphs restrict to the same 29 lows,
including the exposed low. -/
namespace Erdos151.Order67.Master.H38Lite
open Reduction Exterior41 LowerPrices Lower33
open Small35 (low debit lows Pure stay low_eq)
open scoped Classical
noncomputable section
variable {G F : Host} {x : V}

theorem size (h : Reduction.highCount G = 38) : count (lows G) = 29 := by
  have eq : count (high G) + count (lows G) = count (fun _ : V => True) := by
    refine Nat.le_antisymm (count_disjoint_le (fun _ _ => trivial) (fun _ _ => trivial)
      (fun _ y z => z y)) (count_cover_le (fun i _ => Classical.em (high G i)))
  change count (high G) = 38 at h
  rw [count_all] at eq
  omega

private theorem spoke (p : Pure G) (off : high G x) {y : V}
    (e : G.adj x y) : Reduction.Bare G x y := by
  refine ⟨e,?_⟩
  intro c
  have := WitnessCore.support_iff_degree_pos.mp
    (show support (marked G) x from ⟨y,e,c⟩)
  have := degree_split G x
  have := p x off
  omega

theorem stay_size (h : Reduction.highCount G = 38) (p : Pure G) (off : high G x) :
    count (stay G x) + low G x = 29 := by
  rw [low_eq,← size h]
  refine Nat.le_antisymm (count_disjoint_le (fun _ a => a.1) (fun _ a => a.1)
    (fun _ a b => a.2.2.2 b.2.1)) (count_cover_le ?_)
  intro y hy
  by_cases e : G.adj x y
  · exact .inr ⟨hy,spoke p off e⟩
  exact .inl ⟨hy,trivial,fun d => hy (d.symm ▸ off),e⟩

private theorem remove (p : Pure G) (off : high G x) (sub : Sub F G) :
    mass F (stay G x) (highExterior G x) +
      neighbours G (fun y => (into F (lows G) y : Int) + keep (lows G y) (degree F y : Int)) x =
    Exterior41.total (fun y => keep (lows G y) (degree F y : Int)) := by
  have one : mass F (G.adj x) (lows G) = mass F (stay G x) (G.adj x) := by
    rw [mass_symm F (stay G x)]
    apply total_congr
    intro y
    by_cases h : G.adj x y
    · have eq : into F (lows G) y = into F (stay G x) y := by
        apply Nat.le_antisymm _ (count_mono (fun _ a => ⟨a.1.1,a.2⟩))
        apply count_mono
        intro z a
        exact ⟨⟨a.1,trivial,fun e => a.1 (e.symm ▸ off),
          fun t => (spoke p off h).2 ⟨z,G.symm t,G.symm (sub a.2)⟩⟩,a.2⟩
      rw [eq]
    · simp [keep,h]
  rw [neighbours_add,show neighbours G (fun y => (into F (lows G) y : Int)) x =
    mass F (G.adj x) (lows G) from rfl,one]
  unfold mass neighbours
  rw [← total_add,← total_add]
  apply total_congr
  intro y
  by_cases e : G.adj x y
  · simp [stay,highExterior,Weighted27.Ramsey.far,e,keep]
  by_cases a : lows G y
  · have s : stay G x y := ⟨a,trivial,fun h => a (h.symm ▸ off),e⟩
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


theorem low_mass (p : Pure G) (off : high G x)
    (top : Exterior41.total (fun y => keep (lows G y) (Small35.weight G y)) ≤ 490) :
    2 * mass (Trim.bare G) (stay G x) (highExterior G x) +
      mass (marked G) (stay G x) (highExterior G x) ≤
      490 - 2 * neighbours (Selection.bareNet G) (debit G) x := by
  have b := remove p off (F := Trim.bare G) (fun _ _ e => e.1)
  have m := remove p off (marked_sub G)
  have price : 2 * Exterior41.total (fun y => keep (lows G y) (degree (Trim.bare G) y : Int)) +
      Exterior41.total (fun y => keep (lows G y) (degree (marked G) y : Int)) ≤ 490 := by
    apply Int.le_trans _ top
    rw [← total_mul,← total_add]
    apply Exterior41.total_le
    intro y
    have := degree_split G y
    change 2 * keep _ (Reduction.bareDegree G y : Int) + _ ≤ _
    unfold Small35.weight keep
    split <;> omega
  have bill : 2 * neighbours G (fun y => (into (Trim.bare G) (lows G) y : Int) +
        keep (lows G y) (degree (Trim.bare G) y : Int)) x +
      neighbours G (fun y => (into (marked G) (lows G) y : Int) +
        keep (lows G y) (degree (marked G) y : Int)) x =
      2 * neighbours (Selection.bareNet G) (debit G) x := by
    rw [pure_neighbours (p _ off),← neighbours_mul,← neighbours_mul,← neighbours_add]
    apply congrArg (fun w => neighbours G w x)
    funext y
    have z : into (marked G) (lows G) y = degree (marked G) y := by
      refine Nat.le_antisymm (count_mono fun _ h => h.2) (count_mono ?_)
      intro i a
      refine ⟨?_,a⟩
      intro hi
      have := WitnessCore.support_iff_degree_pos.mp
        (show support (marked G) i from ⟨y,(marked G).symm a⟩)
      have := degree_split G i
      have := p i hi
      omega
    rw [z,debit,low_eq]
    have := degree_split G y
    change 2 * (_ + keep _ (Reduction.bareDegree G y:Int)) + _ = _
    by_cases e : 6 ≤ Reduction.bareDegree G y
    · have := p y e
      simp only [keep,lows,high,e,not_true_eq_false,if_false,if_true]
      omega
    simp only [keep,lows,high,e,not_false_eq_true,if_false,if_true]
    omega
  omega

end
end Erdos151.Order67.Master.H38Lite
