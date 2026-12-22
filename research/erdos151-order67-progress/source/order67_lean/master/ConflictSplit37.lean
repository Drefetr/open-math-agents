import order67_lean.master.ConflictRect37

/-! Disjoint zero and single groups give three disjoint contributions
to the ordered conflict count. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices
open scoped Classical
open private Pure.anchor Pure.bare_rev from order67_lean.lowerprices.Pure
variable {G : Host} {x : V} {A S T : Set67}

theorem rows_le (sa : ∀ u, S u → A u) (ta : ∀ u, T u → A u) (dis : ∀ u, S u → ¬ T u)
    (U : Set67) : pairs G x S U + pairs G x T U ≤ pairs G x A U := by
  unfold pairs
  rw [← total_add]
  apply total_le
  intro i
  by_cases s : S i
  · simp [keep,s,sa i s,dis i s]
  by_cases t : T i
  · simp [keep,s,t,ta i t]
  simp only [keep,if_neg s,if_neg t]
  split <;> omega

theorem low_split (pure : degree G x = Reduction.bareDegree G x)
    (zero : ∀ u, Pure.zeros G x u → low G x u) :
    pairs G x (Pure.zeros G x) (Pure.zeros G x) +
      2 * pairs G x (Pure.zeros G x) (singles G x) +
      pairs G x (singles G x) (singles G x) ≤ pairs G x (low G x) (low G x) := by
  have sub : ∀ u, singles G x u → low G x u := fun _ s => s.1
  have dis (u) (z : Pure.zeros G x u) (s : singles G x u) : False := by
    have b : Pay.B G x u ≤ count (fun _ : V => False) :=
      count_mono fun i h => z.2.2 ⟨i,Pure.anchor pure h.1,Pure.bare_rev h.2⟩
    have e : (count (fun _ : V => False) : Int) = 0 := by
      rw [← indicator]
      simp [keep]
    rw [s.2] at b
    omega
  have a := rows_le (G := G) (x := x) zero sub dis (low G x)
  have b := rows_le (G := G) (x := x) zero sub dis (Pure.zeros G x)
  have c := rows_le (G := G) (x := x) zero sub dis (singles G x)
  rw [rect_symm G x (singles G x) (Pure.zeros G x),rect_symm G x (low G x)] at b
  rw [rect_symm G x (low G x)] at c
  omega

end Erdos151.Order67.Master.Conflict37
