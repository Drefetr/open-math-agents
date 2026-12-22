import order67_lean.master.PathDropFee125
import order67_lean.master.PathScore125

/-! Check the row identifying the middle of the path, and transfer
the three score envelopes through the witness chart. -/
namespace Erdos151.Order67.Master.Price125
open Reduction Exterior41 Lower33 PathRank Price124
open scoped Classical
open private fast from order67_lean.pathrank.SeedSlack
open private degree_partition from order67_lean.pathrank.Accounting
variable {Q H : Host} {x y b t : V} {g : Group} {m p z : Nat}

private theorem position (c : Chart Q x g m) (r : PathCore Q H x y b t)
    (eq : ∀ i : Fin g.rows.length, p.testBit i.val = true ↔ pathSet y b t (c.f i))
    (i : Fin g.rows.length) (inpath : pathSet y b t (c.f i)) :
    2 ≤ fast g.rows.length (g.rows.get i &&& p) ↔ c.f i = b := by
  have same : names c p = pathSet y b t := by
    funext u
    apply propext
    refine ⟨fun ⟨j,e,h⟩ => e ▸ (eq j).mp h,?_⟩
    intro h
    have xu : Q.adj x u := by
      rcases h with rfl|rfl|rfl
      · exact r.path.vx
      · exact r.path.vy
      exact r.path.vz
    obtain ⟨j,rfl⟩ := c.onto u xu
    exact ⟨j,rfl,(eq j).mpr h⟩
  rw [names_row c,same]
  constructor
  · intro many
    by_contra ne
    have few : into Q (pathSet y b t) (c.f i) ≤ count (fun u => u = b) := by
      apply count_mono
      rintro u ⟨(rfl|rfl|rfl),h⟩
      · rcases inpath with e|e|e
        · exact (Q.loopless _ (e ▸ h)).elim
        · exact (ne e).elim
        exact (r.path.xz (e ▸ Q.symm h)).elim
      · rfl
      rcases inpath with e|e|e
      · exact (r.path.xz (e ▸ h)).elim
      · exact (ne e).elim
      exact (Q.loopless _ (e ▸ h)).elim
    rw [count_singleton] at few
    omega
  intro h
  rw [h]
  exact two_vertices ⟨.inl rfl,Q.symm r.path.xy⟩ ⟨.inr (.inr rfl),r.path.yz⟩ r.path.ne

theorem profit_bound (c : Chart Q x g m) (r : PathCore Q H x y b t)
    (eq : ∀ i : Fin g.rows.length, p.testBit i.val = true ↔ pathSet y b t (c.f i))
    (safe : sound H c z) (size : count (omitted Q H) = 3)
    (two : 2 ≤ fast g.rows.length z) (top : ∀ i, degree Q i ≤ 12)
    (l : Vec g) (lo : ∀ i, 8 + l i ≤ degree Q (c.f i)) :
    score125 false (keptDegree Q H y) + score125 true (keptDegree Q H b) +
      score125 false (keptDegree Q H t) ≤ profit g l p z := by
  let f := fun u => score125 (decide (u = b)) (keptDegree Q H u)
  have yb : y ≠ b := fun e => H.loopless b (e ▸ r.xy)
  have tb : t ≠ b := fun e => H.loopless b (e ▸ r.yz)
  have all := r.total_path f
  have sub : ∀ i, pathSet y b t i → Q.adj x i := by
    rintro u (rfl|rfl|rfl)
    · exact r.path.vx
    · exact r.path.vy
    exact r.path.vz
  rw [chart_sum c _ sub] at all
  simp only [f,decide_eq_false yb,decide_eq_false tb,decide_true] at all
  rw [← all]
  unfold profit
  apply map_sum_le
  intro i
  by_cases a : pathSet y b t (c.f i)
  · have h := (eq i).mpr a
    have pos := position c r eq i a
    have sj := r.supp _ a
    have d := degree_partition Q H (c.f i)
    have u := exact_row r safe (by omega) two i
    have := lo i
    have := top (c.f i)
    simp only [keep,if_pos a,if_pos h,pos]
    apply score_mono <;> rw [keptDegree,inside_degree sj] <;> omega
  have off : p.testBit i.val ≠ true := mt (eq i).mp a
  simp [keep,a,off]

end Erdos151.Order67.Master.Price125
