import order67_lean.master.StarBalance28

/-! When the union of the eight failure supports has twenty vertices,
each start needs five contacts in the union. Missing a vertex of
degree at least five would force a sixth contact at that start. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank ComparisonFloors
open scoped Classical
open private miss_one from order67_lean.master.StarUnion20
open private lose_one cost_inside from order67_lean.master.StarUnion22
variable {Q : Host} {x : V} {K : V → Host} {S : Set67}

theorem full_tight29 (m : Minimal Q) (d : degree Q x = 8)
    (res : ∀ y, S y → PathRank.residual Q x y) (size : count S = 20)
    (deg : ∀ y, S y → 4 ≤ into Q S y) (hi : edges (cut Q S) = 70)
    (cost : mass Q (Q.adj x) S ≤ 40)
    (data : ∀ i, Q.adj x i → Sub (K i) (cut Q S) ∧
      Failure.Critical (K i) (prescribed Q x i) ∧ 65 ≤ edges (K i))
    (y : V) (h : deficient Q S y) : degree (cut Q S) y ≤ 4 := by
  have sx : support Q x := WitnessCore.support_iff_degree_pos.mpr (by omega)
  obtain ⟨i,xi,no⟩ := incomparable m sx (res y h.1).2.1.symm
  obtain ⟨sub,r,lo⟩ := data i xi
  have abs : ¬ support (K i) y := by
    intro s
    have := r.eight (v := y) ⟨s,fun q => no (Q.symm q.1)⟩
    have b := degree_mono sub y
    rw [inside_degree (G := Q) h.1] at b
    exact Nat.not_lt_of_ge (Nat.le_trans this b) h.2
  obtain ⟨sub',lost⟩ := miss_one sub h.1 abs
  have ord : count (without S y) ≤ order (K i) := by
    refine count_mono fun z hz => ?_
    by_contra ne
    have := (miss_one sub' hz ne).2
    have := shrink h.1 Q
    have := lose_one Q S y z
    have := deg y h.1
    have := deg z hz.1
    omega
  have sy := (erase_identity h.1 Q).1
  have inc (j : V) (e : Q.adj x j) :
      count (Failure.inside (K j) (prescribed Q x j)) ≤ into Q S j := by
    apply count_mono
    rintro z ⟨⟨u,v⟩,p⟩
    exact ⟨((data j e).1 v).2.1,p.1⟩
  rw [inside_degree (G := Q) h.1]
  by_contra greater
  have six := cost_inside r
  have more : (count (Q.adj x) : Int)*5 + (count (fun j => j = i) : Int) ≤ mass Q (Q.adj x) S := by
    rw [← total_keep,← indicator,← total_add]
    apply total_le
    intro j
    by_cases eq : j = i
    · subst j
      have := inc i xi
      simp only [keep,if_pos xi,if_true]
      omega
    by_cases e : Q.adj x j
    · obtain ⟨u,c,v⟩ := data j e
      have := union_price c u v (by omega) deg
      have := inc j e
      simp only [keep,if_pos e,if_neg eq]
      omega
    simp [keep,eq,e]
  rw [count_singleton] at more
  unfold degree at d
  omega

end Erdos151.Order67.Master.SmallStar
