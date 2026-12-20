import order67_lean.pathrank.Accounting
import order67_lean.pathrank.Rank

/-! Eleven omitted vertices. Sum internal degree squares minus incident
triangle counts. All crossing and degree data refer to the original Q. -/
namespace Erdos151.Order67.PathRank
open Reduction Exterior41
open scoped Classical

variable {Q H F : Host} {T S : Set67} {x y : V}

/-- At a light centre in Q the three small induced link bounds are
8, 10, 12 unordered edges for six, seven, eight retained neighbours. -/
def DenseLinks (Q : Host) : Prop :=
  ∀ v, degree Q v = 8 → ∀ S : Set67, (∀ i, S i → Q.adj v i) → 6 ≤ count S →
    twice (cut Q S) ≤ 4 * (count S : Int) - 8

private theorem vertex_union (sub : ∀ i j, F.adj i j → T j) (x y : V) :
    degree F x + degree F y ≤ count T + into F (F.adj x) y := by
  let P := fun i => F.adj x i ∧ ¬ F.adj y i
  have le : degree F x ≤ count P + into F (F.adj x) y := by
    apply count_cover_le
    intro i e
    by_cases f : F.adj y i
    · exact .inr ⟨e,f⟩
    · exact .inl ⟨e,f⟩
  have sum : count P + degree F y ≤ count T :=
    count_disjoint_le (fun i h => sub _ i h.1) (sub y) (fun _ h => h.2)
  omega

/-- Over all ordered incidences, the two endpoint degrees contribute
twice the sum of squares. Their overlap contributes six per triangle. -/
theorem square_upper (sub : ∀ i j, F.adj i j → T j) :
    total (fun i => (degree F i : Int) * degree F i) - 3 * triangles F ≤
      (count T : Int) * edges F := by
  let deg := fun i => (degree F i : Int)
  have point (i : V) : deg i * deg i + neighbours F deg i ≤
      deg i * (count T : Int) + linkPairs F i := by
    change (degree F i : Int) * deg i + _ ≤ (degree F i : Int) * _ + _
    rw [link_into,← neighbours_const,← neighbours_const,← neighbours_add,← neighbours_add]
    apply neighbours_le
    intro j _
    have := vertex_union sub i j
    unfold deg
    omega
  have bd := total_le point
  rw [total_add,total_add,balance] at bd
  have eq : total (fun i => deg i * (count T : Int)) = (count T : Int) * (2 * edges F) := by
    rw [← twice_edges,← sum_degree,← total_mul]
    exact total_congr fun _ => Int.mul_comm ..
  rw [eq,← Int.mul_assoc,Int.mul_comm (count T : Int) 2,Int.mul_assoc] at bd
  have tri : total (linkPairs F) = 6 * triangles F := triangle_count F
  rw [tri] at bd
  unfold deg at bd
  omega

private theorem point_num {d : Nat} {t : Int}
    (cap : d ≤ 11) (mantel : t ≤ 2 * (((d : Int) * d)/4)) :
    22 * (d : Int) - 80 ≤ 2 * ((d : Int) * d) - t := by
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
      d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem light_point {d : Nat} {t : Int}
    (cap : d ≤ 8) (mantel : t ≤ 2 * (((d : Int) * d)/4))
    (localBound : 6 ≤ d → t ≤ 4 * (d : Int) - 8) :
    22 * (d : Int) - 76 ≤ 2 * ((d : Int) * d) - t := by
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
      d = 8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

/-- The lower bound is summed over T only. The upper bound counts
ordered incidences of Q[T] and divides by two via exact identities.
No premise on the number of heavy vertices is needed here. -/
theorem denseEleven (k : K4Free Q) (lo : MinEight Q) (localBound : DenseLinks Q)
    (sz : count (omitted Q H) = 11) :
    ∃ s : Int, 22 * omittedEdges Q H - 440 + 2 * (11 - (omittedHeavy Q H : Int)) ≤ s ∧
      s ≤ 11 * omittedEdges Q H := by
  let T := omitted Q H
  let B := fun i => T i ∧ 9 ≤ degree Q i
  let D := cut Q T
  change count T = 11 at sz
  have sub : ∀ i j, D.adj i j → T j := fun _ _ h => h.2.2
  have point (i) : 22 * (degree D i : Int) - keep (T i) 76 - keep (B i) 4 ≤
      2 * ((degree D i : Int) * degree D i) - linkPairs D i := by
    have mantel := link_mantel (k.mono (cut_sub Q T)) i
    change linkPairs D i ≤ 2 * (((degree D i : Int) * degree D i) / 4) at mantel
    by_cases ti : T i
    · by_cases light : degree Q i = 8
      · have cap : degree D i ≤ 8 := Nat.le_trans (degree_mono (cut_sub Q T) i) (Nat.le_of_eq light)
        have small : 6 ≤ degree D i → linkPairs D i ≤ 4 * (degree D i : Int) - 8 := by
          intro di
          have a := localBound i light (D.adj i) (fun _ h => h.1) di
          have b := twice_mono (G := cut Q (D.adj i)) (Q := cut D (D.adj i))
            (fun _ _ h => ⟨h.1.1,h.2⟩)
          exact Int.le_trans b a
        have nb : ¬ B i := fun h => Nat.not_le_of_gt (by omega : degree Q i < 9) h.2
        simp only [keep,ti,nb,if_true,if_false,Int.sub_zero]
        exact light_point cap mantel small
      · have d := lo i ti.1
        have bi : B i := ⟨ti,by omega⟩
        have cap : degree D i ≤ count T := count_mono (sub i)
        have bd := point_num (by omega : degree D i ≤ 11) mantel
        simp only [keep,ti,bi,if_true]
        omega
    · have nb : ¬ B i := fun h => ti h.1
      have off : degree D i = 0 := count_empty (fun _ e => ti e.2.1)
      simp only [keep,ti,nb,if_false,off] at mantel ⊢
      omega
  have lower := total_le point
  rw [total_sub,total_sub,total_mul,sum_degree,twice_edges,total_keep,total_keep,
    total_sub,total_mul] at lower
  have tri : total (linkPairs D) = 6 * triangles D := triangle_count D
  rw [tri,sz] at lower
  have upper := square_upper sub
  rw [sz] at upper
  change ∃ s : Int, 22 * edges D - 440 + 2 * (11 - (count B : Int)) ≤ s ∧ s ≤ 11 * edges D
  exact ⟨_,by omega,upper⟩

#print axioms denseEleven

end Erdos151.Order67.PathRank
