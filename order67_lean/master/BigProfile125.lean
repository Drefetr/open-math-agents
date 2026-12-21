import order67_lean.master.BigLedger125
import order67_lean.master.LargeThree38
import order67_lean.master.LargeTwelve38
import order67_lean.master.Survivor38

/-! Record the actual link population, including the restrictions on
two, three and four heavy positions. -/
namespace Erdos151.Order67.Master.Price125
open Reduction Exterior41 PathRank
open Price20 (heavy)
open scoped Classical
variable {Q : Host} {x : V}

theorem evaluate (k : K4Free Q) (m : Minimal Q) (top : ∀ i, degree Q i ≤ 12)
    (x : V) (P : Nat → Int) :
    neighbours Q (fun i => P (degree Q i)) x =
      (counts Q x 8:Int)*P 8 + (counts Q x 9:Int)*P 9 +
      (counts Q x 10:Int)*P 10 + (counts Q x 11:Int)*P 11 + (counts Q x 12:Int)*P 12 := by
  simp only [counts,← total_keep,← total_add]
  apply total_congr
  intro i
  by_cases e : Q.adj x i
  · have := WitnessCore.minimum_degree k m (show support Q i from ⟨_,Q.symm e⟩)
    have := top i
    have cases : degree Q i = 8 ∨ degree Q i = 9 ∨ degree Q i = 10 ∨ degree Q i = 11 ∨
        degree Q i = 12 := by omega
    rcases cases with h|h|h|h|h <;> simp [keep,e,h]
  simp [keep,e]

theorem count_degree (k : K4Free Q) (m : Minimal Q) (top : ∀ i, degree Q i ≤ 12)
    (x : V) :
    degree Q x = counts Q x 8 + counts Q x 9 + counts Q x 10 + counts Q x 11 + counts Q x 12 := by
  have e := evaluate k m top x (fun _ => 1)
  rw [neighbours,indicator] at e
  unfold degree
  omega

theorem count_heavy (Q : Host) (x : V) : count (heavy Q x) = degree Q x - counts Q x 8 := by
  have eq : count (heavy Q x) + counts Q x 8 = degree Q x := by
    refine Nat.le_antisymm (count_disjoint_le (fun _ h => h.1) (fun _ h => h.1)
      (fun _ a b => a.2 b.2)) (count_cover_le ?_)
    intro i e
    by_cases li : degree Q i = 8
    · exact .inr ⟨e,li⟩
    exact .inl ⟨e,li⟩
  omega

theorem profile (a : Local) (k : K4Free Q) (m : Minimal Q)
    (M : edges Q ≤ 125) (top : ∀ i, degree Q i ≤ 12) (d : 10 ≤ degree Q x) :
    Allows (degree Q x) (counts Q x 8) (counts Q x 9)
      (counts Q x 10) (counts Q x 11) (counts Q x 12) := by
  obtain ⟨two,hit⟩ := large_star_strong38 a k m (by omega) top d
  have charge : excess Q x = neighbours Q (fun y => (degree Q y:Int)-8) x := by
    unfold excess neighbours
    apply total_congr
    intro y
    by_cases e : Q.adj x y
    · simp [keep,e,incident_weight e]
    simp [keep,e]
  rw [evaluate k m top x (fun j => (j:Int)-8)] at charge
  unfold Allows
  rw [← count_heavy]
  refine ⟨two,?_,?_,?_⟩
  · intro eq
    have low (i) (e : Q.adj x i) (h : degree Q i ≠ 8) := hit eq i ⟨e,h⟩
    constructor <;> apply count_empty <;> rintro i ⟨e,v⟩ <;>
      have := low i e (by omega) <;> omega
  · intro eq
    have := large_three38 a k m (by omega) top d eq
    omega
  intro dx eq
  have := large_four38 a k m (by omega) top dx eq
  omega

end Erdos151.Order67.Master.Price125
