import order67_lean.master.StarCore20
import order67_lean.master.StarRemainder20
import order67_lean.master.Exclude20
import order67_lean.master.Light20
import order67_lean.master.Start20

/-! At orders 30 and 31 a witness of excess twenty admits the new prices
at every root. The closed-star exclusion applies to each violating
nine-link with the same witness throughout. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank Lower33 SmallStar
variable {G Q : Host}

private theorem no_chart (a : Local) (k : K4Free Q) (minQ : Minimal Q)
    (top : ∀ i, degree Q i ≤ 10) (lo : 30 ≤ order Q) (hi : order Q ≤ 31)
    (e : exc Q = 20) (x : V) (d : degree Q x = 9) (g : Group) (hg : g ∈ book)
    (m : Nat) (hm : m ∈ g.masks) (c : Chart Q x g m) (accept : g.accept m = true)
    (bad : PriceSmall.bad (order Q) g m = true) : False := by
  have ok := List.all_eq_true.mp screened g hg
  have len : g.rows.length = 9 := c.size.trans d
  simp only [screen,len] at ok
  have line := List.all_eq_true.mp ok m hm
  have costs := budget k minQ c
  have all := charged k minQ c
  have fail : ∀ i, startsAt c i → ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x i) := by
    rintro i ⟨j,h,rfl⟩
    exact failed_start k minQ top d c h
  apply many_failed a k minQ top d (adjacent c) fail
  have h : SmallStar.test g m (order Q) = true := by
    rcases (show order Q = 30 ∨ order Q = 31 by omega) with u|u
    · rw [u] at bad ⊢
      simp [accept,bad] at line
      exact line.1
    · rw [u] at bad ⊢
      simp [accept,bad] at line
      exact line.2
  unfold exc at e
  unfold SmallStar.test at h
  simp only [counted c] at h
  split at h <;> have := of_decide_eq_true h <;> omega

theorem order30_floor (a : Local) (f : Facts G) (w : Witness G Q)
    (lo : 30 ≤ order Q) (hi : order Q ≤ 31) : 22 ≤ exc Q := by
  have even : exc Q = 2*edges Q - 8*(order Q : Int) := by
    unfold exc
    rw [twice_edges]
  apply Int.le_of_not_gt
  intro small
  have e : exc Q = 20 := by
    by_cases s : exc Q ≤ 18
    · have := f.rank Q w (by omega) hi s
      omega
    omega
  have paths := light20 a f w (by omega) hi e
  have top := ten20 a f w lo hi e paths
  apply exclude20 a f w lo hi e paths
  intro x d g hg m hm c _ accept bad
  exact no_chart a (f.free.mono (w.1.trans (marked_sub G))) w.2 top lo hi e
    x d g hg m hm c accept bad

theorem order30_edges (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 30) : 131 ≤ edges Q := by
  have h := order30_floor a f w (by omega) (by omega)
  rw [exc,twice_edges,n] at h
  omega

theorem order31_edges (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 31) : 135 ≤ edges Q := by
  have h := order30_floor a f w (by omega) (by omega)
  rw [exc,twice_edges,n] at h
  omega

theorem support30_floor (a : Local) (f : Facts G) (lo : 30 ≤ supportSize G)
    (hi : supportSize G ≤ 31) : 22 ≤ exc (J G) := by
  apply Int.le_of_not_gt
  intro small
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have := f.span (by omega) Q w
  exact Int.not_lt_of_ge (Int.le_trans
    (order30_floor a f w (by omega) (by omega)) (exc_le f.free w)) small

end Erdos151.Order67.Master
