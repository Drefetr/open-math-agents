import order67_lean.floor125.Matching

/-! Signed double counting on one graph with all isolates retained. -/
namespace Erdos151.Order67.Floor125
open Reduction Exterior41

noncomputable def lights (Q : Host) := count (fun x => degree Q x = 8)

noncomputable def localScore (Q : Host) (p : Coeff) (o : Exterior41.Offers) (x : V) :=
  keep (support Q x) p.a - p.b * weight Q x +
  p.c * (linkPairs Q x - 3 * (degree Q x : Int)) +
  keep (degree Q x = 8) p.light + adjustment Q o x

variable {Q : Host} {i : Mode} {x : V}

theorem sum_scores (p : Coeff) {o : Exterior41.Offers} (ok : Reciprocal Q o)
    (n : order Q = 27) :
    lower p (edges Q) (triangles Q) (lights Q) ≤ total (localScore Q p o) := by
  unfold localScore
  rw [total_add,total_add,total_add,total_sub,total_keep,total_mul,sum_weight,
    total_mul,total_sub,total_mul,sum_degree,total_keep]
  have tri : total (linkPairs Q) = 6 * triangles Q := triangle_count Q
  change _ ≤ (order Q : Int) * p.a - _ + _ + (lights Q : Int) * p.light + _
  rw [n,tri,twice_edges]
  exact Int.le_add_of_nonneg_right (adjustment_nonneg ok)

theorem localScore_inactive (p : Coeff) (o : Exterior41.Offers) (off : ¬ support Q x) :
    localScore Q p o x = 0 := by
  have no (y) : ¬ Q.adj x y := fun e => off ⟨y,e⟩
  have link : linkPairs Q x = 0 := by
    unfold linkPairs
    rw [← sum_degree]
    have nil (y) : degree (cut Q (Q.adj x)) y = 0 :=
      count_empty fun _ e => no y e.2.1
    simp [nil]
  simp [localScore,weight,keep,off,link,isolated off,adjustment,neighbours,no]

theorem localScore_eq (p : Mode) (b : Book) {r : Raw} (on : support Q x)
    (perm : (r.map unpack).Perm (tickets p.joint Q x)) :
    localScore Q (coeff p) (offersAt b p.joint Q) x = rowScore p b (degree Q x) r := by
  unfold rowScore
  rw [net_eq b perm,link_eq perm]
  simp [scalar,localScore,weight,keep,on]

/-- A certificate need only hold after the last pruning step. -/
theorem eliminate {raw : Rows} {k : Nat} (b : Book)
    (m : Minimal Q) (n : order Q = 27) (lo : MinEight Q)
    (bal : Balanced i.joint Q) (real : Realised raw i.joint Q)
    (branch : Applies i (edges Q) (triangles Q) (lights Q))
    (cert : ∀ d r, iterate raw k d r → rowScore i b d r ≤ -100) : False := by
  have upper : total (localScore Q (coeff i) (offersAt b i.joint Q)) ≤ Exterior41.total (fun _ => 0) := by
    apply total_le
    intro x
    by_cases on : support Q x
    · obtain ⟨r,mem,perm⟩ := survives lo bal real k x on
      rw [localScore_eq i b on perm]
      exact Int.le_trans (cert _ _ mem) (by decide)
    · exact Int.le_of_eq (localScore_inactive _ _ on)
  have rank := (rank_iff Q).mp (triangle_rank m)
  obtain ⟨pos,floor⟩ := positive i rank branch
  rw [total_zero] at upper
  exact Int.not_lt_of_ge (Int.le_trans floor
    (Int.le_trans (sum_scores (coeff i) (rates_ok b bal) n) upper)) pos

end Erdos151.Order67.Floor125
