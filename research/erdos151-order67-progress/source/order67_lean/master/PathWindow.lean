import order67_lean.master.PathAny
import order67_lean.master.PathTransfer

/-! The seven-position test applies to every pivot. This caps all
degrees and forces a free vertex of degree at least nine in each
remaining path core. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank
open scoped Classical
variable {H : Host} {x y z : V}

private theorem make_core (crit : Failure.Critical H (pathSet x y z)) (small : order H ≤ 19)
    (xy : H.adj x y) (yz : H.adj y z) (xz : ¬ H.adj x z) (ne : x ≠ z) :
    ∃ Q v, PathCore Q H v x y z := by
  have nv : ∃ v, ¬ support H v := by
    apply Classical.byContradiction
    intro none
    have no := count_empty (S := outside H) (fun i h => none ⟨i,h⟩)
    have := outside_count H
    omega
  obtain ⟨v,o⟩ := nv
  let X := pathSet x y z
  have off : ¬ X v := by
    rintro (rfl|rfl|rfl)
    · exact o ⟨_,xy⟩
    · exact o ⟨_,yz⟩
    · exact o ⟨_,H.symm yz⟩
  let Q : Host := {
    adj := fun i j => H.adj i j ∨ i = v ∧ X j ∨ j = v ∧ X i
    symm := by
      rintro i j (e|a|b)
      · exact .inl (H.symm e)
      · exact .inr (.inr a)
      exact .inr (.inl b)
    loopless := by
      rintro i (e|⟨rfl,a⟩|⟨rfl,b⟩)
      · exact H.loopless _ e
      · exact off a
      exact off b
  }
  have s : Sub H (minus Q v) := by
    intro i j e
    exact ⟨.inl e, fun h => o ⟨j,h ▸ e⟩, fun h => o ⟨i,h ▸ H.symm e⟩⟩
  refine ⟨Q,v,⟨.inr (.inl ⟨rfl,.inl rfl⟩),.inr (.inl ⟨rfl,.inr (.inl rfl)⟩),
    .inr (.inl ⟨rfl,.inr (.inr rfl)⟩),.inl xy,.inl yz,?_,ne,
    fun h => crit.bad (Failure.restrict_blue s h)⟩,s,xy,yz,crit.colour,crit.bad,
    fun R r e _ _ => crit.minimal R r e⟩
  intro e
  rcases e with h|h|h
  · exact xz h
  · exact (s xy).2.1 h.1
  exact (s yz).2.2 h.1

def OrdinaryWords : Prop :=
  ∀ M : Host, K4Free M → Minimal M → WordTest M

private theorem heavy (crit : Failure.Critical H (pathSet x y z)) (small : order H ≤ 19)
    (xy : H.adj x y) (yz : H.adj y z) (xz : ¬ H.adj x z) (ne : x ≠ z)
    (census : Census) (words : OrdinaryWords) :
    ∃ w, support H w ∧ ¬ pathSet x y z w ∧ 9 ≤ degree H w := by
  obtain ⟨Q,v,p⟩ := make_core crit small xy yz xz ne
  obtain ⟨M,s⟩ := extend_path p crit.four (by omega)
  have cov := ((words M s.free s.minimal).admission census s.free s.minimal).cover
    s.free s.minimal.1
  have diamond := extended_diamond s cov
  have size := path_sixteen crit xy yz xz ne
  let X := pathSet x y z
  let W := fun i => support H i ∧ ¬ X i
  have cover : order H ≤ count X + count W :=
    count_cover_le (fun i hi => (Classical.em (X i)).imp_right (fun h => ⟨hi,h⟩))
  have nx : count X ≤ 3 := Nat.le_of_eq p.count_path
  have upper : mass H X (complement X) ≤ (count X : Int) * ((order H : Int) - 9) := by
    unfold mass
    rw [← total_keep]
    apply total_le
    intro i
    by_cases a : X i
    · have rem := residual_size (p.supp i a)
      have cap := residual_eight crit xy yz xz ne i
      have deg := partition_degree H X i
      simp only [keep,a,if_true]
      omega
    simp [keep,a]
  rw [mass_symm] at upper
  apply Classical.byContradiction
  intro no
  have light (i) (hi : support H i) (out : ¬ X i) : degree H i = 8 := by
    have lo := crit.eight (v := i) ⟨hi,out⟩
    have hi' : ¬ 9 ≤ degree H i := fun e => no ⟨i,hi,out,e⟩
    omega
  have lower : (count W : Int) * 2 ≤ mass H (complement X) X := by
    unfold mass
    rw [← total_keep]
    apply total_le
    intro i
    by_cases h : W i
    · have c : 2 ≤ into H X i := two_path_contacts crit.four (p.no_split h.1 h.2)
        h.1 h.2 diamond light
      simp only [keep,h,complement,h.2,not_false_eq_true,if_true]
      omega
    · simp only [keep,h,if_false]
      split <;> omega
  have le := Int.mul_le_mul_of_nonneg_right (show (count X : Int) ≤ 3 by omega)
    (show 0 ≤ (order H : Int) - 9 by omega)
  omega


/-- Only three choices of (order, pivot degree, residual size) survive.
At a pivot of degree nine or ten the residual must actually be used,
without any padding. -/
def PivotWindow (H : Host) (w : V) : Prop :=
  (order H = 18 ∧ degree H w = 9 ∧ count (residual H w) = 8) ∨
  (order H = 19 ∧ degree H w = 10 ∧ count (residual H w) = 8) ∨
  (order H = 19 ∧ degree H w = 9 ∧ count (residual H w) = 9)

/-- The remaining tests are only needed at a largest free star. -/
def LargePivots : Prop :=
  ∀ H x y z, H.adj x y → H.adj y z → ¬ H.adj x z → x ≠ z →
    Failure.Critical H (pathSet x y z) →
    (∀ i, support H i → degree H i + 9 ≤ order H) →
    ∀ w, Failure.free H (pathSet x y z) w →
    (∀ i, Failure.free H (pathSet x y z) i → degree H i ≤ degree H w) →
    PivotWindow H w → ResidualTest H w → ¬ NoTriangle H (residual H w) →
      RowPlacement H w x y z

theorem path_window (census : Census) (words : OrdinaryWords)
    (crit : Failure.Critical H (pathSet x y z)) (small : order H ≤ 19)
    (xy : H.adj x y) (yz : H.adj y z) (xz : ¬ H.adj x z) (ne : x ≠ z) :
    ∃ w, Failure.free H (pathSet x y z) w ∧
      (∀ i, Failure.free H (pathSet x y z) i → degree H i ≤ degree H w) ∧
      PivotWindow H w := by
  obtain ⟨i,s,o,b⟩ := heavy crit small xy yz xz ne census words
  let f := Failure.free H (pathSet x y z)
  have cap (j) (p : f j) : degree H j + 9 ≤ order H := by
    have := residual_eight crit xy yz xz ne j
    have sz := residual_size p.1
    omega
  have get (w) (h : f w) (lo : 9 ≤ degree H w) : PivotWindow H w := by
    have := residual_eight crit xy yz xz ne w
    have sz := residual_size h.1
    unfold PivotWindow
    omega
  by_cases ten : ∃ w, f w ∧ 10 ≤ degree H w
  · obtain ⟨w,h,lo⟩ := ten
    exact ⟨w,h,fun j hj => by have := cap j hj; omega,get w h (by omega)⟩
  exact ⟨i,⟨s,o⟩,fun j a => Nat.le_of_not_gt (fun lt => ten ⟨j,a,by omega⟩),get i ⟨s,o⟩ b⟩

theorem path_seventeen (census : Census) (words : OrdinaryWords)
    (crit : Failure.Critical H (pathSet x y z)) (xy : H.adj x y)
    (yz : H.adj y z) (xz : ¬ H.adj x z) (ne : x ≠ z) :
    18 ≤ order H := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨_,_,_,p⟩ := path_window census words crit (by omega) xy yz xz ne
  unfold PivotWindow at p
  omega

theorem shortOfLarge (census : Census) (words : OrdinaryWords) (tests : LargePivots) :
    ShortTables := by
  refine ⟨words,?_⟩
  intro H x y z xy yz xz ne crit small
  obtain ⟨w,free,top,p⟩ := path_window census words crit small xy yz xz ne
  have cap (i) (hi : support H i) : degree H i + 9 ≤ order H := by
    have := residual_eight crit xy yz xz ne i
    have sz := residual_size hi
    omega
  have place := tests H x y z xy yz xz ne crit cap w free top p
    (residual_test crit w) (residual_triangle crit w)
  exact (crit.bad (place.blue crit.four xy yz xz)).elim

end Erdos151.Order67.Master
