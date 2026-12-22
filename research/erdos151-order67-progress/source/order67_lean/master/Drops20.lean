import order67_lean.failure65.Minimal
import order67_lean.pathrank.Pivot

/-! Start from a critical failure after removing the prescribed vertex v.
A touching light leaves with v. Hence the nine-centre x leaves as well.
The remaining link must satisfy the survival inequalities simultaneously. -/
namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank

theorem drops {Q : Host} {x v : V} (k : K4Free Q) (m : Minimal Q)
    (d : degree Q x ≤ 9) (e : Q.adj x v)
    (touch : ∃ y, Q.adj x y ∧ Q.adj v y ∧ degree Q y = 8)
    (empty : ∀ S : Set67, (∀ y, S y → Q.adj x y ∧ y ≠ v ∧ 9 ≤ degree Q y) →
      (∀ y, S y → 9 + into Q (fun z => Q.adj x z ∧ ¬ S z) y ≤ degree Q y) →
      ∀ y, ¬ S y) :
    ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x v) := by
  have tri : NoTriangle (minus Q v) (prescribed Q x v) :=
    fun i j l a b c t => k v i j l a.1 b.1 c.1 (t.mono (cut_sub ..))
  obtain ⟨H,sub,p⟩ := Failure.minimise_fixed (k.mono (cut_sub ..)) (unrestricted m e)
    tri (failed k m e)
  have su : Sub H Q := sub.trans (cut_sub ..)
  have missing (i : V) (iv : Q.adj i v) : degree H i < degree Q i :=
    count_lt (fun _ h => su h) iv (fun h => (sub h).2.2 rfl)
  have survives (i) (xi : Q.adj x i) (si : support H i) : 8 ≤ degree H i :=
    p.eight ⟨si,fun h => h.2.2 xi⟩
  obtain ⟨y,xy,vy,dy⟩ := touch
  have off : ¬ support H y := by
    intro sy
    have := missing y (Q.symm vy)
    have := survives y xy sy
    omega
  have root : ¬ support H x := by
    intro sx
    have low := p.eight (v := x) ⟨sx,fun h => h.2.1 rfl⟩
    let X := fun i => Q.adj x i ∧ i ≠ v
    have lo : degree H x < count X := count_lt (fun _ h => ⟨su h,(sub h).2.2⟩)
      ⟨xy,fun h => Q.loopless v (h ▸ vy)⟩ (fun h => off ⟨_,H.symm h⟩)
    have hi : count X < degree Q x := count_lt (fun _ h => h.1) e (fun h => h.2 rfl)
    omega
  let S := fun i => Q.adj x i ∧ support H i
  have bound (i) (hi : S i) :
      9 + into Q (fun z => Q.adj x z ∧ ¬ S z) i ≤ degree Q i := by
    have lo := survives i hi.1 hi.2
    let R := fun z => Q.adj i z ∧ z ≠ x
    have sm : count R < degree Q i :=
      count_lt (fun _ h => h.1) (Q.symm hi.1) (fun h => h.2 rfl)
    have sum : degree H i + into Q (fun z => Q.adj x z ∧ ¬ S z) i ≤ count R := by
      apply count_disjoint_le
      · exact fun j h => ⟨su h,fun eq => root (eq ▸ (show support H j from ⟨_,H.symm h⟩))⟩
      · exact fun _ h => ⟨h.2,fun eq => Q.loopless x (eq ▸ h.1.1)⟩
      exact fun _ h a => a.1.2 ⟨a.1.1,_,H.symm h⟩
    omega
  have gone := empty S (fun i h => by
    obtain ⟨j,ij⟩ := h.2
    have := bound i h
    exact ⟨h.1,(sub ij).2.1,by omega⟩) bound
  have live (i) (si : support H i) : PathRank.residual Q x i := by
    obtain ⟨j,ij⟩ := si
    exact ⟨⟨_,su ij⟩,fun eq => root (eq ▸ (show support H i from ⟨_,ij⟩)),
      fun xi => gone i ⟨xi,_,ij⟩⟩
  have into' : Sub H (cut Q (PathRank.residual Q x)) :=
    fun _ _ h => ⟨su h,live _ ⟨_,h⟩,live _ ⟨_,H.symm h⟩⟩
  exact fun h => p.bad (Failure.restrict_blue into' h)

end Erdos151.Order67.Master.SmallStar
