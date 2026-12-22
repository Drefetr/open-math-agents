import order67_lean.master.Weak22
import order67_lean.master.DiamondDrops36

/-! A split or a special configuration replaces the touching-light test
when proving that the centre drops in every critical failure. -/
namespace Erdos151.Order67.Master.NineStart
open Reduction Exterior41 PathRank

theorem special_sound {Q : Host} {x : V} {g : Group} {m t : Nat}
    (a : Chart Q x g m) (top : ∀ j, degree Q (a.f j) ≤ 9 + (t.testBit j.val).toNat) :
    Sound special a t := by
  intro i test H sub p
  simp only [special,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨mask,seven⟩,lo⟩,hi⟩,rows⟩ := test
  apply SmallStar.drops_nine a rows mask _ i lo hi sub p
  intro j hj
  simpa only [hj,seven,Bool.toNat_false,Nat.add_zero] using top j

theorem forced {Q : Host} {x v : V} (k : K4Free Q) (m : Minimal Q) (e : Q.adj x v)
    (absent : ∀ H : Host, Sub H (minus Q v) → Failure.Critical H (prescribed Q x v) →
      ¬ support H x)
    (empty : ∀ S : Set67, (∀ y, S y → Q.adj x y ∧ y ≠ v ∧ 9 ≤ degree Q y) →
      (∀ y, S y → 9 + into Q (fun z => Q.adj x z ∧ ¬ S z) y ≤ degree Q y) →
      ∀ y, ¬ S y) :
    ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x v) := by
  have tri : NoTriangle (minus Q v) (prescribed Q x v) :=
    fun i j l a b c t => k v i j l a.1 b.1 c.1 (t.mono (cut_sub ..))
  obtain ⟨H,sub,p⟩ := Failure.minimise_fixed (k.mono (cut_sub ..)) (unrestricted m e)
    tri (failed k m e)
  have su : Sub H Q := sub.trans (cut_sub ..)
  have survives (i) (xi : Q.adj x i) (si : support H i) : 8 ≤ degree H i :=
    p.eight ⟨si,fun h => h.2.2 xi⟩
  have root := absent H sub p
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

end Erdos151.Order67.Master.NineStart
