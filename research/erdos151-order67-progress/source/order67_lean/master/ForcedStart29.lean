import order67_lean.master.IsolatedLink29

/-! Two starts suffice to cover a link with at most two heavy positions.
If both retain the centre then their surviving links intersect in lights,
which cannot be broken up by starting at one of those same lights. -/
namespace Erdos151.Order67.Master.Thirteen
open Reduction Exterior41 PathRank
open scoped Classical
variable {Q H : Host} {x v : V}

private theorem all_kept (sub : Sub H (minus Q v)) (p : Failure.Critical H (prescribed Q x v))
    (i j : V) (xi : Q.adj x i) (lo : degree Q i = 8) (si : support H i)
    (ij : Q.adj i j) : support H j := by
  have b := p.eight (v := i) ⟨si,fun h => h.2.2 xi⟩
  have a : Sub H Q := sub.trans (cut_sub ..)
  have e : H.adj i j := Classical.byContradiction fun no => by
    have : degree H i < degree Q i := count_lt (fun _ h => a h) ij no
    omega
  exact ⟨i,H.symm e⟩

private theorem cover (d : degree Q x = 13)
    (few : count (fun i => Q.adj x i ∧ degree Q i ≠ 8) ≤ 2) :
    ∃ a b, Q.adj x a ∧ Q.adj x b ∧ ∀ i, Q.adj x i → i ≠ a → i ≠ b → degree Q i = 8 := by
  let B := fun i => Q.adj x i ∧ degree Q i ≠ 8
  by_cases one : ∃ i, B i
  · obtain ⟨a,ha⟩ := one
    have size : count (fun i => B i ∧ i ≠ a) < count B :=
      count_lt (fun _ h => h.1) ha (fun h => h.2 rfl)
    by_cases two : ∃ b, B b ∧ b ≠ a
    · obtain ⟨b,hb⟩ := two
      refine ⟨a,b,ha.1,hb.1.1,?_⟩
      intro i xi ia ib
      change count B ≤ 2 at few
      exact Classical.byContradiction fun bad => ib
        (Exterior41.one (by omega : count (fun j => B j ∧ j ≠ a) ≤ 1) ⟨⟨xi,bad⟩,ia⟩ hb)
    exact ⟨a,a,ha.1,ha.1,fun i xi ia _ =>
      Classical.byContradiction fun bad => two ⟨i,⟨xi,bad⟩,ia⟩⟩
  have sx : support Q x := Classical.byContradiction fun no => by
    have := isolated no
    omega
  obtain ⟨a,ha⟩ := sx
  exact ⟨a,a,ha,ha,fun i xi _ _ => Classical.byContradiction fun bad => one ⟨i,xi,bad⟩⟩

theorem forced_start (k : K4Free Q) (m : Minimal Q) (d : degree Q x = 13)
    (few : count (fun i => Q.adj x i ∧ degree Q i ≠ 8) ≤ 2) :
    ∃ v, Q.adj x v ∧ ∀ H : Host, Sub H (minus Q v) → Failure.Critical H (prescribed Q x v) →
      ¬ support H x := by
  apply Classical.byContradiction
  intro no
  have survives (v : V) (xv : Q.adj x v) :
      ∃ H : Host, Sub H (minus Q v) ∧ Failure.Critical H (prescribed Q x v) ∧ 8 ≤ degree H x := by
    apply Classical.byContradiction
    intro bad
    exact no ⟨v,xv,fun H s p sx => bad ⟨H,s,p,p.eight ⟨sx,fun h => h.2.1 rfl⟩⟩⟩
  obtain ⟨a,b,xa,xb,both⟩ := cover d few
  obtain ⟨A,sa,pa,da⟩ := survives a xa
  obtain ⟨B,sb,pb,db⟩ := survives b xb
  have meet : ∃ i, A.adj x i ∧ B.adj x i := by
    apply Classical.byContradiction
    intro nil
    have : degree A x + degree B x ≤ degree Q x :=
      count_disjoint_le (fun _ h => (sa h).1) (fun _ h => (sb h).1) (fun i h t => nil ⟨i,h,t⟩)
    omega
  obtain ⟨i,ai,bi⟩ := meet
  obtain ⟨C,sc,pc,dc⟩ := survives i (sa ai).1
  let S := fun j => Q.adj x j ∧ support A j ∧ support B j ∧ ¬ support C j
  have sub : ∀ j, S j → Q.adj x j := fun _ h => h.1
  have si : S i := ⟨(sa ai).1,⟨x,A.symm ai⟩,⟨x,B.symm bi⟩,fun ⟨_,e⟩ => (sc e).2.1 rfl⟩
  have small : count S + degree C x ≤ degree Q x :=
    count_disjoint_le sub (fun _ h => (sc h).1) (fun _ h e => h.2.2.2 ⟨x,C.symm e⟩)
  refine isolated_link k m sub ?_ (by omega) i si
  intro y z sy xz yz
  obtain ⟨xy,ay,by',cy⟩ := sy
  have lo := both y xy (fun e => (sa ay.choose_spec).2.1 e) (fun e => (sb by'.choose_spec).2.1 e)
  have az := all_kept sa pa y z xy lo ay yz
  have bz := all_kept sb pb y z xy lo by' yz
  have low := both z xz (fun e => (sa az.choose_spec).2.1 e) (fun e => (sb bz.choose_spec).2.1 e)
  exact ⟨xz,az,bz,fun cz => cy (all_kept sc pc z y xz low cz (Q.symm yz))⟩

end Erdos151.Order67.Master.Thirteen
