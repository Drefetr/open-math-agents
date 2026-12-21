import order67_lean.master.LargeStar38

/-! A high codegree at a heavy start removes too many lights for
the centre to remain. At least one other heavy must remain, and each
such survivor pays for all its missing link neighbours. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41
open Price20 (heavy)
open scoped Classical
variable {Q H : Host} {x v : V}

namespace LargeStar

theorem many_lost (hv : heavy Q x v)
    (sub : Sub H (minus Q v)) (p : Failure.Critical H (prescribed Q x v))
    (sx : support H x) :
    into Q (Q.adj x) v + 10 ≤ degree Q x + count (heavy Q x) := by
  have goneV := initial hv.1 sub
  let T := fun z => Q.adj x z ∧ Q.adj v z ∨ z = v
  let U := fun z => heavy Q x z ∧ z ≠ v
  have lo : into Q (Q.adj x) v + count (fun z => z = v) ≤ count T :=
    count_disjoint_le (fun _ t => Or.inl t) (fun _ u => Or.inr u)
      (fun _ t u => Q.loopless v (u ▸ t.2))
  rw [count_singleton] at lo
  have hi : count U < count (heavy Q x) := count_lt (fun _ t => t.1) hv (fun t => t.2 rfl)
  have up : count T ≤ count (gone Q H x) + count U := by
    apply count_cover_le
    rintro z (⟨xz,vz⟩|rfl)
    · by_cases l : degree Q z = 8
      · exact Or.inl (light_loss sub p goneV xz vz l)
      exact Or.inr ⟨⟨xz,l⟩,(distinct vz).symm⟩
    exact Or.inl goneV
  have := p.eight (show Failure.free H (prescribed Q x v) x from ⟨sx,fun h => h.2.1 rfl⟩)
  have := size_loss sub x
  omega

theorem retained (a : Local) (k : K4Free Q) (m : Minimal Q)
    (M : edges Q ≤ 126) (top : ∀ u, degree Q u ≤ 12)
    (d : 10 ≤ degree Q x) (hv : heavy Q x v)
    (out : ∀ H : Host, Sub H (minus Q v) → Failure.Critical H (prescribed Q x v) →
      ¬ support H x) :
    ∃ S : Set67, 0 < count S ∧ count S < count (heavy Q x) ∧
      (∀ i, S i → heavy Q x i ∧ i ≠ v) ∧
      (∀ i, S i → into Q (Q.adj x) i + 10 ≤ degree Q i + count S) := by
  by_contra none
  apply no_closed a k m M d hv.1 (top v) out
  intro S sub need i si
  apply none
  have inc (j) (sj : S j) : heavy Q x j := ⟨(sub _ sj).1,by have := (sub _ sj).2.2; omega⟩
  have lt : count S < count (heavy Q x) := count_lt inc hv (fun s => (sub _ s).2.1 rfl)
  have pos : count (fun t => t = i) ≤ count S := count_mono fun _ t => t.symm ▸ si
  rw [count_singleton] at pos
  refine ⟨S,pos,lt,fun j sj => ⟨inc j sj,(sub j sj).2.1⟩,?_⟩
  intro j sj
  have countIn : into Q S j < count S := count_lt (fun _ t => t.1) sj (fun t => Q.loopless j t.2)
  have cover : into Q (Q.adj x) j ≤ into Q S j + into Q (fun z => Q.adj x z ∧ ¬ S z) j := by
    apply count_cover_le
    intro z h
    by_cases sz : S z
    · exact Or.inl ⟨sz,h.2⟩
    exact Or.inr ⟨⟨h.1,sz⟩,h.2⟩
  have := need j sj
  omega

end LargeStar

theorem survivor38 (a : Local) (k : K4Free Q) (m : Minimal Q)
    (M : edges Q ≤ 126) (top : ∀ u, degree Q u ≤ 12)
    (d : 10 ≤ degree Q x) (hv : heavy Q x v)
    (large : degree Q x + count (heavy Q x) < into Q (Q.adj x) v + 10) :
    ∃ S : Set67, 0 < count S ∧ count S < count (heavy Q x) ∧
      (∀ i, S i → heavy Q x i ∧ i ≠ v) ∧
      (∀ i, S i → into Q (Q.adj x) i + 10 ≤ degree Q i + count S) :=
  LargeStar.retained a k m M top d hv fun _ sub p sx =>
    Nat.not_le_of_gt large (LargeStar.many_lost hv sub p sx)

#print axioms survivor38
end Erdos151.Order67.Master
