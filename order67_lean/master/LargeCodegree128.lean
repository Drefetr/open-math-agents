import order67_lean.master.LargeStar128

/-! With two heavy positions, starting at either heavy forces the
other one to survive alone in the link whenever the centre drops.
Its degree pays for the centre and all common neighbours. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41
open Price20 (heavy)
open scoped Classical
variable {Q : Host} {x v i : V}

theorem pair_codegree128 (a : Local) (k : K4Free Q) (m : Minimal Q)
    (M : edges Q ≤ 128) (top : ∀ u, degree Q u ≤ 12)
    (d : 10 ≤ degree Q x) (h : count (heavy Q x) = 2)
    (hv : heavy Q x v) (hi : heavy Q x i) (iv : i ≠ v)
    (condition : degree Q x ≤ 11 ∨ 4 ≤ into Q (Q.adj x) v ∨
      3 ≤ into Q (Q.adj x) v ∧ ¬ Q.adj v i) :
    into Q (Q.adj x) i + 9 ≤ degree Q i := by
  have one := fun j r => LargeStar.one_other (i := j) (j := r) (by omega) hv
  have fixed (z) (hz : heavy Q x z) (zv : z ≠ v) : z = i := one _ _ hz hi zv iv
  by_contra no
  apply LargeStar.no_closed128 a k m M d (by omega) hv.1 (top v)
  · intro H sub p
    have gone := LargeStar.initial hv.1 sub
    have step (z) (xz : Q.adj x z) (vz : Q.adj v z)
        (miss : ¬ LargeStar.gone Q H x z) : z = i := by
      have hz : heavy Q x z := ⟨xz,fun t => miss (LargeStar.light_loss sub p gone xz vz t)⟩
      exact fixed _ hz (LargeStar.distinct vz).symm
    let T := fun z => Q.adj x z ∧ Q.adj v z ∨ z = v
    have lo : into Q (Q.adj x) v + count (fun z => z = v) ≤ count T :=
      count_disjoint_le (fun _ t => Or.inl t) (fun _ u => Or.inr u)
        (fun _ t u => Q.loopless v (u ▸ t.2))
    rw [count_singleton] at lo
    have dx := top x
    apply LargeStar.no_centre hv.1 sub p one
    rcases condition with c|c|⟨c,n⟩
    · have := LargeStar.lost_three k m hv.1 one sub p
      omega
    · have up : count T ≤ count (LargeStar.gone Q H x) + count (fun z => z = i) := by
        apply count_cover_le
        rintro z (⟨xz,vz⟩|rfl)
        · exact (Classical.em _).imp_right (step _ xz vz)
        exact Or.inl gone
      rw [count_singleton] at up
      omega
    have up : count T ≤ count (LargeStar.gone Q H x) := by
      apply count_mono
      rintro z (⟨xz,vz⟩|rfl)
      · exact Classical.byContradiction fun t => n (step z xz vz t ▸ vz)
      exact gone
    omega
  intro S sub need y sy
  have only (j) (e : S j) : j = i :=
    fixed j ⟨(sub j e).1,by have := (sub j e).2.2; omega⟩ (sub j e).2.1
  have := only y sy
  subst y
  have all : into Q (Q.adj x) i ≤ into Q (fun z => Q.adj x z ∧ ¬ S z) i :=
    count_mono fun z t => ⟨⟨t.1,fun u => Q.loopless i (only z u ▸ t.2)⟩,t.2⟩
  have := need i sy
  omega

theorem large_codegree128 (a : Local) (k : K4Free Q) (m : Minimal Q)
    (M : edges Q ≤ 128) (top : ∀ u, degree Q u ≤ 12)
    (d : 10 ≤ degree Q x) (h : count (heavy Q x) = 2)
    (i : V) (hi : heavy Q x i) (small : degree Q x ≤ 11) :
    into Q (Q.adj x) i + 9 ≤ degree Q i := by
  obtain ⟨v,hv,ne⟩ : ∃ v, heavy Q x v ∧ v ≠ i := by
    by_contra bad
    have : count (heavy Q x) ≤ count (fun u => u = i) :=
      count_mono fun u t => Classical.byContradiction fun n => bad ⟨u,t,n⟩
    rw [count_singleton] at this
    omega
  exact pair_codegree128 a k m M top d h hv hi ne.symm (Or.inl small)

#print axioms large_codegree128
end Erdos151.Order67.Master
