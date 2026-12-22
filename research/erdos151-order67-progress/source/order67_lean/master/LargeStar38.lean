import order67_lean.master.StarBudget38

/-! Start at a light position of high codegree whenever the remainder
could itself support a failed prescription. This forces full closure
with a prescription of size at most three, which needs over 73 edges. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank SmallStar
open Price20 (heavy)
open scoped Classical
open private WitnessCore.three from order67_lean.witness.SmallLink
variable {Q : Host} {x v : V}

namespace LargeStar

theorem rem_small (a : Local) (k : K4Free Q) (m : Minimal Q) (M : edges Q ≤ 126)
    (d : 10 ≤ degree Q x) : edges (cut Q (PathRank.residual Q x)) < 65 := by
  by_contra size
  obtain ⟨dx,s,lim,i,e,di,hit⟩ := rem_large k m M d (by omega)
  have small : count (prescribed Q x i) ≤ 3 := by
    let S := fun j => Q.adj i j ∧ j ≠ x
    have up : count S < degree Q i := count_lt (fun _ h => h.1) (Q.symm e) (fun h => h.2 rfl)
    have lo : count (prescribed Q x i) + into Q (Q.adj x) i ≤ count S :=
      count_disjoint_le (fun _ h => ⟨h.1,h.2.1⟩)
        (fun _ h => ⟨h.2,fun t => Q.loopless x (t ▸ h.1)⟩) (fun _ h u => h.2.2 u.1)
    omega
  have bad : ¬ Blue (cut Q (PathRank.residual Q x)) (prescribed Q x i) := by
    apply NineStart.forced k m e
    · intro H sub p sx
      have g := initial e sub
      have cover : into Q (Q.adj x) i + count (fun j => j = i) ≤
          count (gone Q H x) + count (heavy Q x) := by
        let T := fun j => Q.adj x j ∧ Q.adj i j ∨ j = i
        have lo : into Q (Q.adj x) i + count (fun j => j = i) ≤ count T :=
          count_disjoint_le (fun _ h => Or.inl h) (fun _ h => Or.inr h)
            (fun _ h u => Q.loopless i (u ▸ h.2))
        apply Nat.le_trans lo
        apply count_cover_le
        rintro j (⟨xj,ij⟩|rfl)
        · by_cases dj : degree Q j = 8
          · exact Or.inl (light_loss sub p g xj ij dj)
          exact Or.inr ⟨xj,dj⟩
        exact Or.inl g
      have := heavy_size k m x
      have := size_loss sub x
      have := p.eight (show Failure.free H (prescribed Q x i) x from ⟨sx,fun h => h.2.1 rfl⟩)
      rw [count_singleton] at cover
      omega
    exact fun _ h u => no_remainder k m s h u
  have charge := (closure_cost a k m e (by omega) bad).2 (by omega)
  omega

theorem no_closed (a : Local) (k : K4Free Q) (m : Minimal Q) (M : edges Q ≤ 126)
    (d : 10 ≤ degree Q x) (e : Q.adj x v) (top : degree Q v ≤ 12)
    (goneX : ∀ H : Host, Sub H (minus Q v) → Failure.Critical H (prescribed Q x v) →
      ¬ support H x)
    (empty : ∀ S : Set67, (∀ y, S y → Q.adj x y ∧ y ≠ v ∧ 9 ≤ degree Q y) →
      (∀ y, S y → 9 + into Q (fun z => Q.adj x z ∧ ¬ S z) y ≤ degree Q y) →
      ∀ y, ¬ S y) : False := by
  have no := NineStart.forced k m e goneX empty
  have pay := (closure_cost a k m e (Floor125.prescribe_size_of_bound m top e) no).1
  exact Int.not_le_of_gt (rem_small a k m M d) pay

theorem one_other {i j : V} (few : count (heavy Q x) ≤ 2) (hv : heavy Q x v)
    (hi : heavy Q x i) (hj : heavy Q x j) (iv : i ≠ v) (jv : j ≠ v) : i = j := by
  by_contra ne
  have := (WitnessCore.three hi hj hv ne iv jv).1
  omega

theorem single_high (a : Local) (k : K4Free Q) (m : Minimal Q) (M : edges Q ≤ 126)
    (d : 10 ≤ degree Q x) (dx : degree Q x ≤ 12)
    (e : Q.adj x v) (top : degree Q v ≤ 12) (only : ∀ i, heavy Q x i → i = v) : False := by
  apply no_closed a k m M d e top (fun _ => no_one k m e dx only)
  intro S sub _ i hi
  obtain ⟨xi,iv,di⟩ := sub i hi
  exact iv (only i ⟨xi,by omega⟩)

theorem two_high (a : Local) (k : K4Free Q) (m : Minimal Q) (M : edges Q ≤ 126)
    (d : 10 ≤ degree Q x) (dx : degree Q x ≤ 11) (few : count (heavy Q x) ≤ 2)
    (hv : heavy Q x v) (top : degree Q v ≤ 12)
    (i : V) (hi : heavy Q x i) (iv : i ≠ v) : 11 ≤ degree Q i := by
  have one := fun j r => one_other (i := j) (j := r) few hv
  by_contra small
  apply no_closed a k m M d hv.1 top
  · intro H sub p
    have lost := lost_three k m hv.1 one sub p
    exact no_centre hv.1 sub p one (by omega)
  intro S sub need j sj
  have fixed (j) (h : S j) : j = i :=
    one j i ⟨(sub j h).1,by have := (sub j h).2.2; omega⟩ hi (sub j h).2.1 iv
  have := fixed j sj
  subst j
  have all : into Q (Q.adj x) i ≤ into Q (fun z => Q.adj x z ∧ ¬ S z) i :=
    count_mono fun z h => ⟨⟨h.1,fun t => Q.loopless i (fixed z t ▸ h.2)⟩,h.2⟩
  have := common_lower m hi.1
  have := need i sj
  omega

end LargeStar

theorem large_star38 (a : Local) (k : K4Free Q) (m : Minimal Q) (M : edges Q ≤ 126)
    (top : ∀ x, degree Q x ≤ 12) (d : 10 ≤ degree Q x) :
    2 ≤ count (heavy Q x) ∧ (degree Q x ≤ 11 → count (heavy Q x) = 2 →
      ∀ i, heavy Q x i → 11 ≤ degree Q i) := by
  constructor
  · by_contra few
    by_cases h : ∃ i, heavy Q x i
    · obtain ⟨i,hi⟩ := h
      apply LargeStar.single_high a k m M d (top x) hi.1 (top i)
      intro j hj
      by_contra ne
      have := count_lt (S := fun u => u = i) (T := heavy Q x)
        (fun _ r => r.symm ▸ hi) hj ne
      rw [count_singleton] at this
      omega
    obtain ⟨i,xi⟩ := WitnessCore.support_iff_degree_pos.mpr
      (show 0 < degree Q x by omega)
    exact LargeStar.single_high a k m M d (top x) xi (top i) fun j t => (h ⟨j,t⟩).elim
  intro dx two i hi
  obtain ⟨v,hv,ne⟩ : ∃ v, heavy Q x v ∧ v ≠ i := by
    by_contra bad
    have : count (heavy Q x) ≤ count (fun u => u = i) :=
      count_mono fun u h => Classical.byContradiction fun n => bad ⟨u,h,n⟩
    rw [count_singleton] at this
    omega
  exact LargeStar.two_high a k m M d dx (by omega) hv (top v) i hi ne.symm

end Erdos151.Order67.Master
