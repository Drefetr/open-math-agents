import order67_lean.master.StarBound128

/-! A twelve-centre with two heavy neighbours forces both to
have degree at least eleven. When three positions are lost, the
nine remaining positions would all have to be light. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank SmallStar
open Price20 (heavy)
open scoped Classical
open private LargeStar.twoHeavy from order67_lean.master.StarForcing38
variable {Q : Host} {x v : V}

namespace LargeStar

theorem no_closed128 (a : Local) (k : K4Free Q) (m : Minimal Q) (M : edges Q ≤ 128)
    (d : 10 ≤ degree Q x) (few : count (heavy Q x) ≤ 2) (e : Q.adj x v) (top : degree Q v ≤ 12)
    (goneX : ∀ H : Host, Sub H (minus Q v) → Failure.Critical H (prescribed Q x v) →
      ¬ support H x)
    (empty : ∀ S : Set67, (∀ y, S y → Q.adj x y ∧ y ≠ v ∧ 9 ≤ degree Q y) →
      (∀ y, S y → 9 + into Q (fun z => Q.adj x z ∧ ¬ S z) y ≤ degree Q y) →
      ∀ y, ¬ S y) : False := by
  have no := NineStart.forced k m e goneX empty
  have pay := (closure_cost a k m e (Floor125.prescribe_size_of_bound m top e) no).1
  exact Int.not_le_of_gt (rem_small128 a k m M d few) pay

theorem single_high128 (a : Local) (k : K4Free Q) (m : Minimal Q) (M : edges Q ≤ 128)
    (d : 10 ≤ degree Q x) (dx : degree Q x ≤ 12)
    (few : count (heavy Q x) ≤ 2) (e : Q.adj x v) (top : degree Q v ≤ 12) (only : ∀ i, heavy Q x i → i = v) : False := by
  apply no_closed128 a k m M d few e top (fun _ => no_one k m e dx only)
  intro S sub _ i hi
  obtain ⟨xi,iv,di⟩ := sub i hi
  exact iv (only i ⟨xi,by omega⟩)

theorem two_strong128 (a : Local) (k : K4Free Q) (m : Minimal Q) (M : edges Q ≤ 128)
    (d : 10 ≤ degree Q x) (dx : degree Q x ≤ 12) (few : count (heavy Q x) ≤ 2)
    (hv : heavy Q x v) (top : degree Q v ≤ 12)
    (i : V) (hi : heavy Q x i) (iv : i ≠ v) : 11 ≤ degree Q i := by
  have one := fun j r => one_other (i := j) (j := r) few hv
  have fixed (z) (hz : heavy Q x z) (zv : z ≠ v) : z = i := one _ _ hz hi zv iv
  by_contra small
  apply no_closed128 a k m M d few hv.1 top
  · intro H sub p sx
    have lost := lost_three k m hv.1 one sub p
    have big : count (gone Q H x) + 8 < degree Q x :=
      Nat.lt_of_not_ge fun b => no_centre hv.1 sub p one b sx
    have n : count (gone Q H x) = 3 := by omega
    have hx : Failure.free H (prescribed Q x v) x := ⟨sx,fun h => h.2.1 rfl⟩
    have near (y) (xy : H.adj x y) : Failure.free H (prescribed Q x v) y :=
      ⟨⟨x,H.symm xy⟩,fun t => t.2.2 (sub xy).1⟩
    have paid := paid_two k m hv.1 sub p fixed n
    have lights (y) (xy : H.adj x y) : degree H y = 8 := by
      have lo := p.eight (near y xy)
      have bound := degree_mono (sub.trans (cut_sub ..)) y
      by_cases e : degree Q y = 8
      · omega
      have yi := fixed y ⟨(sub xy).1,e⟩ (sub xy).2.2
      rw [yi]
      have := p.eight (near _ (yi ▸ xy))
      omega
    have size := size_loss sub x
    have l := p.eight hx
    by_cases eight : degree H x = 8
    · exact LargeStar.twoHeavy p hx eight near fun y _ xy _ ne _ => (ne (lights y xy)).elim
    exact NineFree.impossible ⟨p,hx,near⟩ (by omega) lights
  intro S sub need j sj
  have only (j) (h : S j) : j = i :=
    fixed j ⟨(sub j h).1,by have := (sub j h).2.2; omega⟩ (sub j h).2.1
  have := only j sj
  subst j
  have all : into Q (Q.adj x) i ≤ into Q (fun z => Q.adj x z ∧ ¬ S z) i :=
    count_mono fun z h => ⟨⟨h.1,fun t => Q.loopless i (only z t ▸ h.2)⟩,h.2⟩
  have := common_lower m hi.1
  have := need i sj
  omega

end LargeStar

theorem large_star128 (a : Local) (k : K4Free Q) (m : Minimal Q) (M : edges Q ≤ 128)
    (top : ∀ x, degree Q x ≤ 12) (d : 10 ≤ degree Q x) :
    2 ≤ count (heavy Q x) ∧ (count (heavy Q x) = 2 →
      ∀ i, heavy Q x i → 11 ≤ degree Q i) := by
  constructor
  · by_contra few
    by_cases h : ∃ i, heavy Q x i
    · obtain ⟨i,hi⟩ := h
      apply LargeStar.single_high128 a k m M d (top x) (by omega) hi.1 (top i)
      intro j hj
      by_contra ne
      have := count_lt (S := fun u => u = i) (T := heavy Q x)
        (fun _ r => r.symm ▸ hi) hj ne
      rw [count_singleton] at this
      omega
    obtain ⟨i,xi⟩ := WitnessCore.support_iff_degree_pos.mpr
      (show 0 < degree Q x by omega)
    exact LargeStar.single_high128 a k m M d (top x) (by omega) xi (top i) fun j t => (h ⟨j,t⟩).elim
  intro two i hi
  obtain ⟨v,hv,ne⟩ : ∃ v, heavy Q x v ∧ v ≠ i := by
    by_contra bad
    have : count (heavy Q x) ≤ count (fun u => u = i) :=
      count_mono fun u h => Classical.byContradiction fun n => bad ⟨u,h,n⟩
    rw [count_singleton] at this
    omega
  exact LargeStar.two_strong128 a k m M d (top x) (by omega) hv (top v) i hi ne.symm

#print axioms large_star128
end Erdos151.Order67.Master
