import Order67G11PureSmallClaims
import Order67G11PureCycle

/-! In the regular case the two anchor classes cannot yield two
disjoint incomparable edges on the five-cycle. -/
namespace Erdos151.Order67.G11.PureAnchor.Small
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {x y z a b u v w : V}


theorem Five.cycle (H : Five G x) : TriangleFree G (Z G x) := by
  by_contra bad
  have h : Regular G x := by
    intro y hy
    by_contra! fail
    obtain ⟨_,_,eq,_⟩ := exceptional H.h4 H.pure H.cap H.five.le hy fail
    exact bad (eq ▸ free_J G x y H.h4)
  obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw,⟨a,ha,au,av⟩,⟨b,hb,bu,bw⟩⟩ :=
    wedge H.h4 H.cap H.pure H.d H.five bad
  refine H.no_wedge h ?_ hu hv hw uv uw vw ha au av hb bu bw
  intro p hp pv pw nv nw
  have alt := triple_support H.pure H.cap H.d hp hv hw nv nw vw.ne
    (fun tri => pv tri.1) (fun e => pv e.1) (fun e => pw e.1)
    (fun e => e.2 ⟨u,uv,uw⟩)
  exact ((alt.resolve_left (fun e => pv e.1)).resolve_left (fun e => pw e.1)).2

theorem Collision.flip (e : Collision G x u v) : Collision G x v u :=
  ⟨e.right,e.left,e.edge.symm,(fun h => e.marked ⟨h.1.symm,fun ⟨p,a,b⟩ => h.2 ⟨p,b,a⟩⟩),e.second,e.first⟩

theorem Collision.neq (e : Collision G x u v) : A G x u ≠ A G x v :=
  fun eq => e.first (le_of_eq eq)

theorem Collision.common (e : Collision G x u v) (H : Five G x) :
    ∃ y ∈ S G x, y ∈ A G x u ∧ y ∈ A G x v := by
  obtain ⟨w,hw,uw,vw,nu,nv⟩ := H.opposite H.cycle e.left e.right e.edge
  have alt := triple_support H.pure H.cap H.d e.left e.right hw e.edge.ne uw vw
    (fun tri => nu tri.2.1) e.marked (fun h => nu h.1) (fun h => nv h.1)
  obtain ⟨_,a,ha,au,av⟩ := alt.resolve_right (fun q => q.elim (fun h => nu h.1) (fun h => nv h.1))
  exact ⟨a,ha,mem_A ha au,mem_A ha av⟩

theorem Collision.many (e : Collision G x u v) (H : Five G x) : 2 ≤ (A G x u).card := by
  obtain ⟨a,_,au,av⟩ := e.common H
  by_contra! few
  have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr au)
    (by rw [card_singleton]; omega)
  exact e.first (eq ▸ singleton_subset_iff.mpr av)

private theorem Five.small_mate (H : Five G x) (h : Regular G x)
    (e : Collision G x u v) (f : Collision G x w z)
    (uw : u ≠ w) (uz : u ≠ z) (vw : v ≠ w) (vz : v ≠ z)
    (eq : A G x w = A G x u) (other : A G x z = A G x v)
    (small : ∃ a ∈ Z G x, (A G x a).card ≤ 1) : G.Adj u w := by
  obtain ⟨a,ha,sa⟩ := small
  have diff {p : V} (cp : 2 ≤ (A G x p).card) : p ≠ a := by
    rintro rfl
    omega
  have ua := diff (e.many H)
  have va := diff (e.flip.many H)
  have wa := diff (f.many H)
  have za := diff (f.flip.many H)
  have uv := e.edge.ne
  have wz := f.edge.ne
  have sub : ({u,v,w,z,a} : Finset V) ⊆ Z G x := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨e.left,e.right,f.left,f.right,ha⟩
  have all := eq_of_subset_of_card_le sub
    (by rw [H.five]; simp [uv,uw,uz,ua,vw,vz,va,wz,wa,za])
  obtain ⟨p,hp,up,same⟩ := H.mate h e.left (e.many H)
  have pa : p ≠ a := diff (same ▸ e.many H)
  rw [← all] at hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact (up.ne rfl).elim
  · exact (e.neq same).elim
  · exact up
  · exact (e.neq (same.trans other)).elim
  · exact (pa rfl).elim

private theorem Five.square (H : Five G x) (h : Regular G x)
    (e : Collision G x u v) (f : Collision G x w z)
    (uw : u ≠ w) (uz : u ≠ z) (vw : v ≠ w) (vz : v ≠ z)
    (eq : A G x w = A G x u) (other : A G x z = A G x v) : False := by
  have small : ∃ a ∈ Z G x, (A G x a).card ≤ 1 := by
    by_contra! many
    obtain ⟨y,hy,uy,vy⟩ := e.common H
    have all : J G x y = Z G x := by
      apply Subset.antisymm (filter_subset _ _)
      intro a ha
      apply anchor_member ha
      rcases H.classes h e.left e.right ha (e.many H) (e.flip.many H) (many a ha) e.neq with l|r
      · exact l.symm ▸ uy
      exact r.symm ▸ vy
    have zero : single G x y = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨ja,sa⟩ := mem_filter.mp ha
      exact (many a (mem_filter.mp ja).1).not_ge sa
    have odd := H.cost_eq h hy
    rw [cost,zero,all,H.five,card_empty] at odd
    omega
  have edge := H.small_mate h e f uw uz vw vz eq other small
  have edge' := H.small_mate h e.flip f.flip vz vw uz uw other eq small
  exact H.no_square H.cycle e.left e.right f.right f.left e.edge edge' f.edge.symm
    edge.symm uz vw

theorem Five.regular_sep (H : Five G x) (h : Regular G x) : Separated G x := by
  intro u v w z e f uw uz vw vz
  have cases {p} (hp : p ∈ Z G x) (cp : 2 ≤ (A G x p).card) :=
    H.classes h e.left e.right hp (e.many H) (e.flip.many H) cp e.neq
  rcases cases f.left (f.many H) with l|l <;> rcases cases f.right (f.flip.many H) with r|r
  · exact f.neq (l.trans r.symm)
  · exact H.square h e f uw uz vw vz l r
  · exact H.square h e f.flip uz uw vz vw r l
  · exact f.neq (l.trans r.symm)

#print axioms Five.regular_sep
end Erdos151.Order67.G11.PureAnchor.Small
