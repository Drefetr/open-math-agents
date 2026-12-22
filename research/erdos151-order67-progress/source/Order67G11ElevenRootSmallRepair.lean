import Order67G11ElevenRootSmallCase
import Order67G11ElevenRootShared

/-! A unique marked hit at a full anchor needs a triangle through a
different anchor. Two hits cannot consume the same ordered pair of
that anchor and its marked neighbor. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z u v p : Fin 67}

variable {a b : Fin 67}

def repair (G : SimpleGraph (Fin 67)) (x z y : Fin 67) : Prop :=
  hits G x y z = 1 ∧ ∃ p ∈ P G x y, G.Adj z p ∧ ¬ Bare G z p

noncomputable def bills (G : SimpleGraph (Fin 67)) (x z : Fin 67) :=
  (full G x).filter (repair G x z)

noncomputable def activeS (G : SimpleGraph (Fin 67)) (x : Fin 67) :=
  S G x \ full G x

noncomputable def slots (G : SimpleGraph (Fin 67)) (x a : Fin 67) :=
  markedNbrs G a \ J G x a

noncomputable def used (G : SimpleGraph (Fin 67)) (x : Fin 67) :=
  ∑ z ∈ Z G x, (bills G x z).card

theorem same_hit (one : hits G x y z = 1) {p q : Fin 67}
    (hp : p ∈ P G x y) (zp : G.Adj z p) (hq : q ∈ P G x y) (zq : G.Adj z q) : p = q := by
  obtain ⟨b,e⟩ := card_eq_one.mp one
  have left : p ∈ (P G x y).filter (G.Adj z) := mem_filter.mpr ⟨hp,zp⟩
  have right : q ∈ (P G x y).filter (G.Adj z) := mem_filter.mpr ⟨hq,zq⟩
  rw [e,mem_singleton] at left right
  exact left.trans right.symm

namespace Scarce
variable (H : Scarce G x)
include H

theorem live (hz : z ∈ Z G x) (ha : a ∈ A G x z) : a ∈ activeS G x := by
  obtain ⟨sa,az⟩ := mem_filter.mp ha
  have e := defect_of_member H.h4 H.pure H.cap sa (mem_filter.mpr ⟨hz,az⟩)
  exact mem_sdiff.mpr ⟨sa,fun h => by have := (mem_filter.mp h).2; omega⟩

theorem support (hz : z ∈ Z G x) (hy : y ∈ bills G x z) :
    ∃ a ∈ A G x z, ∃ p ∈ slots G x a, p ∈ P G x y ∧ G.Adj z p := by
  obtain ⟨fy,one,p,hp,zp,no⟩ := mem_filter.mp hy
  obtain ⟨q,hq,zq,e⟩ := protect H.pure H.cap hz fy
  obtain rfl := same_hit one hp zp hq zq
  obtain ⟨a,ha,za,pa⟩ := e.resolve_left no
  have sa := mem_of_mem_erase ha
  refine ⟨a,mem_filter.mpr ⟨sa,za.symm⟩,p,mem_sdiff.mpr ⟨?_,?_⟩,hp,zp⟩
  · exact mem_filter.mpr ⟨mem_univ _,pa.symm,fun h => h.2 ⟨z,za,zp⟩⟩
  · exact fun h => disjoint_left.mp (P_disjoint_Z (mem_filter.mp fy).1) hp (mem_filter.mp h).1

theorem capacity_slots (ha : a ∈ S G x) :
    (slots G x a).card + (J G x a).card + bareDegree G a ≤ 13 := by
  have sub : J G x a ⊆ markedNbrs G a := by
    intro z hz
    obtain ⟨zz,az⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_univ _,az,zero_contact ha zz⟩
  rw [slots,card_sdiff_add_card_eq_card sub]
  have := Generalisation12.Luna.original_partition G a
  have := H.degree a
  omega

theorem no_repeat (hu : u ∈ Z G x) (hv : v ∈ Z G x)
    (iy : y ∈ bills G x u) (jy : y ∈ bills G x v) (hp : p ∈ P G x y)
    (up : G.Adj u p) (vp : G.Adj v p)
    (au : a ∈ A G x u) (av : a ∈ A G x v) (ap : p ∈ slots G x a) : u = v := by
  by_contra ne
  have uv := shared_hit_adj H.h4 H.cap H.pure H.d (mem_filter.mp iy).1 hu hv ne
    (mem_filter.mp iy).2.1 (mem_filter.mp jy).2.1 hp up vp
  apply H.h4 _ ((G.is3Clique_triple_iff.mpr ⟨uv,up,vp⟩).insert (a := a) ?_)
  intro b hb
  simp only [mem_insert,mem_singleton] at hb
  rcases hb with rfl|rfl|rfl
  · exact (mem_filter.mp au).2
  · exact (mem_filter.mp av).2
  · exact (mem_filter.mp (mem_sdiff.mp ap).1).2.1

theorem packing {D B : Finset (Fin 67)} (sub : D ⊆ Z G x)
    (ok : ∀ z ∈ D, A G x z ⊆ B) :
    (∑ z ∈ D, (bills G x z).card) ≤ ∑ a ∈ B, (slots G x a).card := by
  let T := D.sigma (bills G x)
  let U := B.sigma (slots G x)
  have step (i : Σ _z : Fin 67, Fin 67) (hi : i ∈ T) :
      ∃ j ∈ U, j.1 ∈ A G x i.1 ∧ j.2 ∈ P G x i.2 ∧ G.Adj i.1 j.2 := by
    obtain ⟨hz,hy⟩ := mem_sigma.mp hi
    obtain ⟨a,ha,p,hp,py,zp⟩ := H.support (sub hz) hy
    exact ⟨⟨a,p⟩,mem_sigma.mpr ⟨ok _ hz ha,hp⟩,ha,py,zp⟩
  choose! f inU rel using step
  have inj : Set.InjOn f ↑T := by
    rintro ⟨z,y⟩ hi ⟨w,b⟩ hj eq
    obtain ⟨hz,iy⟩ := mem_sigma.mp hi
    obtain ⟨hw,jb⟩ := mem_sigma.mp hj
    obtain ⟨az,py,zp⟩ := rel _ hi
    have rr := rel _ hj
    rw [← eq] at rr
    obtain ⟨aw,pb,wp⟩ := rr
    have yb : y = b := by
      by_contra ne
      exact disjoint_left.mp (P_disjoint (mem_filter.mp (mem_filter.mp iy).1).1 ne) py pb
    subst b
    have zw : z = w := H.no_repeat (sub hz) (sub hw) iy jb py zp wp az aw (mem_sigma.mp (inU _ hi)).2
    rw [zw]
  simpa only [T,U,card_sigma] using card_le_card_of_injOn f inU inj

theorem total_slots : used G x ≤ ∑ a ∈ activeS G x, (slots G x a).card :=
  H.packing Subset.rfl (fun _ hz _ ha => H.live hz ha)

theorem available : used G x + (∑ a ∈ S G x, (J G x a).card) +
    (activeS G x ∩ highSet G).card ≤ 8 * (activeS G x).card + deficit G x := by
  let D := activeS G x
  have bound (a) (ha : a ∈ D) : (slots G x a).card + (J G x a).card +
      (if a ∈ highSet G then 1 else 0) ≤ 8 + (5-bareDegree G a) := by
    have := H.capacity_slots (mem_sdiff.mp ha).1
    split
    next e => have := (mem_filter.mp e).2; omega
    next => omega
  have b := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at b
  have touch : (∑ a ∈ S G x, (J G x a).card) = ∑ a ∈ D, (J G x a).card := by
    symm
    apply sum_subset sdiff_subset
    intro a ha no
    by_contra! bad
    obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
    exact no (H.live (mem_filter.mp hz).1 (mem_A ha hz))
  have less : (∑ a ∈ D, (5-bareDegree G a)) ≤ deficit G x := by
    have lo : (∑ a ∈ D, (5-bareDegree G a)) ≤ ∑ a ∈ S G x, (5-bareDegree G a) :=
      sum_le_sum_of_subset sdiff_subset
    refine lo.trans (le_of_eq ?_)
    symm
    apply sum_subset sdiff_subset
    intro a ha no
    have hh : a ∈ high G x := Classical.byContradiction (fun h => no (mem_sdiff.mpr ⟨ha,h⟩))
    have := (mem_filter.mp (mem_filter.mp hh).1).2
    omega
  have use : used G x ≤ ∑ a ∈ D, (slots G x a).card := H.total_slots
  rw [touch]
  change _ + (D ∩ highSet G).card ≤ 8 * D.card + deficit G x
  omega

end Scarce
end Erdos151.Order67.G11.PureAnchor.Eleven
