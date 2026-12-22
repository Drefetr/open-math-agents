import Order67G11PureSmallRegular

/-! The outsiders with two anchors lie in at most two classes with
equal anchor sets. This rules out triangular wedges of supported edges. -/
namespace Erdos151.Order67.G11.PureAnchor.Small
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {x y z a b u v w : V}


theorem Five.mate (H : Five G x) (h : Regular G x) (hz : z ∈ Z G x)
    (many : 2 ≤ (A G x z).card) : ∃ p ∈ Z G x, G.Adj z p ∧ A G x z = A G x p := by
  obtain ⟨y,hy⟩ := H.touch z hz
  obtain ⟨sy,e⟩ := mem_filter.mp hy
  exact H.find_pair h sy (mem_filter.mpr ⟨hz,e⟩) many

theorem Five.classes (H : Five G x) (h : Regular G x)
    (hu : u ∈ Z G x) (hv : v ∈ Z G x) (hw : w ∈ Z G x)
    (cu : 2 ≤ (A G x u).card) (cv : 2 ≤ (A G x v).card) (cw : 2 ≤ (A G x w).card)
    (ne : A G x u ≠ A G x v) : A G x w = A G x u ∨ A G x w = A G x v := by
  let D := fun z => (Z G x).filter fun p => A G x z = A G x p
  have big (z) (hz : z ∈ Z G x) (c : 2 ≤ (A G x z).card) : 2 ≤ (D z).card := by
    obtain ⟨p,hp,zp,eq⟩ := H.mate h hz c
    have sub : ({z,p} : Finset V) ⊆ D z :=
      insert_subset (mem_filter.mpr ⟨hz,rfl⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hp,eq⟩))
    exact (card_eq_two.mpr ⟨z,p,zp.ne,rfl⟩).ge.trans (card_le_card sub)
  have dis {a b} (ne : A G x a ≠ A G x b) : Disjoint (D a) (D b) :=
    disjoint_left.mpr fun _ ha hb => ne ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  by_contra! bad
  have sub : D w ∪ (D u ∪ D v) ⊆ Z G x :=
    union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _))
  have le := card_le_card sub
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨dis bad.1,dis bad.2⟩),
    card_union_of_disjoint (dis ne),H.five] at le
  have := big u hu cu
  have := big v hv cv
  have := big w hw cw
  omega

theorem anchor_member (hz : z ∈ Z G x) (ha : a ∈ A G x z) : z ∈ J G x a :=
  mem_filter.mpr ⟨hz,(mem_filter.mp ha).2⟩

theorem two_of_distinct {T : Finset V} (left : a ∈ T) (right : b ∈ T)
    (ne : a ≠ b) : 2 ≤ T.card := by
  have sub : ({a,b} : Finset V) ⊆ T := insert_subset left (singleton_subset_iff.mpr right)
  have := card_le_card sub
  simpa [ne] using this

theorem Five.no_wedge (H : Five G x) (h : Regular G x)
    (support : ∀ p ∈ Z G x, ¬ G.Adj p v → ¬ G.Adj p w → p ≠ v → p ≠ w →
      ∃ c ∈ S G x, v ∈ J G x c ∧ w ∈ J G x c)
    (hu : u ∈ Z G x) (hv : v ∈ Z G x) (hw : w ∈ Z G x)
    (uv : G.Adj u v) (uw : G.Adj u w) (vw : G.Adj v w)
    (ha : a ∈ S G x) (au : u ∈ J G x a) (av : v ∈ J G x a)
    (hb : b ∈ S G x) (bu : u ∈ J G x b) (bw : w ∈ J G x b) : False := by
  have diff : a ≠ b := fun eq => free_J G x a H.h4 u au v av w (eq.symm ▸ bw) ⟨uv,uw,vw⟩
  have aa := mem_A ha au
  have bb := mem_A hb bu
  have cu := two_of_distinct aa bb diff
  have noA : a ∉ A G x w := fun aw =>
    free_J G x a H.h4 u au v av w (anchor_member hw aw) ⟨uv,uw,vw⟩
  have noB : b ∉ A G x v := fun bv =>
    free_J G x b H.h4 u bu v (anchor_member hv bv) w bw ⟨uv,uw,vw⟩
  have nv : A G x u ≠ A G x v := fun e => noB (e ▸ bb)
  have nw : A G x w ≠ A G x u := fun e => noA (e.symm ▸ aa)
  obtain ⟨p,hp,up,eq⟩ := H.mate h hu cu
  have pv : ¬ G.Adj p v := fun pv =>
    free_J G x a H.h4 u au p (anchor_member hp (eq ▸ aa)) v av ⟨up,uv,pv⟩
  have pw : ¬ G.Adj p w := fun pw =>
    free_J G x b H.h4 u bu p (anchor_member hp (eq ▸ bb)) w bw ⟨up,uw,pw⟩
  obtain ⟨c,hc,cv,cw⟩ := support p hp pv pw (fun e => nv (e ▸ eq))
    (fun e => nw (e ▸ eq.symm))
  have ac : a ≠ c := fun e => noA (e.symm ▸ mem_A hc cw)
  have bc : b ≠ c := fun e => noB (e.symm ▸ mem_A hc cv)
  exact (H.classes h hu hv hw cu (two_of_distinct (mem_A ha av) (mem_A hc cv) ac)
    (two_of_distinct (mem_A hb bw) (mem_A hc cw) bc) nv).elim nw
    (fun e => noB (e ▸ mem_A hb bw))

#print axioms Five.no_wedge
end Erdos151.Order67.G11.PureAnchor.Small
