import Order67G11PureSmallRegularCut

/-! With an exceptional anchor, both ends of a collision would
share two anchors, yet each would need an additional private anchor. -/
namespace Erdos151.Order67.G11.PureAnchor.Small
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {x y z a b u v w : V}


private theorem third {a b : V} {U W : Finset V} (ne : a ≠ b)
    (au : a ∈ U) (bu : b ∈ U) (aw : a ∈ W) (bw : b ∈ W) (miss : ¬ U ⊆ W) :
    3 ≤ U.card := by
  by_contra! small
  have sub := insert_subset au (singleton_subset_iff.mpr bu)
  have eq := eq_of_subset_of_card_le sub (by rw [card_eq_two.mpr ⟨a,b,ne,rfl⟩]; omega)
  exact miss (eq ▸ insert_subset aw (singleton_subset_iff.mpr bw))

private theorem Five.large_ends (H : Five G x) (e : Collision G x u v)
    (hy : y ∈ S G x) (jy : J G x y = Z G x) (my : m G x y = 2) :
    3 ≤ weight G x u ∧ 3 ≤ weight G x v := by
  obtain ⟨w,hw,uw,vw,nu,nv⟩ := H.opposite H.cycle e.left e.right e.edge
  have sub : ({u,v,w} : Finset V) ⊆ J G x y := by
    rw [jy]
    exact insert_subset e.left (insert_subset e.right (singleton_subset_iff.mpr hw))
  obtain ⟨a,ha,p,hp,q,hq,adj,ap,aq⟩ := support_J H.h4 H.pure H.cap hy sub
    (by simp [e.edge.ne,uw,vw,my])
  have pair : u ∈ J G x a ∧ v ∈ J G x a := by
    simp only [mem_insert,mem_singleton] at hp hq
    rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl
    · exact (adj.ne rfl).elim
    · exact ⟨ap,aq⟩
    · exact (nu adj).elim
    · exact ⟨aq,ap⟩
    · exact (adj.ne rfl).elim
    · exact (nv adj).elim
    · exact (nu adj.symm).elim
    · exact (nv adj.symm).elim
    · exact (adj.ne rfl).elim
  have l := mem_A hy (show u ∈ J G x y from jy.symm ▸ e.left)
  have r := mem_A hy (show v ∈ J G x y from jy.symm ▸ e.right)
  obtain ⟨ne,sub'⟩ := mem_erase.mp ha
  have a1 := mem_A sub' pair.1
  have a2 := mem_A sub' pair.2
  exact ⟨(third ne a1 l a2 r e.first).trans (weight_ge G x u),
    (third ne a2 r a1 l e.second).trans (weight_ge G x v)⟩

private theorem Five.one_exception (H : Five G x) (e : Collision G x u v)
    (hy : y ∈ S G x) (jy : J G x y = Z G x) (my : m G x y = 2)
    (ha : a ∈ (S G x).erase y) (ja : J G x a = Z G x) (ma : m G x a = 2) : False := by
  obtain ⟨b,bu,bv⟩ := not_subset.mp e.first
  obtain ⟨c,cv,cu⟩ := not_subset.mp e.second
  have bc : b ≠ c := fun eq => bv (eq.symm ▸ cv)
  have ina := (mem_erase.mp ha).2
  have avoid {z p} (hz : z ∈ Z G x) (no : p ∉ A G x z) : p ≠ a ∧ p ≠ y :=
    ⟨fun eq => no (eq.symm ▸ mem_A ina (ja.symm ▸ hz)),
      fun eq => no (eq.symm ▸ mem_A hy (jy.symm ▸ hz))⟩
  obtain ⟨ba,by'⟩ := avoid e.right bv
  obtain ⟨ca,cy⟩ := avoid e.left cu
  have bs := (mem_filter.mp bu).1
  have cs := (mem_filter.mp cv).1
  have posB := defect_of_member H.h4 H.pure H.cap bs (anchor_member e.left bu)
  have posC := defect_of_member H.h4 H.pure H.cap cs (anchor_member e.right cv)
  have hb := mem_erase.mpr ⟨ba,mem_erase.mpr ⟨by',bs⟩⟩
  have hc := mem_erase.mpr ⟨bc.symm,mem_erase.mpr ⟨ca,mem_erase.mpr ⟨cy,cs⟩⟩⟩
  have total := H.l
  rw [← add_sum_erase _ _ hy,← add_sum_erase _ _ ha,
    ← add_sum_erase _ _ hb,← add_sum_erase _ _ hc] at total
  omega

theorem Five.separated (H : Five G x) : Separated G x := by
  intro u v w z e f uw uz vw vz
  by_cases h : Regular G x
  · exact H.regular_sep h e f uw uz vw vz
  unfold Regular at h
  push Not at h
  obtain ⟨y,hy,bad⟩ := h
  obtain ⟨_,my,jy,cy⟩ := exceptional H.h4 H.pure H.cap H.five.le hy bad
  have rest (a) (ha : a ∈ (S G x).erase y) : cost G x a ≤ 2*m G x a := by
    by_contra! err
    obtain ⟨_,ma,ja,_⟩ := exceptional H.h4 H.pure H.cap H.five.le (mem_of_mem_erase ha) err
    exact H.one_exception e hy jy my ha ja ma
  have le := sum_le_sum rest
  rw [← mul_sum] at le
  have num := H.l
  rw [← add_sum_erase _ _ hy] at num
  have top : (∑ z ∈ Z G x, weight G x z) ≤ 11 := by
    rw [sum_weight,← add_sum_erase _ _ hy]
    omega
  have vv := mem_erase.mpr ⟨e.edge.ne.symm,e.right⟩
  have rem := sum_le_sum (s := ((Z G x).erase u).erase v)
    (fun a ha => H.lower (mem_of_mem_erase (mem_of_mem_erase ha)))
  rw [sum_const,smul_eq_mul,card_erase_of_mem vv,card_erase_of_mem e.left,H.five] at rem
  rw [← add_sum_erase _ _ e.left,← add_sum_erase _ _ vv] at top
  obtain ⟨l,r⟩ := H.large_ends e hy jy my
  omega

#print axioms Five.separated
end Erdos151.Order67.G11.PureAnchor.Small
