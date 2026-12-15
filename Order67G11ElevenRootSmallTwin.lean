import Order67G11ElevenRootSmallLoad

/-! If a repeated contact is possible, the four vertices consist
of two pairs with identical anchor sets in each pair. At most three
anchors can fund the necessary marked hits. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z u v p : Fin 67}

noncomputable def highA (G : SimpleGraph (Fin 67)) (x z : Fin 67) :=
  (A G x z ∩ highSet G).card

theorem reserve_high (H : Scarce G x) :
    2*deficit G x + (activeS G x ∩ highSet G).card + 4 ≤ 2*(Z G x).card := by
  have sub : activeS G x ∩ highSet G ⊆ high G x := by
    intro y hy
    obtain ⟨a,b⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨b,spoke H.pure (mem_sdiff.mp a).1⟩
  have low (y) (hy : y ∈ activeS G x ∩ highSet G) : 1 ≤ m G x y := by
    obtain ⟨s,e⟩ := mem_sdiff.mp (mem_inter.mp hy).1
    exact Nat.pos_of_ne_zero fun h => e (mem_filter.mpr ⟨s,h⟩)
  have sum := (sum_le_sum low).trans (sum_le_sum_of_subset sub)
  rw [sum_const,smul_eq_mul,mul_one] at sum
  have := H.reserve
  omega

theorem anchor_sum (G : SimpleGraph (Fin 67)) (x : Fin 67) :
    (∑ a ∈ S G x, (J G x a).card) = ∑ z ∈ Z G x, (A G x z).card := by
  simp only [J,A,card_filter]
  rw [sum_comm]

theorem full_count (G : SimpleGraph (Fin 67)) (x : Fin 67) :
    (activeS G x).card + (full G x).card = G.degree x := by
  rw [activeS,card_sdiff_add_card_eq_card (show full G x ⊆ S G x from filter_subset _ _),card_S]

namespace Quad
variable (Q : Quad G x)
include Q

theorem pair_bill (hz : z ∈ Z G x) (two : (A G x z).card = 2)
    (f : 8 ≤ (full G x).card) :
    3 ≤ (bills G x z).card ∧ (highA G x z ≤ 1 → 4 ≤ (bills G x z).card) ∧
    ((∃ u ∈ Z G x, Rivals G x z u) → 6 ≤ (bills G x z).card + highA G x z) := by
  have lo := Q.load_min hz
  have ⟨w,eq⟩ := Q.overlap hz two
  have upper := (load_le G x z).trans (Q.degree z)
  have base := Q.full_min hz
  have pay := Q.paid_hits hz
  have hi : highA G x z ≤ 2 := (card_le_card inter_subset_left).trans two.le
  have lb : 12 ≤ load G x z := by unfold load; omega
  by_cases sat : load G x z = 13
  · have := Q.price13 hz sat
    unfold load at sat
    unfold highA at *
    refine ⟨by omega,by omega,?_⟩
    rintro ⟨u,hu,h⟩
    have := eq u hu h
    omega
  have : fullHits G x z = (full G x).card := by unfold load at *; omega
  have := (cheap_le G z).trans (Q.low_Z hz)
  refine ⟨by omega,?_,?_⟩
  · intro small
    have := Q.price12 hz (by omega) small
    omega
  rintro ⟨u,hu,h⟩
  have := eq u hu h
  unfold load at *
  omega

theorem two_of_rivals (hz : z ∈ Z G x) (rel : Rivals G x z u) :
    (A G x z).card = 2 := by
  obtain ⟨_,⟨y,hy⟩,ne,_⟩ := rel
  obtain ⟨yz,yu⟩ := mem_inter.mp hy
  rcases Q.anchors hz with e|e
  · exact (ne fun a ha => (card_le_one.mp e.le y yz a ha) ▸ yu).elim
  exact e

theorem separate (hu : u ∈ Z G x) (hv : v ∈ Z G x) (rel : Rivals G x u v) :
    False := by
  have back : Rivals G x v u :=
    ⟨rel.1.symm,by rw [inter_comm]; exact rel.2.1,rel.2.2.2,rel.2.2.1⟩
  have a := Q.two_of_rivals hu rel
  have b := Q.two_of_rivals hv back
  obtain ⟨i,hi,ui,ai⟩ := Q.twin hu a
  obtain ⟨j,hj,vj,bj⟩ := Q.twin hv b
  have ne : A G x u ≠ A G x v := fun e => rel.2.2.1 e.le
  have uj : u ≠ j := fun e => ne ((congrArg _ e).trans bj.symm)
  have iv : i ≠ v := fun e => ne (ai.trans (congrArg _ e))
  have ij : i ≠ j := fun e => ne (ai.trans ((congrArg _ e).trans bj.symm))
  have uv := rel.1.ne
  have un := ui.ne
  have vn := vj.ne
  have sub : ({u,i,v,j} : Finset (Fin 67)) ⊆ Z G x := by
    simp [insert_subset_iff,hu,hv,hi,hj]
  have all := (eq_of_subset_of_card_le sub (by rw [Q.four]; simp [uv,un,vn,uj,iv,ij])).symm
  have small : activeS G x ⊆ A G x u ∪ A G x v := by
    intro y hy
    obtain ⟨w,hw⟩ := Q.own hy
    have m := mem_A (mem_sdiff.mp hy).1 hw
    have h := (mem_filter.mp hw).1
    rw [all] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact mem_union_left _ m
    · exact mem_union_left _ (ai.symm ▸ m)
    · exact mem_union_right _ m
    · exact mem_union_right _ (bj.symm ▸ m)
  have union := card_union_add_card_inter (A G x u) (A G x v)
  have := card_pos.mpr rel.2.1
  have size := card_le_card small
  have fc := full_count G x
  rw [Q.d] at fc
  have f : 8 ≤ (full G x).card := by omega
  have ic : (A G x i).card = 2 := ai ▸ a
  have jc : (A G x j).card = 2 := bj ▸ b
  have inc := Q.available
  rw [anchor_sum,used,all] at inc
  simp only [sum_insert (by simp [uv,un,uj] :
    u ∉ ({i,v,j} : Finset (Fin 67))), sum_insert (by simp [iv,ij] :
    i ∉ ({v,j} : Finset (Fin 67))),sum_insert (by simp [vn] : v ∉ ({j} : Finset (Fin 67))),
    sum_singleton,a,b,ic,jc] at inc
  have r := reserve_high Q.toScarce
  rw [Q.four] at r
  have bi := Q.pair_bill hi ic f
  have bj' := Q.pair_bill hj jc f
  have first := (Q.pair_bill hu a f).2.2 ⟨_,hv,rel⟩
  have second := (Q.pair_bill hv b f).2.2 ⟨_,hu,back⟩
  have su : A G x u ∩ highSet G ⊆ activeS G x ∩ highSet G :=
    inter_subset_inter (fun _ ht => Q.live hu ht) Subset.rfl
  have sv : A G x v ∩ highSet G ⊆ activeS G x ∩ highSet G :=
    inter_subset_inter (fun _ ht => Q.live hv ht) Subset.rfl
  have sh := card_le_card su
  have th := card_le_card sv
  have du : (A G x u ∩ highSet G).card ≤ 2 := (card_le_card inter_subset_left).trans a.le
  have dv : (A G x v ∩ highSet G).card ≤ 2 := (card_le_card inter_subset_left).trans b.le
  have diff : (A G x u ∩ highSet G).card + (A G x v ∩ highSet G).card ≤
      (activeS G x ∩ highSet G).card + 1 := by
    rw [← card_union_add_card_inter]
    apply Nat.add_le_add (card_le_card (union_subset su sv))
    refine le_trans (card_le_card (show (A G x u ∩ highSet G) ∩ (A G x v ∩ highSet G) ⊆
        A G x u ∩ A G x v from inter_subset_inter inter_subset_left inter_subset_left)) ?_
    by_contra! big
    have left := eq_of_subset_of_card_le (inter_subset_left (s₁:=A G x u) (s₂:=A G x v))
      (by omega)
    exact rel.2.2.1 (left ▸ inter_subset_right)
  unfold highA at bi bj' first second
  rw [← ai] at bi
  rw [← bj] at bj'
  omega

end Quad
end Erdos151.Order67.G11.PureAnchor.Eleven
