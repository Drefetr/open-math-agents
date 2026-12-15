import Order67G11TenRootGain

/-! At size nine the incidence count is tight. A repeated edge joins
vertices with identical anchor sets. All multiply covered vertices in
each anchor link occupy one class, by the Ramsey bounds below. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y u v z : Fin 67}

private theorem choose_part {D : Finset (Fin 67)} (free : TriangleFree G D)
    (some : D.Nonempty) :
    ∃ T ⊆ D, G.IsIndepSet T ∧ 1 ≤ T.card ∧ (3 ≤ D.card → 2 ≤ T.card) ∧
      (6 ≤ D.card → 3 ≤ T.card) := by
  by_cases six : 6 ≤ D.card
  · obtain ⟨T,sub,ind,h⟩ := free_triple free six
    exact ⟨T,sub,ind,by omega,by omega,by omega⟩
  by_cases three : 3 ≤ D.card
  · obtain ⟨a,ha,b,hb,ne,no⟩ := nonedge free three
    exact ⟨{a,b},insert_subset ha (singleton_subset_iff.mpr hb),pair_independent no,
      by rw [card_eq_two.mpr ⟨a,b,ne,rfl⟩];omega,by rw [card_eq_two.mpr ⟨a,b,ne,rfl⟩];omega,
      by omega⟩
  obtain ⟨a,ha⟩ := some
  exact ⟨{a},singleton_subset_iff.mpr ha,by simp [IsIndepSet],by simp,by omega,by omega⟩

namespace Tight
variable (C : Tight G x 11)
include C

theorem nine_size (hi : (Z G x).card ≤ 9) : (Z G x).card = 9 ∧
    (∑ y ∈ S G x, cost G x y) = 18 := by
  have lo := cost_sum (G:=G) (x:=x) (fun z hz => card_pos.mp (C.positive z hz))
  have up := sum_le_sum (s:=S G x) (fun y hy => C.single_cost hy)
  rw [← mul_sum,← mul_sum] at up
  have := C.loss
  omega

theorem nine_two (hi : (Z G x).card ≤ 9) (hz : z ∈ Z G x) :
    (A G x z).card ≤ 2 := by
  have rest := sum_le_sum (s := (Z G x).erase z) (fun a ha =>
    show 2 ≤ weight G x a by
      have h : 1 ≤ (A G x a).card := C.positive a (mem_of_mem_erase ha)
      unfold weight
      split <;> omega)
  obtain ⟨size,sum⟩ := C.nine_size hi
  rw [sum_const,smul_eq_mul,card_erase_of_mem hz,size] at rest
  have total := sum_weight G x
  rw [← add_sum_erase _ _ hz,sum] at total
  have := weight_ge G x z
  omega

theorem nine_row (hi : (Z G x).card ≤ 9) (hy : y ∈ S G x) :
    8*m G x y ≤ 3*cost G x y + 2 := by
  obtain ⟨size,total⟩ := C.nine_size hi
  have rest := sum_le_sum (s := (S G x).erase y) (fun a ha => C.single_cost (mem_of_mem_erase ha))
  rw [← mul_sum,← mul_sum] at rest
  have h := C.loss
  rw [← add_sum_erase _ _ hy] at total h
  omega

set_option maxHeartbeats 800000 in
theorem nine_class (hi : (Z G x).card ≤ 9) (hy : y ∈ S G x)
    (hu : u ∈ J G x y) (hv : v ∈ J G x y)
    (mu : 2 ≤ (A G x u).card) (mv : 2 ≤ (A G x v).card) :
    A G x u = A G x v := by
  by_contra diff
  let L := single G x y
  let B := J G x y \ L
  let D := B.filter (fun w => A G x w = A G x u)
  let E := B \ D
  have bd : D ⊆ B := filter_subset _ _
  have be : E ⊆ B := sdiff_subset
  have jd : D ⊆ J G x y := bd.trans sdiff_subset
  have je : E ⊆ J G x y := be.trans sdiff_subset
  have ud : u ∈ D := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,
    fun s => by have := (mem_filter.mp s).2; omega⟩,rfl⟩
  have ve : v ∈ E := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv,
    fun s => by have := (mem_filter.mp s).2; omega⟩,fun e => diff (mem_filter.mp e).2.symm⟩
  obtain ⟨T,td,it,nt,tt,st⟩ := choose_part
    (G:=G) (fun a ha b hb c hc => free_J G x y C.h4 a (jd ha) b (jd hb) c (jd hc))
    (show D.Nonempty from ⟨_,ud⟩)
  obtain ⟨U,ue,iu,nu,tu,su⟩ := choose_part
    (G:=G) (fun a ha b hb c hc => free_J G x y C.h4 a (je ha) b (je hb) c (je hc))
    (show E.Nonempty from ⟨_,ve⟩)
  have dtu : Disjoint T U := disjoint_left.mpr (fun _ t e => (mem_sdiff.mp (ue e)).2 (td t))
  have dl : Disjoint L (T ∪ U) := disjoint_left.mpr (fun _ h s =>
    (mem_sdiff.mp (union_subset (td.trans bd) (ue.trans be) s)).2 h)
  have sub : L ∪ (T ∪ U) ⊆ J G x y :=
    union_subset (filter_subset _ _) (union_subset (td.trans jd) (ue.trans je))
  have large : m G x y < (L ∪ (T ∪ U)).card := by
    rw [card_union_of_disjoint dl,card_union_of_disjoint dtu]
    have all : B.card + L.card = (J G x y).card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have eq : E.card + D.card = B.card := card_sdiff_add_card_eq_card bd
    have ce : cost G x y = (J G x y).card + L.card := rfl
    have := C.J_size (y := y)
    have := C.nine_row hi hy
    have := C.parts hy
    omega
  obtain ⟨a,ha,p,hp,q,hq,pq,ap,aq⟩ := support_J C.h4 C.pure C.cap hy sub large
  have pair {z} (hz : z ∈ L ∪ (T ∪ U)) (az : z ∈ J G x a) :
      A G x z = ({a,y} : Finset (Fin 67)) := by
    obtain ⟨ne,as⟩ := mem_erase.mp ha
    have small := C.nine_two hi (mem_filter.mp az).1
    have sub' := insert_subset (mem_A as az) (singleton_subset_iff.mpr (mem_A hy (sub hz)))
    exact (eq_of_subset_of_card_le sub' (by rw [card_eq_two.mpr ⟨a,y,ne,rfl⟩]; omega)).symm
  have alt {z} (hz : z ∈ L ∪ (T ∪ U)) (az : z ∈ J G x a) : z ∈ T ∨ z ∈ U := by
    apply mem_union.mp
    refine (mem_union.mp hz).resolve_left (fun l => ?_)
    have small := (mem_filter.mp l).2
    rw [pair hz az,card_eq_two.mpr ⟨a,y,(mem_erase.mp ha).1,rfl⟩] at small
    omega
  have eq := (pair hp ap).trans (pair hq aq).symm
  rcases alt hp ap with tp|up <;> rcases alt hq aq with tq|uq
  · exact it tp tq pq.ne pq
  · exact (mem_sdiff.mp (ue uq)).2 (mem_filter.mpr
      ⟨be (ue uq),eq.symm.trans (mem_filter.mp (td tp)).2⟩)
  · exact (mem_sdiff.mp (ue up)).2 (mem_filter.mpr
      ⟨be (ue up),eq.trans (mem_filter.mp (td tq)).2⟩)
  exact iu up uq pq.ne pq

end Tight
end Erdos151.Order67.G11.PureAnchor.Ten
