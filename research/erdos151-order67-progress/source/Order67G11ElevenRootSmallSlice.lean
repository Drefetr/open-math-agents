import Order67G11ElevenRootSmallFull
import Order67G11ElevenRootProtect

/-! At four missed vertices the private cost inequalities are exact.
An anchor admits a tight subset that avoids any specified double incidence. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z u v p : Fin 67}

structure Quad (G : SimpleGraph (Fin 67)) (x : Fin 67) : Prop extends Scarce G x where
  four : (Z G x).card = 4

namespace Quad
variable (Q : Quad G x)
include Q

theorem regular (y) (hy : y ∈ S G x) : cost G x y ≤ 2*m G x y := by
  by_contra! fail
  have := (exceptional Q.h4 Q.pure Q.cap Q.few hy fail).1
  have := Q.four
  omega

theorem sum : (∑ a ∈ S G x, cost G x a) = 8 := by
  have s := sum_le_sum Q.regular
  rw [← mul_sum] at s
  have := cost_sum (G:=G) (x:=x) (fun _ hz => Q.supported hz)
  have := Q.exact_cost
  have := Q.four
  omega

theorem eq (hy : y ∈ S G x) : cost G x y = 2*m G x y := by
  have rest := sum_le_sum (s := (S G x).erase y) (fun a ha => Q.regular a (mem_of_mem_erase ha))
  rw [← mul_sum] at rest
  have hi := Q.regular y hy
  have total := Q.sum
  have num := Q.exact_cost
  rw [← add_sum_erase _ _ hy] at num total
  have := Q.four
  omega

theorem anchors (hz : z ∈ Z G x) :
    (A G x z).card = 1 ∨ (A G x z).card = 2 := by
  have lower (u) (hu : u ∈ Z G x) : 2 ≤ weight G x u := by
    have := card_pos.mpr (Q.supported hu)
    unfold weight
    split <;> omega
  have rest := sum_le_sum (s := (Z G x).erase z)
    (fun a ha => lower a (mem_of_mem_erase ha))
  rw [sum_const,smul_eq_mul,card_erase_of_mem hz,Q.four] at rest
  have total := sum_weight G x
  rw [← add_sum_erase _ _ hz,Q.sum] at total
  have := weight_ge G x z
  have := card_pos.mpr (Q.supported hz)
  omega

theorem own {a} (ha : a ∈ activeS G x) : (J G x a).Nonempty := by
  have e := Q.eq (mem_sdiff.mp ha).1
  have m0 : m G x a ≠ 0 := fun no => (mem_sdiff.mp ha).2
    (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,no⟩)
  have := card_le_card (show single G x a ⊆ J G x a from filter_subset _ _)
  unfold cost at e
  exact card_pos.mp (by omega)

theorem slice (hy : y ∈ S G x) {D : Finset (Fin 67)}
    (one : D.card ≤ 1) (miss : Disjoint D (single G x y)) :
    ∃ C ⊆ J G x y, C.card = m G x y ∧ Disjoint D C ∧
      ∀ u ∈ C, ∀ v ∈ C, G.Adj u v →
        ∀ a ∈ (S G x).erase y, u ∈ J G x a → v ∉ J G x a := by
  let U := single G x y
  let B := J G x y \ U
  let R := B \ D
  have num : B.card + U.card = (J G x y).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have eq : (J G x y).card + U.card = 2*m G x y := Q.eq hy
  have bound : (J G x y).card ≤ 4 := (card_le_card (filter_subset _ _)).trans Q.four.le
  have sz : B.card ≤ R.card + 1 := by
    have := le_card_sdiff D B
    unfold R
    omega
  have sub : R ⊆ J G x y := sdiff_subset.trans sdiff_subset
  have find : ∃ T : Finset (Fin 67), T ⊆ R ∧ G.IsIndepSet T ∧
      m G x y ≤ U.card + T.card := by
    by_cases big : 3 ≤ R.card
    · obtain ⟨a,ha,b,hb,ne,no⟩ := nonedge (G:=G)
        (fun a ha b hb c hc => free_J G x y Q.h4 a (sub ha) b (sub hb) c (sub hc)) big
      exact ⟨{a,b},insert_subset ha (singleton_subset_iff.mpr hb),pair_independent no,
        by rw [card_eq_two.mpr ⟨a,b,ne,rfl⟩]; omega⟩
    by_cases some : R.Nonempty
    · obtain ⟨a,ha⟩ := some
      exact ⟨{a},singleton_subset_iff.mpr ha,by simp [IsIndepSet],by rw [card_singleton]; omega⟩
    exact ⟨∅,empty_subset _,by simp [IsIndepSet],by have := not_nonempty_iff_eq_empty.mp some; simp [this] at sz; omega⟩
  obtain ⟨T,hT,ind,size⟩ := find
  have inside : T ⊆ B := hT.trans sdiff_subset
  have upper : U.card + T.card ≤ m G x y := defect_of_indep Q.h4 Q.pure Q.cap hy inside ind
  have dis : Disjoint U T := disjoint_left.mpr fun _ hu ht => (mem_sdiff.mp (inside ht)).2 hu
  refine ⟨U ∪ T,union_subset (filter_subset _ _) (hT.trans sub),
    by rw [card_union_of_disjoint dis]; omega,
    disjoint_union_right.mpr ⟨miss,disjoint_left.mpr fun _ hd ht => (mem_sdiff.mp (hT ht)).2 hd⟩,?_⟩
  intro u hu v hv uv a ha au av
  have more {w} (hw : w ∈ U ∪ T) (aw : w ∈ J G x a) : w ∈ T := by
    refine (mem_union.mp hw).resolve_left ?_
    intro single
    obtain ⟨yw,low⟩ := mem_filter.mp single
    have e := card_le_one.mp low a (mem_A (mem_of_mem_erase ha) aw) y (mem_A hy yw)
    exact (mem_erase.mp ha).1 e
  exact ind (more hu au) (more hv av) uv.ne uv

theorem twin (hz : z ∈ Z G x) (two : (A G x z).card = 2) :
    ∃ u ∈ Z G x, G.Adj z u ∧ A G x z = A G x u := by
  obtain ⟨y,ay⟩ := Q.supported hz
  obtain ⟨hy,yz⟩ := mem_filter.mp ay
  have jz : z ∈ J G x y := mem_filter.mpr ⟨hz,yz⟩
  obtain ⟨C,sub,sz,dis,unique⟩ := Q.slice hy (D:={z}) (by simp)
    (disjoint_singleton_left.mpr fun h => by have := (mem_filter.mp h).2; omega)
  have all := insert_subset jz sub
  obtain ⟨a,ha,u,hu,v,hv,uv,au,av⟩ := support_J Q.h4 Q.pure Q.cap hy all
    (by rw [card_insert_of_notMem (disjoint_singleton_left.mp dis),sz])
  have pair {p} (hp : p ∈ insert z C) (ap : p ∈ J G x a) :
      A G x p = ({a,y} : Finset (Fin 67)) := by
    have ps := (mem_filter.mp (all hp)).1
    obtain ⟨ne,sa⟩ := mem_erase.mp ha
    have small := Q.anchors ps
    have sub' := insert_subset (mem_A sa ap) (singleton_subset_iff.mpr (mem_A hy (all hp)))
    exact (eq_of_subset_of_card_le sub' (by rw [card_eq_two.mpr ⟨a,y,ne,rfl⟩]; omega)).symm
  have both := (pair hu au).trans (pair hv av).symm
  rcases mem_insert.mp hu with rfl|tu
  · exact ⟨v,(mem_filter.mp av).1,uv,both⟩
  rcases mem_insert.mp hv with rfl|tv
  · exact ⟨u,(mem_filter.mp au).1,uv.symm,both.symm⟩
  exact (unique u tu v tv uv a ha au av).elim

end Quad
end Erdos151.Order67.G11.PureAnchor.Eleven
