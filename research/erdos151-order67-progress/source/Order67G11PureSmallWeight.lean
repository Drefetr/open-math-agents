import Order67G11PureAnchorCapacity
import Order67G11PureTwelve

/-! Charge each outsider with just one anchor twice at that anchor.
Other outsiders are counted once at every incident anchor. -/
namespace Erdos151.Order67.G11.PureAnchor.Small
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

noncomputable def single (G : SimpleGraph V) (x y : V) :=
  (J G x y).filter fun z => (A G x z).card ≤ 1

noncomputable def cost (G : SimpleGraph V) (x y : V) :=
  (J G x y).card + (single G x y).card

variable {G : SimpleGraph V} {x y z : V}

theorem mem_A (hy : y ∈ S G x) (hz : z ∈ J G x y) : y ∈ A G x z :=
  mem_filter.mpr ⟨hy,(mem_filter.mp hz).2⟩

theorem cost_sum (all : ∀ z ∈ Z G x, (A G x z).Nonempty) :
    2 * (Z G x).card ≤ ∑ y ∈ S G x, cost G x y := by
  let f := fun z => 1 + (if (A G x z).card ≤ 1 then 1 else 0)
  have eq (y) : cost G x y = ∑ z ∈ Z G x, if G.Adj y z then f z else 0 := by
    rw [← sum_filter]
    change _ = ∑ z ∈ J G x y, f z
    simp only [f,sum_add_distrib,sum_const,smul_eq_mul,mul_one,cost,single,card_filter]
  simp_rw [eq]
  rw [sum_comm]
  have lb (z) (hz : z ∈ Z G x) : 2 ≤ ∑ y ∈ S G x, if G.Adj y z then f z else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    change 2 ≤ (A G x z).card * f z
    have := card_pos.mpr (all z hz)
    unfold f
    split <;> omega
  simpa only [sum_const,smul_eq_mul,mul_comm] using sum_le_sum lb

private theorem alone (hy : y ∈ S G x) {a} (ha : a ∈ (S G x).erase y)
    (hz : z ∈ J G x a) : z ∉ single G x y := by
  intro e
  obtain ⟨j,small⟩ := mem_filter.mp e
  obtain ⟨ne,sub⟩ := mem_erase.mp ha
  have two : ({a,y} : Finset V) ⊆ A G x z :=
    insert_subset (mem_A sub hz) (singleton_subset_iff.mpr (mem_A hy j))
  have := card_le_card two
  simp [ne] at this
  omega

theorem defect_of_indep (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (hy : y ∈ S G x) {T : Finset V}
    (sub : T ⊆ J G x y \ single G x y) (ind : G.IsIndepSet T) :
    (single G x y).card + T.card ≤ m G x y := by
  let U := single G x y
  have inside : U ∪ T ⊆ J G x y := union_subset (filter_subset _ _) (sub.trans sdiff_subset)
  have dis : Disjoint U T := disjoint_left.mpr fun _ hu ht => (mem_sdiff.mp (sub ht)).2 hu
  by_contra! bad
  obtain ⟨a,ha,u,hu,v,hv,uv,ju,jv⟩ := support_J h4 pure cap hy inside (by
    rw [card_union_of_disjoint dis]
    exact bad)
  exact ind ((mem_union.mp hu).resolve_left (alone hy ha ju))
    ((mem_union.mp hv).resolve_left (alone hy ha jv)) uv.ne uv

theorem nonedge {R : Finset V} (free : TriangleFree G R) (many : 3 ≤ R.card) :
    ∃ a ∈ R, ∃ b ∈ R, a ≠ b ∧ ¬ G.Adj a b := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp many
  by_contra! all
  exact free a ha b hb c hc ⟨all a ha b hb ab,all a ha c hc ac,all b hb c hc bc⟩

theorem pair_independent {a b : V} (no : ¬ G.Adj a b) :
    G.IsIndepSet ({a,b} : Finset V) := by
  intro u hu v hv _ e
  change u ∈ ({a,b} : Finset V) at hu
  change v ∈ ({a,b} : Finset V) at hv
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact e.ne rfl
  · exact no e
  · exact no e.symm
  · exact e.ne rfl

theorem exceptional (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (small : (Z G x).card ≤ 5)
    (hy : y ∈ S G x) (bad : 2*m G x y < cost G x y) :
    (Z G x).card = 5 ∧ m G x y = 2 ∧ J G x y = Z G x ∧ cost G x y = 5 := by
  let R := J G x y \ single G x y
  have num : R.card + (single G x y).card = (J G x y).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have inc : J G x y ⊆ Z G x := filter_subset _ _
  have le := card_le_card inc
  have costEq : cost G x y = (J G x y).card + (single G x y).card := rfl
  have many : 3 ≤ R.card := by
    by_contra! few
    by_cases h : R.Nonempty
    · obtain ⟨a,ha⟩ := h
      have q := defect_of_indep h4 pure cap hy
        (singleton_subset_iff.mpr ha) (by simp [IsIndepSet])
      rw [card_singleton] at q
      omega
    rw [not_nonempty_iff_eq_empty.mp h,card_empty] at num
    have q := defect_of_indep h4 pure cap hy (empty_subset _) (by simp [IsIndepSet])
    omega
  have free : TriangleFree G R := fun a ha b hb c hc =>
    free_J G x y h4 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 c (mem_sdiff.mp hc).1
  obtain ⟨a,ha,b,hb,ne,no⟩ := nonedge free many
  have q := defect_of_indep h4 pure cap hy
    (insert_subset ha (singleton_subset_iff.mpr hb)) (pair_independent no)
  rw [card_eq_two.mpr ⟨a,b,ne,rfl⟩] at q
  exact ⟨by omega,by omega,eq_of_subset_of_card_le inc (by omega),by omega⟩

#print axioms cost_sum
#print axioms exceptional
end Erdos151.Order67.G11.PureAnchor.Small
