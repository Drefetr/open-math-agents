import Order67G11PureSmallException
import Order67G11PureSmallFive

/-! If there are five outsiders with total defect five, each outsider
can afford ten neighbours in the private groups. The groups need
at least fifty-one such incidences. -/
namespace Erdos151.Order67.G11.PureAnchor
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

namespace Small
variable {G : SimpleGraph V} {x : V}

theorem group_capacity (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (x z : V) :
    rZ G x z + (A G x z).card +
      (∑ y ∈ S G x, ((P G x y).filter (G.Adj z)).card) ≤ 13 := by
  let F := fun y => (P G x y).filter (G.Adj z)
  let U := (Z G x).filter (G.Adj z)
  have dis : Disjoint U (A G x z) :=
    (disjoint_Z G x).symm.mono (filter_subset _ _) (filter_subset _ _)
  have dis' : Disjoint (U ∪ A G x z) ((S G x).biUnion F) := by
    refine disjoint_left.mpr ?_
    intro p hp h
    obtain ⟨y,hy,f⟩ := mem_biUnion.mp h
    have py := (mem_filter.mp f).1
    rcases mem_union.mp hp with u|a
    · exact disjoint_left.mp (P_disjoint_Z hy) py (mem_filter.mp u).1
    exact disjoint_left.mp (disjoint_P G x y) (mem_filter.mp a).1 py
  have sub : U ∪ A G x z ∪ ((S G x).biUnion F) ⊆ G.neighborFinset z := by
    intro p hp
    apply (G.mem_neighborFinset _ _).mpr
    rcases mem_union.mp hp with u|f
    · rcases mem_union.mp u with z'|a
      · exact (mem_filter.mp z').2
      exact (mem_filter.mp a).2.symm
    obtain ⟨y,_,h⟩ := mem_biUnion.mp f
    exact (mem_filter.mp h).2
  have bound := (card_le_card sub).trans
    (cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z))
  rw [card_union_of_disjoint dis',card_union_of_disjoint dis,
    card_biUnion (fun y hy a _ ne => (P_disjoint hy ne).mono (filter_subset _ _) (filter_subset _ _))] at bound
  exact bound

theorem Five.impossible (H : Five G x) : False := by
  have lower (y) (hy : y ∈ S G x) : 6 ≤ spent G x y + 3 * m G x y := by
    by_cases zero : m G x y = 0
    · have := H.first H.cycle H.separated (mem_filter.mpr ⟨hy,zero⟩)
      omega
    by_cases one : m G x y = 1
    · have := H.second H.cycle hy one
      omega
    omega
  have demand := sum_le_sum lower
  rw [sum_const,smul_eq_mul,card_S,H.d,sum_add_distrib,← mul_sum,H.l] at demand
  have upper (z) (hz : z ∈ Z G x) : (∑ y ∈ S G x, hits G x y z) ≤ 10 := by
    have le := group_capacity H.h4 H.cap x z
    rw [H.cycle_degree H.cycle hz] at le
    have := card_pos.mpr (H.touch z hz)
    unfold hits
    omega
  have supply := sum_le_sum upper
  rw [sum_const,smul_eq_mul,H.five,sum_comm] at supply
  unfold spent at demand
  omega

#print axioms Five.impossible
end Small

theorem small_defect {G : SimpleGraph V} {x : V}
    (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 11)
    (small : (Z G x).card ≤ 5) :
    2*(Z G x).card ≤ (∑ y ∈ S G x, m G x y) + 4 := by
  by_contra! bad
  have := full_plus_defect G x
  have touch : ∀ z ∈ Z G x, (A G x z).Nonempty :=
    fun _ hz => A_nonempty spare pure cap (by omega) (by omega) hz
  have lb := Small.cost_sum touch
  by_cases h : Small.Regular G x
  · have hi := sum_le_sum h
    rw [← mul_sum] at hi
    exact Small.Five.impossible ⟨h4,cap,pure,d,by omega,by omega,touch⟩
  unfold Small.Regular at h
  push Not at h
  obtain ⟨y,hy,err⟩ := h
  obtain ⟨five,_,_,_⟩ := Small.exceptional h4 pure cap small hy err
  have main : (∑ y ∈ S G x, m G x y) = 5 := by
    have lo := small_defect_five h4 cap spare pure d small
    omega
  exact Small.Five.impossible ⟨h4,cap,pure,d,five,main,touch⟩

#print axioms small_defect
end Erdos151.Order67.G11.PureAnchor
