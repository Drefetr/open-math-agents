import Order67ThirteenHighTwelveTallPairExcluded
import Order67ThirteenHighTwelveAfterIsolation

/-! Adjoin every eight-spoke mark to the unmarked high part of any independent set. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical

theorem rank_twelve_original_unmarked_width_budget {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum=12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    let M := H.filter fun z => spokes G H z=8
    1 ≤ M.card →
    (∀ I : Finset (Fin 67), G.IsIndepSet I → ((I ∩ H) \ M).card + M.card ≤ 10) ∧
    (∀ x ∈ H, bareContacts G H x + M.card ≤ 10) := by
  intro H M hm
  have h := original_graph_after_isolation hG hc hn ha hm
  have hMH : M ⊆ H := filter_subset _ _
  have hIso (v : Fin 67) (hv : v ∈ M) := (h.1 v (hMH hv) (mem_filter.mp hv).2).1
  have hWidth (I : Finset (Fin 67)) (hi : G.IsIndepSet I) : ((I ∩ H) \ M).card + M.card ≤ 10 := by
    let U := (I ∩ H) \ M
    have hU : U ⊆ H := sdiff_subset.trans inter_subset_right
    have hP : U ∪ M ⊆ H := union_subset hU hMH
    have hInd : G.IsIndepSet ((U ∪ M : Finset (Fin 67)) : Set (Fin 67)) := by
      intro x hx y hy hxy adj
      rcases mem_union.mp hx with hxu | hxm
      · rcases mem_union.mp hy with hyu | hym
        · exact hi (mem_inter.mp (mem_sdiff.mp hxu).1).1 (mem_inter.mp (mem_sdiff.mp hyu).1).1 hxy adj
        · exact hIso y hym x (hU hxu) adj.symm
      · exact hIso x hxm y (hP hy) adj
    have hw := RankTwelveSupport.rank_twelve_original_positive_high_width_le_ten hG hc hn ha hm (U ∪ M) hInd
    have hDis : Disjoint U M := Finset.disjoint_left.mpr (fun _ hr hIn => (mem_sdiff.mp hr).2 hIn)
    rw [inter_eq_left.mpr hP,card_union_of_disjoint hDis] at hw
    exact hw
  refine ⟨hWidth,?_⟩
  intro x hx
  let J := bareRow G x
  let P := H.filter (Bare G x)
  have he : J ∩ H = P := by ext y; simp [J,bareRow,P,and_comm]
  have hDis : Disjoint P M := Finset.disjoint_left.mpr (fun y hy hm =>
    hIso y hm x hx (mem_filter.mp hy).2.1.symm)
  have hw := hWidth J (TwelveHighUpper.bare_row_independent x)
  rw [he,sdiff_eq_left.mpr hDis] at hw
  exact hw

#print axioms rank_twelve_original_unmarked_width_budget
end Erdos151.Order67.AfterIsolation
