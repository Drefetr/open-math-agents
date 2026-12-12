import Order67ThirteenHighTenJointDegreeRefinement
import Order67ThirteenHighTenJointExtras

/-! Actual graph inequalities used in the final grade-ten shape checks. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open ElevenHighThirteen (effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card)
open TwelveHighEleven (nonbareOrdinary)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem grade_nine_pure_of_at_most_three_high_bare_contacts (ctx : ManyHigh.Context G H)
    (hAlpha : G.indepNum = 10) (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y)
    (hx9 : bareDegree G x = 9) (hx3 : bareContacts G H x ≤ 3) : PureAt G x := by
  intro y hxy
  by_contra hn
  let A := bareRow G x
  let K : Finset (Fin 67) := {y}
  let J := A ∪ K
  have hK : G.IsIndepSet K := by simp [K]
  have hExtra (z : Fin 67) (hz : z ∈ K) : G.Adj x z ∧ ¬ Bare G x z :=
    (mem_singleton.mp hz).symm ▸ ⟨hxy,hn⟩
  obtain ⟨hJ,hDis⟩ := independent_bare_row_with_extras hK hExtra
  have hN : J.card = 10 := by
    change (A ∪ K).card = 10
    rw [card_union_of_disjoint hDis,show A.card = 9 from (bare_row_card x).trans hx9]
    simp [K]
  have hLoc := ordinary_local_of_maximum_independent hJ (hN.trans hAlpha.symm)
  have hF := (local_nine_or_ten_floors ctx hJ hLoc).2 hN
  change 5 * J.card + 13 ≤ effective G J at hF
  have hxJ : x ∉ J := by
    intro hx
    rcases mem_union.mp hx with hxA | hxK
    · exact (mem_filter.mp hxA).2.1.ne rfl
    · exact hxy.ne (mem_singleton.mp hxK)
  have hr : 9 ≤ bareContacts G J x := by
    rw [← hx9,← bare_row_card]
    exact card_le_card (fun z hz => mem_filter.mpr ⟨mem_union_left _ hz,(mem_filter.mp hz).2⟩)
  have he := single_le_sum (s := univ \ J) (f := fun z => bareContacts G J z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hxJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ z ∈ J, bareDegree G z) = effective G J + ∑ z ∈ univ \ J, (bareContacts G J z - 2) at hRaw
  have hCap := grade_bonus_raw (I := J) ctx hHigh
  let S := A ∩ H
  have hSizeS : S.card ≤ 3 := by
    rw [← (bare_row_cut (G := G) (H := H) x).2] at hx3
    exact hx3
  have hS := sum_le_sum (s := S) (g := fun _ => 5) (f := fun z => bareDegree G z - 5) (fun z _ => by
    have hz := (bare_degree_le_independence_number G z).trans_eq hAlpha
    omega)
  rw [sum_const,smul_eq_mul] at hS
  have hyImp := (nonbare_neighbor_impure_degree hxy hn).1
  have hyN : ∃ z, G.Adj y z ∧ ¬ Bare G y z := by
    unfold PureAt at hyImp
    push Not at hyImp
    obtain ⟨z,hAdj,hNot⟩ := hyImp
    exact ⟨z,hAdj,hNot⟩
  obtain ⟨z,hyz,hyzN⟩ := hyN
  have hz : ({z} : Finset (Fin 67)) ⊆ nonbareOrdinary G y := singleton_subset_iff.mpr
    (mem_filter.mpr ⟨(G.mem_neighborFinset y z).mpr hyz,hyzN⟩)
  have hyGrade := independent_extras_grade_budget hAlpha (show G.IsIndepSet ({z} : Finset (Fin 67)) by simp) hz
  rw [card_singleton] at hyGrade
  have hKsum := sum_le_sum (s := K ∩ H) (g := fun _ => 4) (f := fun z => bareDegree G z - 5) (fun z hz => by
    have hzY : z = y := mem_singleton.mp (mem_inter.mp hz).1
    subst z
    omega)
  rw [sum_const,smul_eq_mul] at hKsum
  have hKone : (K ∩ H).card ≤ 1 := (card_le_card inter_subset_left).trans_eq (card_singleton y)
  have hSplit : J ∩ H = S ∪ (K ∩ H) := by
    ext z
    simp only [J,S,mem_inter,mem_union]
    tauto
  have hD : Disjoint S (K ∩ H) := hDis.mono inter_subset_left inter_subset_left
  have hBound : gradeBonus G H J ≤ 19 := by
    unfold gradeBonus
    rw [hSplit,sum_union hD]
    omega
  omega

#print axioms grade_nine_pure_of_at_most_three_high_bare_contacts
end Erdos151.Order67.RankTenJoint
