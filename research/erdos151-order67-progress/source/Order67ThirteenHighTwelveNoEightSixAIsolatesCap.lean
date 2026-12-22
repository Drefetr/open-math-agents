import Order67ThirteenHighTwelveNoEightSixAIsolatesNoCommonHigh

/-! An A edge leaves at most three isolated A highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
noncomputable def sixAIsolates (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Finset (Fin 67) :=
  (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).filter
    (fun v => ∀ z ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7), ¬ G.Adj v z)

open Classical in
theorem rank_twelve_no_eight_six_a_edge_isolates_le_three
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 6)
    (ha : a ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hb : b ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hab : G.Adj a b) : (sixAIsolates G H).card ≤ 3 := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let I := sixAIsolates G H
  let F := fun x => bareRow G x ∩ H
  have hAsub : A ⊆ H := filter_subset _ _
  have hOutside : (H \ A).card = 7 := by
    rw [card_sdiff_of_subset hAsub, hH]
    change A.card = 6 at hA6
    omega
  have hEach : ∀ x ∈ I, (F x).card = 2 := by
    intro x hx
    have hxA := (mem_filter.mp hx).1
    have ht := (mem_filter.mp hxA).2
    have hc := (bare_row_cut (G := G) (H := H) x).1
    change (F x).card + spokes G H x = bareDegree G x at hc
    omega
  have hPair : (I : Set (Fin 67)).PairwiseDisjoint F := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro q hqx hqy
    have hxA := (mem_filter.mp hx).1
    have hyA := (mem_filter.mp hy).1
    have hxIso := (mem_filter.mp hx).2
    have hyIso := (mem_filter.mp hy).2
    have hqx' := (mem_filter.mp (mem_inter.mp hqx).1).2
    have hqy' := (mem_filter.mp (mem_inter.mp hqy).1).2
    exact rank_twelve_no_eight_six_a_isolates_no_common_high c hH hAlpha hSpokes hA6
      ha hb hxA hyA hab hxy hxIso hyIso (mem_inter.mp hqx).2 hqx' hqy'
  have hSub : I.biUnion F ⊆ H \ A := by
    intro q hq
    obtain ⟨x, hx, hqF⟩ := mem_biUnion.mp hq
    have hxIso := (mem_filter.mp hx).2
    have hqBare := (mem_filter.mp (mem_inter.mp hqF).1).2
    exact mem_sdiff.mpr ⟨(mem_inter.mp hqF).2, fun hqA => (hxIso q hqA) hqBare.1⟩
  have hCard := card_le_card hSub
  rw [card_biUnion hPair] at hCard
  have hSum : (∑ x ∈ I, (F x).card) = 2 * I.card := by
    rw [sum_congr rfl hEach, sum_const, smul_eq_mul, Nat.mul_comm]
  rw [hSum, hOutside] at hCard
  change I.card ≤ 3
  omega

#print axioms rank_twelve_no_eight_six_a_edge_isolates_le_three
end Erdos151.Order67
