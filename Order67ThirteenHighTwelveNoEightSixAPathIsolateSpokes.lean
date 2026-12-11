import Order67ThirteenHighTwelveNoEightSixAPathIsolateTerminal

/-! Six isolate spokes avoid both A path endpoints. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
noncomputable def sixAIsolateSpokes (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Finset (Fin 67) :=
  (sixAIsolates G H).biUnion (fun x => bareRow G x ∩ H)

open Classical in
theorem rank_twelve_no_eight_six_a_path_isolate_spokes
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 6)
    (ha : a ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hb : b ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hd : d ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hab : G.Adj a b) (hbd : G.Adj b d) (had : a ≠ d) :
    (sixAIsolateSpokes G H).card = 6 ∧
    sixAIsolateSpokes G H ⊆ H \ (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) ∧
    (∀ q ∈ sixAIsolateSpokes G H, ¬ Bare G a q ∧ ¬ Bare G d q) := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let I := sixAIsolates G H
  let F := fun x => bareRow G x ∩ H
  let W := I.biUnion F
  have hI3 : I.card = 3 := rank_twelve_no_eight_six_a_path_three_isolates c hH hAlpha hSpokes hA6 ha hb hd hab hbd had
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
    exact rank_twelve_no_eight_six_a_isolates_no_common_high c hH hAlpha hSpokes hA6
      ha hb (mem_filter.mp hx).1 (mem_filter.mp hy).1 hab hxy (mem_filter.mp hx).2 (mem_filter.mp hy).2
      (mem_inter.mp hqx).2 (mem_filter.mp (mem_inter.mp hqx).1).2 (mem_filter.mp (mem_inter.mp hqy).1).2
  have hW6 : W.card = 6 := by
    change (I.biUnion F).card = 6
    rw [card_biUnion hPair, sum_congr rfl hEach, sum_const, smul_eq_mul, hI3]
  have hSub : W ⊆ H \ A := by
    intro q hq
    obtain ⟨x, hx, hqF⟩ := mem_biUnion.mp hq
    have hxIso := (mem_filter.mp hx).2
    have hqBare := (mem_filter.mp (mem_inter.mp hqF).1).2
    exact mem_sdiff.mpr ⟨(mem_inter.mp hqF).2, fun hqA => (hxIso q hqA) hqBare.1⟩
  have hAvoid : ∀ q ∈ W, ¬ Bare G a q ∧ ¬ Bare G d q := by
    intro q hq
    obtain ⟨x, hx, hqF⟩ := mem_biUnion.mp hq
    obtain ⟨J, hJ, hJ11, hWidth, hKeep, haJ, hdJ⟩ :=
      rank_twelve_no_eight_six_a_path_isolate_terminal c hH hAlpha hSpokes hA6 ha hb hd hx hab hbd had
    have hqJ : q ∈ J := hKeep hqF
    constructor
    . intro haq; exact (hJ haJ hqJ haq.1.ne) haq.1
    . intro hdq; exact (hJ hdJ hqJ hdq.1.ne) hdq.1
  exact ⟨hW6, hSub, hAvoid⟩

#print axioms rank_twelve_no_eight_six_a_path_isolate_spokes
end Erdos151.Order67
