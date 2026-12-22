import Order67ThirteenHighTwelveNoPTenMixedCenterTwoLeavesRound4
/-! The three disjoint two-leaf stars occupy exactly six eight-spoke highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_ten_mixed_six_leaves_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let F := fun p => U.filter (Bare G p)
    let L := X.biUnion F
    L.card = 6 ∧ (U \ L).card = 4 ∧
      (∀ p ∈ X, (F p).card = 2) ∧
      (∀ p ∈ X, ∀ q ∈ X, p ≠ q → Disjoint (F p) (F q)) := by
  intro U X F L
  have hStruct := rank_twelve_no_p_ten_mixed_high_structure_round4 ctx hH hAlpha hP h10
  change X.card = 3 ∧ _ at hStruct
  have hCenters := rank_twelve_no_p_ten_mixed_center_two_leaves_round4 ctx hH hAlpha hP h10
  have hF2 (p : Fin 67) (hp : p ∈ X) : (F p).card = 2 := hCenters.2 p hp
  have hDis (p : Fin 67) (hp : p ∈ X) (q : Fin 67) (hq : q ∈ X) (hpq : p ≠ q) : Disjoint (F p) (F q) := by
    apply Finset.disjoint_left.mpr
    intro u hup huq
    have huU := (mem_filter.mp hup).1
    have hpu := (mem_filter.mp hup).2
    have hqu := (mem_filter.mp huq).2
    have huP := flipBare hpu
    have huQ := flipBare hqu
    have hpH := (mem_sdiff.mp hp).1
    have hqH := (mem_sdiff.mp hq).1
    have he := (hStruct.2.2 u huU p hpH huP.1).2 q hqH huQ.1
    exact hpq he.symm
  have hLsub : L ⊆ U := by
    intro u hu
    obtain ⟨ p,hp,huF⟩ := mem_biUnion.mp hu
    exact (mem_filter.mp huF).1
  have hL6 : L.card = 6 := by
    change (X.biUnion F).card = 6
    rw [card_biUnion (fun p hp q hq hpq => hDis p hp q hq hpq)]
    calc
      _ = ∑ _p ∈ X, (2 : Nat) := sum_congr rfl (fun p hp => hF2 p hp)
      _ = 6 := by simp [hStruct.1]
  have hM4 : (U \ L).card = 4 := by
    have hh := card_sdiff_add_card_inter U L
    rw [inter_eq_right.mpr hLsub] at hh
    change U.card = 10 at h10
    omega
  exact ⟨ hL6,hM4,hF2,hDis⟩
#print axioms rank_twelve_no_p_ten_mixed_six_leaves_round4
end Erdos151.Order67
