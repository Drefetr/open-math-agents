import Order67ThirteenHighTwelveNoPSixTwoIsolatesFiveTerminalGradesRound4

/-! Two exceptional marks saturate every omitted nonmarked crossing column. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open Classical in
theorem rank_twelve_no_p_six_two_isolates_terminal_crossings_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hTwo : (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card = 2)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (huv : Bare G u v)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ12 : J.card = 12)
    (hvJ : v ∈ J) (hWidth : (J ∩ H).card = 7) (hR : bareContacts G (J \ H) u = 5)
    (hK5 : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5)
    (hD : (∑ x ∈ J ∩ H, (7 - spokes G H x)) + 8 ≤
      2 * (J ∩ H.filter (fun y => spokes G H y = 8)).card) :
    let U := H.filter fun y => spokes G H y = 8
    (∑ x ∈ J ∩ H, (7 - spokes G H x)) = 2 ∧ bareRemainingExcess G H J u = 0 ∧
      (∀ z ∈ (H \ J).erase u, z ∉ U → 2 ≤ bareContacts G (J ∩ H) z) := by
  intro U
  let S := J ∩ H
  let T := J ∩ U
  let Q := S \ T
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hTS : T ⊆ S := inter_subset_inter_left (filter_subset _ _)
  have hQ2 : Q.card = 2 := by
    change (S \ T).card = 2
    rw [card_sdiff_of_subset hTS,hWidth,hK5]
  have hGrades := rank_twelve_no_p_six_two_isolates_five_terminal_grades_round4 ctx hH hAlpha hP h6
    huH hu8 hvH huv hJ hLocal hJ12 hvJ hWidth hR hK5 hD hTwo
  have hQlow (x : Fin 67) (hx : x ∈ Q) : 1 ≤ 7 - spokes G H x := by
    have hh := (hGrades x hx).2
    omega
  have hLow := sum_le_sum hQlow
  rw [sum_const,smul_eq_mul,hQ2] at hLow
  have hSub := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x)
    (show Q ⊆ S from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
  change _ ≤ δ at hSub
  change δ + 8 ≤ 2 * T.card at hD
  change T.card = 5 at hK5
  have hDelta : δ = 2 := by omega
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hF : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal hJ12
  have hMark := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hJ huH huJ hF
  change 84 + U.card + bareContacts G (J \ H) u + δ + bareRemainingExcess G H J u +
    (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) ≤
    5 * J.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * T.card at hMark
  rw [if_pos hu8,show U.card = 6 from h6,hJ12,hR,hDelta,hK5] at hMark
  have hRem : bareRemainingExcess G H J u = 0 := by omega
  have hShort : (∑ y ∈ (H \ J).erase u,
    (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) = 0 := by omega
  refine ⟨hDelta,hRem,?_⟩
  intro z hz hzU
  have hh := single_le_sum (s := (H \ J).erase u)
    (f := fun y => 2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))
    (fun _ _ => Nat.zero_le _) hz
  rw [if_neg hzU] at hh
  omega

#print axioms rank_twelve_no_p_six_two_isolates_terminal_crossings_round4
end Erdos151.Order67
