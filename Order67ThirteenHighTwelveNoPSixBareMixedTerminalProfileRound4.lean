import Order67ThirteenHighTwelveNoPSixSevenSpokeGradeCapRound4
import Order67ThirteenHighTwelveNoPSixBareMixedTerminalRound4

/-! The two possible marked widths of a bare mixed maximum terminal. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open Classical in
theorem rank_twelve_no_p_six_bare_mixed_terminal_profile_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (huv : Bare G u v)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ12 : J.card = 12)
    (hvJ : v ∈ J) (hWidth : (J ∩ H).card = 7)
    (hR : bareContacts G (J \ H) u = 5)
    (hK : (J ∩ H.filter (fun y => spokes G H y = 8)).card ≤ 5)
    (hD : (∑ x ∈ J ∩ H, (7 - spokes G H x)) + 8 ≤
      2 * (J ∩ H.filter (fun y => spokes G H y = 8)).card) :
    let U := H.filter fun y => spokes G H y = 8
    let δ := ∑ x ∈ J ∩ H, (7 - spokes G H x)
    ((J ∩ U).card = 4 ∨ (J ∩ U).card = 5) ∧
    (∑ x ∈ J, bareDegree G x) ≤ 88 + δ ∧
    (88 ≤ ∑ x ∈ J, bareDegree G x) ∧
    ((J ∩ U).card = 4 → δ = 0 ∧ (∑ x ∈ J, bareDegree G x) = 88 ∧
      ∀ x ∈ J ∩ H, bareDegree G x = 9) := by
  intro U δ
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hF : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal hJ12
  have hCross := bareContacts_partition (G := G) (I := J) (H := H) u
  have hvHit : 0 < bareContacts G (J ∩ H) u := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_inter.mpr ⟨hvJ,hvH⟩,huv⟩⟩
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,huJ⟩)
  have hNeed : 88 ≤ ∑ x ∈ J, bareDegree G x := by omega
  have hEach (x : Fin 67) (hx : x ∈ J ∩ H) :
      bareDegree G x ≤ 9 + (7 - spokes G H x) :=
    rank_twelve_no_p_six_deficit_grade_cap_round4 ctx hH hAlpha hP h6 x (mem_inter.mp hx).2
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hSum
  change (∑ x ∈ J ∩ H, bareDegree G x) ≤ (J ∩ H).card * 9 + δ at hSum
  have hB := ctx.raw_partition_bound J
  have hCut := card_sdiff_add_card_inter J H
  have hUpper : (∑ x ∈ J, bareDegree G x) ≤ 88 + δ := by omega
  change (J ∩ U).card ≤ 5 at hK
  change δ + 8 ≤ 2 * (J ∩ U).card at hD
  refine ⟨by omega,hUpper,hNeed,?_⟩
  intro hk4
  have hd0 : δ = 0 := by omega
  have hRaw88 : (∑ x ∈ J, bareDegree G x) = 88 := by omega
  have hHighEq : (∑ x ∈ J ∩ H, bareDegree G x) = ∑ _x ∈ J ∩ H, (9 : ℕ) := by
    rw [sum_const,smul_eq_mul,hWidth]
    omega
  have hGrade9 (x : Fin 67) (hx : x ∈ J ∩ H) : bareDegree G x ≤ 9 := by
    have hh := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _) hx
    change _ ≤ δ at hh
    have hb := hEach x hx
    omega
  have hAll := (sum_eq_sum_iff_of_le hGrade9).mp hHighEq
  exact ⟨hd0,hRaw88,hAll⟩

#print axioms rank_twelve_no_p_six_bare_mixed_terminal_profile_round4
end Erdos151.Order67
