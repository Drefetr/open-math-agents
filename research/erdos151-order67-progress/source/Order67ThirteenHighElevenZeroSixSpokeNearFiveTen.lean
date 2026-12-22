import Order67ThirteenHighElevenZeroSixSpokeNoNineSixProfile
import Order67ThirteenHighElevenZeroSixSpokeRetentionCost

/-! The saturated local ten profile retaining five low spokes of a type-(8,6) center. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage)

open Classical in
theorem rank_eleven_six_spoke_no_nine_six_near_five_ten_profile
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hNo : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≤ 5)
    (hvH : v ∈ H) (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hWidth : (J ∩ H).card ≤ 5)
    (hLow : 5 ≤ bareContacts G (J \ H) v) (hRet : 7 ≤ bareContacts G J v) :
    let U := J ∩ H
    let Y := U.filter (fun x => bareDegree G x = 9)
    let X := U.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 6)
    U.card = 5 ∧ Y.card = 3 ∧ X.card = 2 ∧
      (∀ w ∈ H \ J, bareContacts G U w = 2) := by
  intro U Y X
  let Z := U.filter (fun x => bareDegree G x = 8)
  let R := Z.filter (fun x => spokes G H x ≠ 6)
  let d := ∑ x ∈ U, (6 - spokes G H x)
  let E := ∑ x ∈ univ \ J, (bareContacts G J x - 2)
  have hvJ : v ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hvOut : v ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _,hvJ⟩
  have hLoc := rank_eleven_six_spoke_ten_local_of_four_retained_lows c hH hAlpha hSp
    (fun x hx => (hGrade x hx).trans (Nat.le_add_right _ _)) hvH hJ hJ10 (by omega)
  have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc hJ10
  have hCap := c.marked_budget hJ (mem_sdiff.mpr ⟨hvH,hvJ⟩)
  change effective G J + bareContacts G (J \ H) v + spokeDeficit G H J + markedShortage G H J v ≤
    5 * J.card + 2 * H.card + U.card at hCap
  have hd := rank_eleven_six_spoke_deficit (I := J) hSp
  change spokeDeficit G H J = 2 * U.card + d at hd
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + U.card = J.card at hPart
  have hRawCap := c.raw_partition_bound J
  change _ ≤ 5 * (J \ H).card + ∑ x ∈ U, bareDegree G x at hRawCap
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + E at hRaw
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) hvOut
  change bareContacts G J v - 2 ≤ E at hEx
  change U.card ≤ 5 at hWidth
  have hHi := sum_le_sum (s := U) (g := fun _ => 9) (fun x hx => hGrade x (mem_inter.mp hx).2)
  rw [sum_const,smul_eq_mul] at hHi
  have hU5 : U.card = 5 := by omega
  have hFilterY : U.filter (fun x => x ∈ Y) = Y := by ext x; simp [Y]
  have hFilterZ : U.filter (fun x => x ∈ Z) = Z := by ext x; simp [Z]
  have hGradeProfile (x : Fin 67) (hx : x ∈ U) :
      bareDegree G x ≤ 7 + (if x ∈ Y then 2 else 0) + (if x ∈ Z then 1 else 0) := by
    have hb := hGrade x (mem_inter.mp hx).2
    by_cases h9 : bareDegree G x = 9
    · simp [Y,Z,hx,h9]
    by_cases h8 : bareDegree G x = 8
    · simp [Y,Z,hx,h8]
    simp [Y,Z,hx,h9,h8]
    omega
  have hPrecise := sum_le_sum hGradeProfile
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,←sum_filter,←sum_filter,
    hFilterY,hFilterZ,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hPrecise
  have hDis : Disjoint Y Z := disjoint_left.mpr fun x hx hy => by
    have h9 := (mem_filter.mp hx).2
    have h8 := (mem_filter.mp hy).2
    omega
  have hYC := card_le_card (union_subset (filter_subset (fun x => bareDegree G x = 9) U)
    (filter_subset (fun x => bareDegree G x = 8) U))
  change (Y ∪ Z).card ≤ U.card at hYC
  rw [card_union_of_disjoint hDis] at hYC
  have hFilterR : U.filter (fun x => x ∈ R) = R := by ext x; simp [R,Z,and_assoc]
  have hD (x : Fin 67) (hx : x ∈ U) :
      (if x ∈ Y then (1 : ℕ) else 0) + (if x ∈ R then 1 else 0) ≤ 6 - spokes G H x := by
    by_cases hy : x ∈ Y
    · have hs := hNo x (mem_inter.mp hx).2 (mem_filter.mp hy).2
      have hnR : x ∉ R := fun hh => disjoint_left.mp hDis hy (mem_filter.mp hh).1
      simp [hy,hnR]
      omega
    by_cases hR : x ∈ R
    · have hne := (mem_filter.mp hR).2
      have hs := hSp x (mem_inter.mp hx).2
      simp [hy,hR]
      omega
    simp [hy,hR]
  have hDS := sum_le_sum hD
  rw [sum_add_distrib,←sum_filter,←sum_filter,hFilterY,hFilterR,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hDS
  change Y.card + R.card ≤ d at hDS
  have hZX : Z.filter (fun x => ¬spokes G H x ≠ 6) = X := by ext x; simp [X,Z,and_assoc]
  have hXR := card_filter_add_card_filter_not (s := Z) (fun x => spokes G H x ≠ 6)
  change R.card + (Z.filter (fun x => ¬spokes G H x ≠ 6)).card = Z.card at hXR
  rw [hZX] at hXR
  have hY3 : Y.card = 3 := by omega
  refine ⟨hU5,hY3,by omega,?_⟩
  intro w hw
  have hWpart := bareContacts_partition (G := G) (I := J) (H := H) w
  change bareContacts G (J \ H) w + bareContacts G U w = bareContacts G J w at hWpart
  by_cases hEq : w = v
  · subst w
    omega
  have hwOut : w ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hw).2⟩
  have hAbove := single_le_sum (s := (univ \ J).erase v) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hEq,hwOut⟩)
  have hJoin := sum_erase_add (univ \ J) (fun x => bareContacts G J x - 2) hvOut
  change _ + (bareContacts G J v - 2) = E at hJoin
  have hBelow := single_le_sum (s := (H \ J).erase v) (f := fun x => 2 - bareContacts G U x)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hEq,hw⟩)
  change 2 - bareContacts G U w ≤ markedShortage G H J v at hBelow
  omega

#print axioms rank_eleven_six_spoke_no_nine_six_near_five_ten_profile
end Erdos151.Order67
