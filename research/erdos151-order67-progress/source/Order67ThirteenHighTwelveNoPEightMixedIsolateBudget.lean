import Order67ThirteenHighTwelveNoPEightMixedCrossings
import Order67ThirteenHighTwelveNoPEightMixedGrade
import Order67ThirteenHighTwelveNoPMixedHighPartition
import Order67PEmptyLowPuritySuccessors

/-! Any selected isolated eight-spoke high uses the extra grade of the chosen exterior center. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bare_row_cut)
open ThirteenHighThirteen (raw_sum_ge_floor_add_center_excess)

open Classical in
theorem selected_isolates_by_center_grade
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67} (K : EightMixedProbe G H u p)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p) :
    (K.anchors ∩ noPEightIsolates G H).card ≤ bareDegree G p - 9 := by
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  let J := K.anchors
  let S := J ∩ H
  let T := J ∩ X
  let W := J ∩ noPEightIsolates G H
  let k := (J ∩ U).card
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let e := bareDegree G p - 9
  have hpS : p ∈ S := mem_inter.mpr ⟨K.center_selected,hpH⟩
  have hpT : p ∈ T := mem_inter.mpr ⟨K.center_selected,mem_sdiff.mpr ⟨hpH,fun h => hp8 (mem_filter.mp h).2⟩⟩
  have hWidth := (K.exterior_crossing_lower hH h8 huH hu8).1
  change T.card + k = 7 at hWidth
  have hBudget := K.budget
  dsimp only at hBudget
  change 10 + δ + _ + _ ≤ 2 * k at hBudget
  have hKUp : k ≤ 6 := K.count_upper
  have hW (x : Fin 67) (hx : x ∈ W) : x ∈ S ∧ bareDegree G x = 8 := by
    obtain ⟨hxJ,hxI⟩ := mem_inter.mp hx
    obtain ⟨hxU,hx0⟩ := mem_filter.mp hxI
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
    obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) x
    exact ⟨mem_inter.mpr ⟨hxJ,hxH⟩,by omega⟩
  have hCap (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ W then 1 else 0) ≤ 9 + if x = p then e else 0 := by
    by_cases he : x = p
    · subst x
      have hpW : p ∉ W := fun h => hp8 (mem_filter.mp (mem_filter.mp (mem_inter.mp h).2).1).2
      simp only [if_neg hpW,add_zero,if_true,e]
      omega
    · simp only [if_neg he,add_zero]
      by_cases hxW : x ∈ W
      · rw [if_pos hxW,(hW x hxW).2]
      · rw [if_neg hxW,add_zero]
        have hxH := (mem_inter.mp hx).2
        by_cases hx8 : spokes G H x = 8
        · have hB := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxH
          omega
        · have hxT : x ∈ T := mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_sdiff.mpr ⟨hxH,fun h => hx8 (mem_filter.mp h).2⟩⟩
          have hTwo : 2 ≤ T.card := one_lt_card.mpr ⟨x,hxT,p,hpT,he⟩
          have hK5 : k = 5 := by omega
          have hDef := single_le_sum (s := S) (f := fun q => 7 - spokes G H q) (fun _ _ => Nat.zero_le _) hx
          change 7 - spokes G H x ≤ δ at hDef
          have hSp := ctx.spokesCap x hxH
          have hx7 : spokes G H x = 7 := by omega
          have hB := rank_twelve_no_p_eight_mark_grade_le_ten ctx hH hAlpha hP h8 hxH
          have hNot : bareDegree G x ≠ 10 := fun h =>
            rank_twelve_no_p_large_excludes_ten_seven ctx hH hAlpha hP h8.ge hxH h hx7
          omega
  have hSum := sum_le_sum hCap
  have hSumW : (∑ x ∈ S, if x ∈ W then (1 : ℕ) else 0) = W.card := by
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (show W ⊆ S from fun x hx => (hW x hx).1)]
    rfl
  have hSumP : (∑ x ∈ S, if x = p then e else 0) = e := by simp [hpS]
  have hS7 : S.card = 7 := K.width
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,hS7,hSumP,hSumW] at hSum
  have hR := effective_floor_at_local_twelve ctx.fourFree ctx.no14 K.indep
    (ordinary_local_of_maximum_independent K.indep (K.card.trans hAlpha.symm)) K.card
  have hRaw := raw_sum_ge_floor_add_center_excess K.indep K.root_omitted hR
  have hpHit : 0 < bareContacts G S u := card_pos.mpr ⟨p,mem_filter.mpr ⟨hpS,hup⟩⟩
  have hContact := bareContacts_partition (G := G) (I := J) (H := H) u
  change bareContacts G (J \ H) u + bareContacts G S u = bareContacts G J u at hContact
  have hRet : bareContacts G (J \ H) u = 5 := K.retained
  change 84 + (bareContacts G J u - 2) ≤ ∑ x ∈ J, bareDegree G x at hRaw
  have hJsize := (card_sdiff_add_card_inter J H).trans K.card
  change (J \ H).card + S.card = 12 at hJsize
  have hRawCap := ctx.raw_partition_bound J
  change (∑ x ∈ J, bareDegree G x) ≤ 5 * (J \ H).card + ∑ x ∈ S, bareDegree G x at hRawCap
  change W.card ≤ e
  omega

#print axioms selected_isolates_by_center_grade
end Erdos151.Order67.EightMixedProbe
