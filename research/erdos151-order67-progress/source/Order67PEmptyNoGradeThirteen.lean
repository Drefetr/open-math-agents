import Order67PEmptyConeTerminal
import Order67PEmptyMarkedUBudget

/-! The empty-P cone excludes bare degree thirteen. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit)
open TwelveHighUpper (eightTenHighs bare_row_card bare_row_independent)

open Classical in
theorem noP_bare_grade_ne_thirteen
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) {u : Fin 67} (hu : u ∈ H) :
    bareDegree G u ≠ 13 := by
  intro hb
  let c := spokes G H u
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G u
  have hc4 : c ≤ 4 := by
    have hEnv := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hu
    change bareDegree G u + c ≤ 17 at hEnv
    omega
  have huU : u ∉ U := fun h => by
    have he : c = 8 := (mem_filter.mp h).2
    omega
  have hA13 : A.card = 13 := (bare_row_card u).trans hb
  have hAI : G.IsIndepSet A := bare_row_independent u
  have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have ht : (A ∩ H).card + c = 13 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + c = bareDegree G u at h
    omega
  have hRetain : bareContacts G (A \ H) u = c := by
    change ((A \ H).filter (Bare G u)).card = c
    rw [filter_eq_self.mpr (show ∀ x ∈ A \ H, Bare G u x from
      fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2)]
    have hPart := card_sdiff_add_card_inter A H
    omega
  have hFloorA : 95 ≤ effective G A := effective_floor_at_independent_thirteen hNo14 hAI hA13
  have hBudget := bare_terminal_remaining_excess_cap hAI hu huA
    (fun x hx => hLow x (mem_sdiff.mp hx).2)
    (fun x hx => hSpokes x (mem_inter.mp hx).2) hFloorA
  change 95 + bareContacts G (A \ H) u + spokeDeficit G H A + _ + _ ≤
    5 * A.card + (A ∩ H).card + 2 * H.card at hBudget
  have hNonU : ((A ∩ H) \ U).card ≤ spokeDeficit G H A := by
    let D := (A ∩ H) \ U
    have h1 : D.card ≤ ∑ x ∈ D, (8 - spokes G H x) := by
      calc
        _ = ∑ _x ∈ D, (1 : ℕ) := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro x hx
          obtain ⟨hxS, hxU⟩ := mem_sdiff.mp hx
          have hxH := (mem_inter.mp hxS).2
          have hs := hSpokes x hxH
          have hne : spokes G H x ≠ 8 := fun e => hxU (mem_filter.mpr ⟨hxH,e⟩)
          omega
    exact h1.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _))
  have hSelect : (A ∩ H) ∩ U = A ∩ U := by
    ext x
    simp only [U, mem_filter, mem_inter]
    tauto
  have hAPart := card_sdiff_add_card_inter (A ∩ H) U
  rw [hSelect] at hAPart
  have hK0 : 4 + c ≤ (A ∩ U).card := by omega
  have hCount : 4 + c ≤ U.card := hK0.trans (card_le_card inter_subset_right)
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (A ∩ U).card)
  obtain ⟨hvA, hvU⟩ := mem_inter.mp hv
  obtain ⟨hvH, hv8⟩ := mem_filter.mp hvU
  have huv : Bare G u v := (mem_filter.mp hvA).2
  have hvu : Bare G v u :=
    ⟨huv.1.symm, fun ⟨z, hzv, hzu⟩ => huv.2 ⟨z, hzu, hzv⟩⟩
  obtain ⟨J, hJ, hLocal, huJ, hvJ, hn10, hn13, htJ, hrJ⟩ :=
    noP_eight_spoke_cone_terminal_keeps_high hG hNo14 hH hLow hSpokes hAlpha hP
      hvH hv8 hu hvu.1
  let k := (J ∩ U).card
  let r := bareContacts G (J \ H) v
  have hk : k + 1 ≤ c := by
    have hSub : insert u (J ∩ U) ⊆ H \ A := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_sdiff.mpr ⟨hu, huA⟩
      · obtain ⟨hxJ, hxU⟩ := mem_inter.mp hx
        refine mem_sdiff.mpr ⟨(mem_filter.mp hxU).1, ?_⟩
        intro hxA
        have hEdge := (mem_filter.mp hxA).2.1
        exact hJ huJ hxJ hEdge.ne hEdge
    have hCard := card_le_card hSub
    have huNot : u ∉ J ∩ U := fun h => huU (mem_inter.mp h).2
    rw [card_insert_of_notMem huNot] at hCard
    have hPart := card_sdiff_add_card_inter H A
    rw [inter_comm H A] at hPart
    change k + 1 ≤ c
    omega
  have hδ : 7 - c ≤ ∑ x ∈ J ∩ H, (7 - spokes G H x) :=
    single_le_sum (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨huJ, hu⟩)
  have hMarked (f : ℕ) (hf : f ≤ effective G J) :
      f + U.card + r + (7 - c) ≤ 5 * J.card + 27 + 2 * k := by
    have h := noP_marked_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP
      hJ hvH hv8 hvJ hf
    change f + U.card + r + (∑ x ∈ J ∩ H, (7 - spokes G H x)) + _ ≤
      5 * J.card + 27 + 2 * k at h
    omega
  change 17 ≤ J.card + r at hrJ
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h
  · have hFloor : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    have hM := hMarked 63 hFloor
    have hk2 : 2 ≤ k := by omega
    let S := J ∩ H
    have hSub : insert u (J ∩ U) ⊆ S := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_inter.mpr ⟨huJ, hu⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_filter.mp (mem_inter.mp hx).2).1⟩
    have huNot : u ∉ J ∩ U := fun h => huU (mem_inter.mp h).2
    have hCard := card_le_card hSub
    rw [card_insert_of_notMem huNot] at hCard
    change k + 1 ≤ S.card at hCard
    have hWidth : S.card ≤ 3 := by change (J ∩ H).card ≤ 3; omega
    have hEq : insert u (J ∩ U) = S := eq_of_subset_of_card_le hSub (by
      rw [card_insert_of_notMem huNot]
      change S.card ≤ k + 1
      omega)
    have hLowSum := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul] at hLowSum
    have hPart := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hPart
    have hNine (x : Fin 67) (hx : x ∈ J ∩ U) : bareDegree G x ≤ 9 := by
      obtain ⟨hxH, hx8⟩ := mem_filter.mp (mem_inter.mp hx).2
      exact noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hxH hx8
    have hNineSum := sum_le_sum hNine
    rw [sum_const, smul_eq_mul] at hNineSum
    change _ ≤ k * 9 at hNineSum
    have hS := sum_insert (f := bareDegree G) huNot
    rw [hEq, hb] at hS
    have hRaw := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    rw [sdiff_inter_self_left] at hRaw
    change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hRaw
    have hCenter := cone_terminal_raw_ge_floor_add_retained hJ hvJ (mem_inter.mpr ⟨huJ,hu⟩)
      hvu hFloor
    change 63 + (r - 1) ≤ ∑ x ∈ J, bareDegree G x at hCenter
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have := hMarked 74 hf
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have := hMarked 84 hf
    omega
  · have hf : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ h
    have := hMarked 95 hf
    omega

#print axioms noP_bare_grade_ne_thirteen

end Erdos151.Order67.ThirteenHighThirteen
