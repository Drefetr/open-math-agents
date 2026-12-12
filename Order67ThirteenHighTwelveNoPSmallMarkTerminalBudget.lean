import Order67ThirteenHighTwelveTerminalIdentity
import Order67ThirteenHighTwelveNoPGradeNineCone
import Order67ThirteenHighTwelveNoPMarked

/-! Incidences and purity at the actual seven-high terminal. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (effective lows spokes)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_p_grade_nine_marked_edge_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 12)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu8 : spokes G H u = 8) (hv : v ∈ H) (huv : Bare G u v) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 12 ∧
      (J ∩ H).card = 7 ∧ u ∉ J ∧ v ∈ J ∧ bareContacts G (J \ H) u = 5 ∧
      (∀ x ∈ J ∩ H, bareDegree G x = 9) ∧
      (∀ x ∉ J, x ≠ u → bareContacts G J x ≤ 2) := by
  obtain ⟨J,hJ,hLocal,hn,hw,hvJ,hr,_⟩ := GradeNineCone.missed_row_terminal ctx hAlpha hGrade hu8 hv
    (fun l hl hvl => huv.2 ⟨l,(mem_filter.mp hl).2.1.symm,hvl.symm⟩)
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hV : 0 < bareContacts G (J ∩ H) u :=
    card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_inter.mpr ⟨hvJ,hv⟩,huv⟩⟩
  have hp := bareContacts_partition (G := G) (I := J) (H := H) u
  obtain ⟨_,hGd,hCap⟩ := GradeNineCone.saturated_other_columns ctx hGrade hJ hLocal hn hw huJ
    (by omega : 6 ≤ bareContacts G J u)
  exact ⟨J,hJ,hLocal,hn,hw,huJ,hvJ,hr,hGd,hCap⟩

open Classical in
theorem rank_twelve_no_p_small_mark_terminal_incidence
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hn : J.card = 12)
    (hw : (J ∩ H).card = 7) (hr : bareContacts G (J \ H) u = 5) :
    let U := H.filter fun x => spokes G H x = 8
    let k := (J ∩ U).card
    let δ := ∑ x ∈ J ∩ H, (7 - spokes G H x)
    (J \ H ⊆ (lows H).filter (Bare G u)) ∧ (J \ H).card = 5 ∧ k + 1 ≤ U.card ∧
    U.card + 2 + δ ≤ 2 * k ∧
    3 + δ + (∑ l ∈ J \ H, (bareContacts G H l - 1)) ≤ k := by
  intro U k δ
  let L := J \ H
  have hPart := card_sdiff_add_card_inter J H
  have hL5 : L.card = 5 := by change L.card + (J ∩ H).card = J.card at hPart; omega
  have hEq : L.filter (Bare G u) = L := eq_of_subset_of_card_le (filter_subset _ _)
    (by change L.card ≤ bareContacts G (J \ H) u; omega)
  have hL (l : Fin 67) (hl : l ∈ L) : l ∈ (lows H).filter (Bare G u) := by
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hl).2⟩,?_⟩
    exact (mem_filter.mp (hEq.symm ▸ hl)).2
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal hn
  have hSub : insert u (J ∩ U) ⊆ U := insert_subset (mem_filter.mpr ⟨hu,hu8⟩) inter_subset_right
  have hSize := card_le_card hSub
  rw [card_insert_of_notMem (fun h => huJ (mem_inter.mp h).1)] at hSize
  have hMark := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hJ hu huJ hFloor
  change 84 + U.card + bareContacts G (J \ H) u + δ + _ + _ ≤
    5 * J.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * k at hMark
  rw [if_pos hu8,hn,hr] at hMark
  have hIdentity := TerminalIdentity.twelve hJ (fun l hl => ctx.lowGrade l (mem_sdiff.mp hl).2)
    (fun x hx => ctx.spokesCap x (mem_inter.mp hx).2) hH hn hFloor
  change (TerminalIdentity.credit G J - 84) + (∑ l ∈ L, bareContacts G H l) +
    TerminalIdentity.slack G H J 5 + δ = 2 + k at hIdentity
  have hOne (l : Fin 67) (hl : l ∈ L) : bareContacts G H l = (bareContacts G H l - 1) + 1 := by
    have hPos : 0 < bareContacts G H l :=
      card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,flipBare (mem_filter.mp (hL l hl)).2⟩⟩
    omega
  rw [sum_congr rfl hOne,sum_add_distrib,sum_const,smul_eq_mul,mul_one,hL5] at hIdentity
  refine ⟨hL,hL5,hSize,by omega,?_⟩
  change 3 + δ + (∑ l ∈ L, (bareContacts G H l - 1)) ≤ k
  omega

open Classical in
theorem rank_twelve_no_p_grade_nine_terminal_purity_budget
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hw : (J ∩ H).card = 7) (hb : ∀ x ∈ J ∩ H, bareDegree G x = 9) :
    7 ≤ ((J ∩ H).filter (PureAt G)).card + ∑ x ∈ J ∩ H, (7 - spokes G H x) := by
  have hEach (x : Fin 67) (hx : x ∈ J ∩ H) :
      1 ≤ (if PureAt G x then 1 else 0) + (7 - spokes G H x) := by
    have hxH := (mem_inter.mp hx).2
    have hxC := ctx.spokesCap x hxH
    have hx9 := hb x hx
    by_cases hx8 : spokes G H x = 8
    · obtain ⟨hCut,hEq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
      rw [hEq] at hCut
      obtain ⟨p,hp⟩ := card_pos.mp (show 0 < bareContacts G H x by omega)
      obtain ⟨hpH,hxp⟩ := mem_filter.mp hp
      have hpure := no_p_mixed_leaf_pure ctx hH hAlpha hP hpH
        (show x ∈ noPMixedLeaves G H p from mem_filter.mpr ⟨mem_filter.mpr ⟨hxH,hx8⟩,flipBare hxp⟩)
      simp [hpure,hx8]
    · by_cases hx7 : spokes G H x = 7
      · have hpure := rank_twelve_no_p_ten_mixed_nine_seven_pure_round4 ctx hAlpha hGrade hx9 hx7
        simp [hpure,hx7]
      · omega
  have h := sum_le_sum hEach
  rw [sum_const,smul_eq_mul,mul_one,hw,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at h
  exact h

#print axioms rank_twelve_no_p_grade_nine_marked_edge_terminal
#print axioms rank_twelve_no_p_small_mark_terminal_incidence
#print axioms rank_twelve_no_p_grade_nine_terminal_purity_budget
end Erdos151.Order67
