import Order67PEmptyFourTenSevenTerminal

/-! No grade-ten seven-spoke high in the four-hub case without a bare mixed edge. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_four_no_mixed_no_ten_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ Bare G u v)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7)
    (hb : bareDegree G u = 10) : False := by
  let U := H.filter fun y => spokes G H y = 8
  obtain ⟨J,_,hJ,_,h12,ht,hUJ,_,hB,_,hd⟩ :=
    noP_four_ten_seven_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu7 hb
  let S := J ∩ H
  let d := ∑ x ∈ S, (7 - spokes G H x)
  have hUI : G.IsIndepSet U := hJ.mono hUJ
  have hCap (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ U then 2 else 0) ≤ 10 + (7 - spokes G H x) := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxU : x ∈ U
    · have hx8 := (mem_filter.mp hxU).2
      have he : H.filter (Bare G x) = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => by
        obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
        by_cases hyU : y ∈ U
        · exact hUI hxU hyU hxy.1.ne hxy.1
        · exact hNoMixed x hxH hx8 y hyH (fun hh => hyU (mem_filter.mpr ⟨hyH,hh⟩)) hxy
      have hZero : bareContacts G H x = 0 := by
        change (H.filter (Bare G x)).card = 0
        rw [he,card_empty]
      obtain ⟨_,hCut⟩ := bare_row_cut (G := G) (H := H) x
      simp [hxU,hx8]
      omega
    · have h17 := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hxH
      simp [hxU]
      omega
  have hEq : S.filter (fun x => x ∈ U) = U := by
    ext x
    constructor
    · exact fun h => (mem_filter.mp h).2
    · intro hx
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hUJ hx,(mem_filter.mp hx).1⟩,hx⟩
  have hSum := sum_le_sum hCap
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,hEq,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hSum
  change (∑ x ∈ S, bareDegree G x) + U.card * 2 ≤ S.card * 10 + d at hSum
  have hL := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hL
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) =
    (∑ x ∈ J, bareDegree G x) at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  change S.card = 7 at ht
  change d ≤ 1 at hd
  have h4 : U.card = 4 := hCount
  omega

#print axioms noP_four_no_mixed_no_ten_seven
end Erdos151.Order67.ThirteenHighThirteen