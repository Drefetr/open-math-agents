import Order67ThirteenHighElevenFourRaw
import Order67ThirteenHighElevenIsolatedBudget
import Order67ThirteenHighElevenFourNoNineSeven
import Order67ThirteenHighElevenFourNoTenFive
import Order67ThirteenHighElevenFourNearSpokeNoSuccessor
import Order67ThirteenHighElevenFourNearTerminalXI

/-! No local near-spoke terminal at independence eleven with exactly four hubs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_four_eights_no_near_terminal
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (isolates G H).card = 4) (hu : u ∈ isolates G H)
    (hJ : G.IsIndepSet J) (hLoc : OrdinaryLocal G J)
    (hn : 9 ≤ J.card) (hRet : 16 ≤ J.card + bareContacts G (J \ H) u)
    (hWidth : (J ∩ H).card + 16 ≤ 2 * J.card) : False := by
  let A := isolates G H
  let S := J ∩ H
  let V := J ∩ A
  let r := bareContacts G (J \ H) u
  let B := ∑ x ∈ J, bareDegree G x
  have hIso (x : Fin 67) (hx : x ∈ A) (y : Fin 67) (hy : y ∈ H) : ¬ G.Adj x y :=
    rank_eleven_four_eights_high_isolation c hH hAlpha hMany x hx y hy
  change 16 ≤ J.card + r at hRet
  have hN11 := hJ.card_le_indepNum.trans_eq hAlpha
  have hCards : (J \ H).card + S.card = J.card := by
    have h := card_sdiff_add_card_inter J H
    simpa [S] using h
  have hrpos : 0 < r := by omega
  have huJ : u ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by simpa [r] using hrpos)
  have hMarked := rank_eleven_isolated_marked_budget c hH hIso hJ
    (mem_sdiff.mpr ⟨(mem_filter.mp hu).1,huJ⟩)
  rw [if_pos hu,hMany] at hMarked
  change effective G J + r + sevenDeficit G H J + 8 ≤
    5 * J.card + 26 + 3 * V.card + 2 at hMarked
  have hCenter : effective G J + (r - 2) ≤ B := by
    have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
    have hMono : r ≤ bareContacts G J u := card_le_card (filter_subset_filter _ sdiff_subset)
    have hh := bareDegree_sum_eq_effective_add_excess hJ
    change B = effective G J + ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hh
    omega
  change effective G J + (r - 2) ≤ ∑ x ∈ J, bareDegree G x at hCenter
  change S.card + 16 ≤ 2 * J.card at hWidth
  have hSizes : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 := by omega
  rcases hSizes with h9 | h10 | h11
  · have hFloor : 52 ≤ effective G J :=
      effective_floor_at_local_nine c.fourFree c.no14 hJ hLoc h9
    have hS : S.card ≤ 2 := by omega
    have hLow := sum_le_sum (s := J \ H) (g := fun _ => 5)
      (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul] at hLow
    change (∑ x ∈ J \ H, bareDegree G x) ≤ (J \ H).card * 5 at hLow
    have hHighGrade (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 10 := by
      have hNot11 := rank_eleven_four_eights_no_bare_degree_eleven c hH hAlpha hMany
        (mem_inter.mp hx).2
      have hBound := (bare_degree_le_independence_number G x).trans_eq hAlpha
      omega
    have hHigh := sum_le_sum (s := S) (g := fun _ => 10) hHighGrade
    rw [sum_const, smul_eq_mul] at hHigh
    change (∑ x ∈ S, bareDegree G x) ≤ S.card * 10 at hHigh
    have hSum := sum_sdiff (f := bareDegree G)
      (inter_subset_left : J ∩ H ⊆ J)
    have hDiff : J \ (J ∩ H) = J \ H := by ext x; simp
    rw [hDiff] at hSum
    change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSum
    have hr : 7 ≤ r := by omega
    omega
  · have hFloor : 63 ≤ effective G J :=
      effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc h10
    have hS : S.card ≤ 4 := by omega
    have hr : 6 ≤ r := by omega
    have hDelta : sevenDeficit G H J ≤ 1 + 3 * V.card := by omega
    let P := S.filter (fun x => bareDegree G x = 10)
    have hRaw := rank_eleven_four_eights_raw_discount c hH hAlpha hMany (J := J)
    rcases hRaw with ⟨hRawCap,hTwoP,_⟩
    change B + V.card ≤ 5 * J.card + 4 * S.card + P.card at hRawCap
    have hPDef : 3 * P.card ≤ sevenDeficit G H J := by
      have hPsub : P ⊆ S := filter_subset _ _
      have hRows := sum_le_sum (s := P) (f := fun _ => 3)
        (g := fun x => 7 - spokes G H x)
        (by
          intro x hx
          have hx10 := (mem_filter.mp hx).2
          have hxH := (mem_inter.mp (mem_filter.mp hx).1).2
          have hs := rank_eleven_four_eights_grade_ten_spokes_le_four
            c hH hAlpha hMany hxH hx10
          omega)
      rw [sum_const, smul_eq_mul] at hRows
      have hSub := sum_le_sum_of_subset_of_nonneg
        (f := fun x => 7 - spokes G H x) hPsub (fun _ _ _ => Nat.zero_le _)
      change (∑ x ∈ P, (7 - spokes G H x)) ≤ sevenDeficit G H J at hSub
      omega
    have hBcap : B + V.card ≤ 66 + P.card := by
      have hEq : J.card = 10 := h10
      have hSize : 5 * J.card + 4 * S.card ≤ 66 := by omega
      omega
    have hPlo : 1 + V.card ≤ P.card := by
      have hBfloor : 67 ≤ ∑ x ∈ J, bareDegree G x := by omega
      omega
    omega
  · have hTenCap : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 4 := by
      intro x hx hx10
      exact rank_eleven_four_eights_grade_ten_spokes_le_four
        c hH hAlpha hMany hx hx10
    have hRetFive : 5 ≤ bareContacts G (J \ H) u := by omega
    have hWidthSix : S.card ≤ 6 := by omega
    have huOmit : u ∈ isolates G H \ J := mem_sdiff.mpr ⟨hu,huJ⟩
    exact rank_eleven_four_near_terminal_eleven_false c hH hAlpha hMany hTenCap huOmit
      hJ h11 hWidthSix hRetFive

#print axioms rank_eleven_four_eights_no_near_terminal
end Erdos151.Order67
