import Order67ThirteenHighElevenOneNearTen
import Order67ThirteenHighElevenOneLowPurity
import Order67ThirteenHighElevenOneTenThreePure

/-! The near-ten deficit allows at most one high with a nonbare ordinary low edge. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_one_eight_near_ten_nonbare_pair
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u x y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hu : u ∈ isolates G H)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hSp : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 5)
    (hJ : G.IsIndepSet J) (hn : J.card = 10)
    (ht : (J ∩ H).card ≤ 4) (hr : 6 ≤ bareContacts G (J \ H) u)
    (hx : x ∈ J ∩ H) (hy : y ∈ J ∩ H) (hxy : x ≠ y)
    (hBadX : ∃ v ∉ H, G.Adj x v ∧ ¬ Bare G x v)
    (hBadY : ∃ v ∉ H, G.Adj y v ∧ ¬ Bare G y v) : False := by
  let S := J ∩ H
  let U := isolates G H
  let d := fun z => 7 - spokes G H z
  let gap := fun z => 8 + d z - bareDegree G z
  obtain ⟨_,hS4,hB,hδ⟩ := rank_eleven_one_eight_near_ten_budget
    c hH hAlpha hOne hu hGrade hSp hJ hn ht hr
  change S.card = 4 at hS4
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ
    (by omega : 0 < bareContacts G (J \ H) u)
  have hU : U = {u} := eq_of_subset_of_card_le (s := {u}) (t := U)
    (singleton_subset_iff.mpr hu) (by rw [card_singleton]; exact hOne.le) |>.symm
  have hC (z : Fin 67) (hz : z ∈ S) : spokes G H z ≤ 7 := by
    have hzH := (mem_inter.mp hz).2
    have h := c.spokesCap z hzH
    by_contra! h8
    have h8' : spokes G H z = 8 := by omega
    have hMem : z ∈ U := mem_filter.mpr ⟨hzH,h8'⟩
    rw [hU] at hMem
    exact huJ (mem_singleton.mp hMem ▸ (mem_inter.mp hz).1)
  have hPoint (z : Fin 67) (hz : z ∈ S) : bareDegree G z ≤ 8 + d z :=
    rank_eleven_one_eight_pointwise_eight_deficit c hH hAlpha hOne hGrade hSp (mem_inter.mp hz).2
  have hHi : 37 ≤ ∑ z ∈ S, bareDegree G z := by
    have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun z hz => c.lowGrade z (mem_sdiff.mp hz).2)
    rw [sum_const,smul_eq_mul] at hLo
    have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
    rw [sdiff_inter_self_left] at hSplit
    change _ + (∑ z ∈ S, bareDegree G z) = _ at hSplit
    have hCard := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hCard
    omega
  have hSum : (∑ z ∈ S, bareDegree G z) + (∑ z ∈ S, gap z) = 32 + sevenDeficit G H J := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ z ∈ S, (8 + d z) := by
        apply sum_congr rfl
        intro z hz
        have := hPoint z hz
        change bareDegree G z + (8 + d z - bareDegree G z) = _
        omega
      _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,hS4]; rfl
  have hBudget : (∑ z ∈ S, gap z) ≤ 2 := by omega
  have hBad (z : Fin 67) (hz : z ∈ S) (hBad : ∃ v ∉ H, G.Adj z v ∧ ¬ Bare G z v) :
      1 ≤ gap z ∧ (9 ≤ bareDegree G z → 2 ≤ gap z) := by
    obtain ⟨v,hv,hzv,hnB⟩ := hBad
    have hzH := (mem_inter.mp hz).2
    have hCap := hGrade z hzH
    have hSp7 := hC z hz
    have hNot10 : bareDegree G z ≠ 10 := by
      intro h10
      have hc : ¬ 3 ≤ spokes G H z := fun h3 => hnB
        (rank_eleven_one_eight_ten_three_low_pure c hH hAlpha hOne hzH h10 h3 hGrade hSp hv hzv)
      have hG3 : 3 ≤ gap z := by
        change 3 ≤ 8 + (7 - spokes G H z) - bareDegree G z
        omega
      have hh := single_le_sum (s := S) (f := gap) (fun _ _ => Nat.zero_le _) hz
      omega
    by_cases h9 : bareDegree G z = 9
    · have hNot6 : ¬ 6 ≤ spokes G H z := fun h6 => hnB
        (rank_eleven_one_eight_nine_six_or_seven_pure c hH hAlpha hOne hzH h9 h6 hGrade hSp v hzv)
      have hNot5 : spokes G H z ≠ 5 := fun hs => hnB
        (rank_eleven_one_eight_eight_seven_or_nine_five_low_pure c hH hAlpha hOne hzH
          (Or.inr ⟨h9,hs⟩) hGrade hSp hv hzv)
      have hG2 : 2 ≤ gap z := by
        change 2 ≤ 8 + (7 - spokes G H z) - bareDegree G z
        omega
      exact ⟨by omega,fun _ => hG2⟩
    · have hNo87 : ¬ (bareDegree G z = 8 ∧ spokes G H z = 7) := fun h => hnB
        (rank_eleven_one_eight_eight_seven_or_nine_five_low_pure c hH hAlpha hOne hzH
          (Or.inl h) hGrade hSp hv hzv)
      have hG1 : 1 ≤ gap z := by
        change 1 ≤ 8 + (7 - spokes G H z) - bareDegree G z
        omega
      exact ⟨hG1,by omega⟩
  have hOneGrade : 9 ≤ bareDegree G x ∨ 9 ≤ bareDegree G y := by
    by_contra! h
    have hy' : y ∈ S.erase x := mem_erase.mpr ⟨Ne.symm hxy,hy⟩
    have hxEq := sum_erase_add (f := bareDegree G) S hx
    have hyEq := sum_erase_add (f := bareDegree G) (S.erase x) hy'
    have hRest := sum_le_sum (s := (S.erase x).erase y) (g := fun _ => 10) (fun z hz =>
      hGrade z (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hz))).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hy',card_erase_of_mem hx,hS4] at hRest
    omega
  have hPair := sum_le_sum_of_subset_of_nonneg (f := gap)
    (insert_subset hx (singleton_subset_iff.mpr hy)) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using hxy),sum_singleton] at hPair
  change gap x + gap y ≤ (∑ z ∈ S, gap z) at hPair
  obtain ⟨hX1,hX2⟩ := hBad x hx hBadX
  obtain ⟨hY1,hY2⟩ := hBad y hy hBadY
  rcases hOneGrade with h | h
  · have := hX2 h
    omega
  · have := hY2 h
    omega

#print axioms rank_eleven_one_eight_near_ten_nonbare_pair
end Erdos151.Order67
