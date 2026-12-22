import Order67ThirteenHighTwelveSevenSpokeNoElevenSixRoot
import Order67BarePacking
import Order67ManyHighUpperGrades

/-! The original-graph grade/spoke cap in the at-most-five-mark case. -/
namespace Erdos151.Order67.SevenSpokes

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bareRow bare_row_cut)
open Erdos151.Order67 (sum_bareContacts_comm)
open LocalEndpoint
open LocalEndpoint.Endpoint
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem no_ten_seven_root
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hMarks5 : (H.filter (fun z => spokes G H z = 8)).card ≤ 5)
    (hNoEleven : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≠ 6)
    (hNoFullFive : ∀ (x u : Fin 67), x ∈ H → bareDegree G x = 10 → spokes G H x = 7 →
      u ∈ H → spokes G H u = 8 → Bare G u x →
      ∀ e : Endpoint G H (bareRow G x), e.J.card = 12 → e.width = 7 →
        e.marks.card = 5 → e.markCount = 5 → False)
    {x : Fin 67} (hxH : x ∈ H) (hx10 : bareDegree G x = 10)
    (hx7 : spokes G H x = 7) : False := by
  obtain ⟨e,he12,heWidth,hRaw90,hProfile⟩ :=
    exists_ten_seven_endpoint_profile ctx hH hAlpha hP hxH hx10 hx7
  let S := e.J ∩ H
  let Old := bareRow G x ∩ H
  let T := S.filter (fun z => bareDegree G z = 10 ∧ spokes G H z = 7)
  let O := e.marks \ e.J
  have hm : e.marks.card ≤ 5 := by simpa [Endpoint.marks] using hMarks5
  have hRowCard : Old.card = 3 := by
    have hc := (bare_row_cut (G := G) (H := H) x).1
    change Old.card + spokes G H x = bareDegree G x at hc
    omega
  have hSteps : e.steps = 2 := by
    have hs := e.size
    have hr := (TwelveHighUpper.bare_row_card (G := G) x).trans hx10
    rw [he12,hr] at hs
    omega
  have hOld : Old ⊆ e.J := by
    have hg := e.high_growth
    change e.width + (Old \ e.J).card ≤ Old.card + 2 * e.steps at hg
    rw [heWidth,hRowCard,hSteps] at hg
    have hLost : (Old \ e.J).card = 0 := by omega
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
  have hSCard : S.card = 7 := by simpa [S,Endpoint.width] using heWidth
  have hKle : e.markCount ≤ e.marks.card := card_le_card inter_subset_right
  have hEnvelope : ∀ z ∈ S,
      (bareDegree G z = 10 ∧ spokes G H z = 7) ∨
        bareDegree G z ≤ 9 + (7 - spokes G H z) := by
    intro z hz
    have hzH := (mem_inter.mp hz).2
    have hCap := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hzH
    have hSp := ctx.spokesCap z hzH
    by_cases hz7 : spokes G H z = 7
    · by_cases hz10 : bareDegree G z = 10
      · exact Or.inl ⟨hz10,hz7⟩
      · right
        have hb : bareDegree G z ≤ 9 := by omega
        simpa [hz7] using hb
    · by_cases hz8 : spokes G H z = 8
      · right
        have hb : bareDegree G z ≤ 9 := by rw [hz8] at hCap; omega
        simpa [hz8] using hb
      · have hc7 : spokes G H z ≤ 6 := by omega
        by_cases hz6 : spokes G H z = 6
        · have hb11 : bareDegree G z ≤ 11 := by rw [hz6] at hCap; omega
          have hb10 : bareDegree G z ≤ 10 := by
            by_contra hgt
            have hb11eq : bareDegree G z = 11 := by omega
            exact (hNoEleven z hzH hb11eq) hz6
          right
          rw [hz6]
          omega
        · have hc5 : spokes G H z ≤ 5 := by omega
          by_cases hz5 : spokes G H z = 5
          · have hb12 : bareDegree G z ≤ 11 := by
              by_contra hgt
              have hb12eq : bareDegree G z = 12 := by rw [hz5] at hCap; omega
              have hFour := rank_twelve_no_p_degree_twelve_spokes_le_four ctx hH hAlpha hP hzH hb12eq
              omega
            right
            rw [hz5]
            omega
          · have hc4 : spokes G H z ≤ 4 := by omega
            have hb : bareDegree G z ≤ G.indepNum := bare_degree_le_independence_number G z
            right
            have hz4 : spokes G H z ≤ 4 := by omega
            omega
  have hRawBound : e.raw ≤ 88 + e.deficit + T.card := by
    have hLow : (∑ z ∈ e.J \ H, bareDegree G z) ≤ 5 * (e.J \ H).card := by
      calc
        _ ≤ ∑ z ∈ e.J \ H, (5 : ℕ) := by
          apply sum_le_sum
          intro z hz
          exact ctx.lowGrade z (mem_sdiff.mp hz).2
        _ = 5 * (e.J \ H).card := by simp [Nat.mul_comm]
    have hGrade : ∀ z ∈ S,
        bareDegree G z ≤ 9 + (7 - spokes G H z) + (if z ∈ T then 1 else 0) := by
      intro z hz
      by_cases hzt : z ∈ T
      · have hz10 := (mem_filter.mp hzt).2.1
        have hz7 := (mem_filter.mp hzt).2.2
        rw [hz10,hz7]
        simp [hzt]
      · have hEnv := hEnvelope z hz
        rcases hEnv with ⟨hz10,hz7⟩ | hzCap
        · exact False.elim (hzt (mem_filter.mpr ⟨hz,⟨hz10,hz7⟩⟩))
        · simpa [hzt] using hzCap
    have hHigh : (∑ z ∈ S, bareDegree G z) ≤
        9 * S.card + e.deficit + T.card := by
      have hp := sum_le_sum (s := S) hGrade
      have hDef : (∑ z ∈ S, (7 - spokes G H z)) = e.deficit := by
        simp [S,Endpoint.deficit]
      have hTsum : (∑ z ∈ S, (if z ∈ T then 1 else 0)) = T.card := by
        rw [← sum_filter]
        have hfilter : S.filter (fun z => z ∈ T) = T := by
          ext z
          simp [T]
        rw [hfilter]
        simp
      rw [sum_add_distrib,sum_add_distrib,hDef,hTsum,sum_const,smul_eq_mul] at hp
      omega
    have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ e.J from inter_subset_left)
    change (∑ z ∈ e.J \ (e.J ∩ H), bareDegree G z) +
      (∑ z ∈ S, bareDegree G z) = e.raw at hSplit
    rw [sdiff_inter_self_left] at hSplit
    have hCard : (e.J \ H).card + S.card = e.J.card := by
      simpa [S] using card_sdiff_add_card_inter e.J H
    have hLowCard : (e.J \ H).card = 5 := by rw [he12,hSCard] at hCard; omega
    calc
      e.raw = (∑ z ∈ e.J \ H, bareDegree G z) + (∑ z ∈ S, bareDegree G z) := hSplit.symm
      _ ≤ 5 * (e.J \ H).card + (9 * S.card + e.deficit + T.card) := Nat.add_le_add hLow hHigh
      _ = 88 + e.deficit + T.card := by rw [hLowCard,hSCard]; omega
  have hNoInactive : ∀ y ∈ H, bareDegree G y = 10 → spokes G H y = 7 →
      ¬ InactiveMark G H y := by
    intro y hy hy10 hy7 hInactive
    exact no_inactive_ten_seven_root ctx hH hAlpha hP hMarks5 hy hy10 hy7 hInactive
  by_cases hk5 : e.markCount = 5
  · have hm5 : e.marks.card = 5 := by omega
    have hxActive : ¬ InactiveMark G H x := hNoInactive x hxH hx10 hx7
    have hExists : ∃ u, u ∈ e.marks ∧ Bare G x u := by
      by_contra h
      apply hxActive
      intro u hu hux
      exact h ⟨u,hu,hux⟩
    obtain ⟨u,huMark,hux⟩ := hExists
    have huH : u ∈ H := (mem_filter.mp huMark).1
    have hu8 : spokes G H u = 8 := (mem_filter.mp huMark).2
    have hux' : Bare G u x := ⟨hux.1.symm, fun ⟨w,hw1,hw2⟩ => hux.2 ⟨w,hw2,hw1⟩⟩
    exact hNoFullFive x u hxH hx10 hx7 huH hu8 hux' e he12 heWidth hm5 hk5
  · have hk4 : e.markCount ≤ 4 := by omega
    have hSupply := ten_seven_supply hm hKle hk4 hRaw90 hProfile hRawBound
    rcases hSupply with ⟨hmt,hK3,hk34⟩
    have hIncident : T.card ≤ (e.marks \ e.J).card := by
      have hPositive : ∀ z ∈ T, 1 ≤ bareContacts G e.marks z := by
        intro z hz
        have hzT := (mem_filter.mp hz).2
        have hzH := (mem_inter.mp (mem_filter.mp hz).1).2
        have hzActive := hNoInactive z hzH hzT.1 hzT.2
        have hPos : 0 < bareContacts G e.marks z := by
          by_contra hzero
          have hzero' : bareContacts G e.marks z = 0 := by omega
          apply hzActive
          intro y hy hzy
          have hyM : y ∈ e.marks := by simpa [Endpoint.marks] using hy
          have : y ∈ e.marks.filter (Bare G z) := mem_filter.mpr ⟨hyM,hzy⟩
          have hEmpty : e.marks.filter (Bare G z) = ∅ := by simpa [bareContacts] using hzero'
          rw [hEmpty] at this
          simp at this
        omega
      have hCount : T.card ≤ ∑ z ∈ T, bareContacts G e.marks z := by
        calc
          _ = ∑ z ∈ T, (1 : ℕ) := by simp
          _ ≤ _ := sum_le_sum (s := T) hPositive
      have hSwap := sum_bareContacts_comm (G := G) T e.marks
      rw [hSwap] at hCount
      have hInJ : (∑ z ∈ e.marks ∩ e.J, bareContacts G T z) = 0 := by
        apply sum_eq_zero
        intro z hz
        have hzJ := (mem_inter.mp hz).2
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        have hwT := (mem_filter.mp hw).1
        have hwS := (mem_filter.mp hwT).1
        have hwJ := (mem_inter.mp hwS).1
        have hwBare := (mem_filter.mp hw).2
        have hwBare' : Bare G w z :=
          ⟨hwBare.1.symm, fun ⟨v,hvw,hvz⟩ => hwBare.2 ⟨v,hvz,hvw⟩⟩
        exact e.independent hwJ hzJ hwBare'.1.ne hwBare'.1
      have hPartition : e.marks \ e.J ∪ (e.marks ∩ e.J) = e.marks := by
        ext z
        simp only [mem_union, mem_sdiff, mem_inter]
        tauto
      have hDisj : Disjoint (e.marks \ e.J) (e.marks ∩ e.J) := by
        apply Finset.disjoint_left.mpr
        intro z hz1 hz2
        exact (mem_sdiff.mp hz1).2 (mem_inter.mp hz2).2
      have hSumPart :
          (∑ z ∈ e.marks \ e.J, bareContacts G T z) +
            (∑ z ∈ e.marks ∩ e.J, bareContacts G T z) =
              ∑ z ∈ e.marks, bareContacts G T z := by
        calc
          _ = ∑ z ∈ (e.marks \ e.J) ∪ (e.marks ∩ e.J), bareContacts G T z :=
            (sum_union hDisj).symm
          _ = _ := by rw [hPartition]
      have hOcap : ∀ z ∈ e.marks \ e.J, bareContacts G T z ≤ 1 := by
        intro z hz
        have hzM := (mem_sdiff.mp hz).1
        have hzH := (mem_filter.mp hzM).1
        have hz8 := (mem_filter.mp hzM).2
        have hCap := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hzH
        have hz9 : bareDegree G z ≤ 9 := by rw [hz8] at hCap; omega
        have hRow := (bare_row_cut (G := G) (H := H) z).1
        change (bareRow G z ∩ H).card + spokes G H z = bareDegree G z at hRow
        have hTsub : T.filter (Bare G z) ⊆ bareRow G z ∩ H := by
          intro w hw
          have hwT := (mem_filter.mp hw).1
          have hwBare := (mem_filter.mp hw).2
          have hwS := (mem_filter.mp hwT).1
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hwBare⟩,(mem_inter.mp hwS).2⟩
        have hContact := card_le_card hTsub
        change bareContacts G T z ≤ (bareRow G z ∩ H).card at hContact
        rw [hz8] at hRow
        omega
      have hOsum : (∑ z ∈ e.marks \ e.J, bareContacts G T z) ≤ (e.marks \ e.J).card := by
        calc
          _ ≤ ∑ z ∈ e.marks \ e.J, (1 : ℕ) := sum_le_sum (s := e.marks \ e.J) hOcap
          _ = _ := by simp
      rw [← hSumPart,hInJ] at hCount
      exact hCount.trans hOsum
    have hOcard : (e.marks \ e.J).card + e.markCount = e.marks.card := by
      have hc := card_sdiff_add_card_inter e.marks e.J
      rw [inter_comm] at hc
      change (e.marks \ e.J).card + e.markCount = e.marks.card at hc
      exact hc
    have hTstrict : e.marks.card - e.markCount < T.card := by
      dsimp [T]
      omega
    omega

theorem pointwise_grade_spoke_cap
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hMarks5 : (H.filter (fun z => spokes G H z = 8)).card ≤ 5)
    (hNoFullFive : ∀ (x u : Fin 67), x ∈ H → bareDegree G x = 10 → spokes G H x = 7 →
      u ∈ H → spokes G H u = 8 → Bare G u x →
      ∀ e : Endpoint G H (bareRow G x), e.J.card = 12 → e.width = 7 →
        e.marks.card = 5 → e.markCount = 5 → False) :
    ∀ x ∈ H, bareDegree G x ≤ 9 + (7 - spokes G H x) := by
  have hNoEleven : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≠ 6 := by
    intro x hx hx11 hx6
    exact no_eleven_six_root ctx hH hAlpha hP hMarks5 hx hx11 hx6
  intro x hx
  have hCap := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hx
  by_cases hc8 : spokes G H x = 8
  · rw [hc8] at hCap ⊢
    omega
  · by_cases hc7 : spokes G H x = 7
    · have hb10 : bareDegree G x ≤ 10 := by rw [hc7] at hCap; omega
      by_cases hbEq : bareDegree G x = 10
      · exact False.elim (no_ten_seven_root ctx hH hAlpha hP hMarks5 hNoEleven
          hNoFullFive hx hbEq hc7)
      · have hb9 : bareDegree G x ≤ 9 := by omega
        simpa [hc7] using hb9
    · by_cases hc6 : spokes G H x = 6
      · have hb11 : bareDegree G x ≤ 11 := by rw [hc6] at hCap; omega
        have hb10 : bareDegree G x ≤ 10 := by
          by_contra hgt
          have hb11eq : bareDegree G x = 11 := by omega
          exact (hNoEleven x hx hb11eq) hc6
        rw [hc6]
        omega
      · by_cases hc5 : spokes G H x = 5
        · have hb12 : bareDegree G x ≤ 12 := by rw [hc5] at hCap; omega
          have hb11 : bareDegree G x ≤ 11 := by
            by_contra hgt
            have hb12eq : bareDegree G x = 12 := by omega
            have hFour := rank_twelve_no_p_degree_twelve_spokes_le_four ctx hH hAlpha hP hx hb12eq
            omega
          rw [hc5]
          omega
        · have hc4 : spokes G H x ≤ 4 := by
            have hc := ctx.spokesCap x hx
            omega
          have hbAlpha : bareDegree G x ≤ G.indepNum := bare_degree_le_independence_number G x
          rw [hAlpha] at hbAlpha
          omega

#print axioms pointwise_grade_spoke_cap
end Erdos151.Order67.SevenSpokes
