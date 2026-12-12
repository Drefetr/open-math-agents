import Order67ThirteenHighTwelveSevenSpokeTenSevenEndpointShape
import Order67ThirteenHighTwelveSevenSpokeInactiveTenSevenGraph
import Order67ThirteenHighTwelveSevenSpokeArithmetic

/-! An inactive (10,7) root has an inactive selected high neighbour. -/
namespace Erdos151.Order67.SevenSpokes

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs bare_row_card)
open ManyHigh (bareRow bare_row_cut)
open LocalEndpoint
open LocalEndpoint.Endpoint
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

private theorem no_selected_eleven_six
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (e : Endpoint G H I)
    (_hm5 : e.marks.card ≤ 5) (hk4 : e.markCount ≤ 4)
    (hKle : e.markCount ≤ e.marks.card)
    (hProfile : e.marks.card + 3 + e.deficit + e.lowExcess ≤ 2 * e.markCount) :
    ∀ v ∈ e.J ∩ H, bareDegree G v = 11 → spokes G H v = 6 → False := by
  intro v hv hv11 hv6
  have hDef : 1 ≤ e.deficit := by
    dsimp [Endpoint.deficit]
    have hs := single_le_sum (s := e.J ∩ H) (f := fun z => 7 - spokes G H z)
      (fun _ _ => Nat.zero_le _)
      (mem_inter.mpr ⟨(mem_inter.mp hv).1,(mem_inter.mp hv).2⟩)
    rw [hv6] at hs
    norm_num at hs
    exact hs
  by_cases hk : e.markCount = e.marks.card
  · have hDiff := card_sdiff_add_card_inter e.marks e.J
    rw [inter_comm] at hDiff
    change (e.marks \ e.J).card + e.markCount = e.marks.card at hDiff
    have hFull : e.marks ⊆ e.J := by
      apply sdiff_eq_empty_iff_subset.mp
      apply card_eq_zero.mp
      omega
    have hInactive : InactiveMark G H v := by
      intro y hyMark hBare
      have hyM : y ∈ e.marks := by simpa [Endpoint.marks] using hyMark
      have hyJ := hFull hyM
      exact e.independent (mem_inter.mp hv).1 hyJ
        (by intro hEq; subst y; exact G.irrefl hBare.1) hBare.1
    exact inactive_eleven_six_impossible ctx hH hAlpha hP (mem_inter.mp hv).2 hv11 hv6 hInactive
  · have hkle : e.markCount < e.marks.card := by omega
    omega

theorem selected_high_grade_envelope
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (e : Endpoint G H I)
    (hm5 : e.marks.card ≤ 5) (hk4 : e.markCount ≤ 4)
    (hKle : e.markCount ≤ e.marks.card)
    (hProfile : e.marks.card + 3 + e.deficit + e.lowExcess ≤ 2 * e.markCount) :
    ∀ v ∈ e.J ∩ H,
      (bareDegree G v = 10 ∧ spokes G H v = 7) ∨
      bareDegree G v ≤ 9 + (7 - spokes G H v) := by
  intro v hv
  have hvH := (mem_inter.mp hv).2
  have hEnv := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hvH
  by_cases hv8 : spokes G H v = 8
  · right
    have h9 : bareDegree G v ≤ 9 := by rw [hv8] at hEnv; omega
    simpa [hv8] using h9
  · have hv7 : spokes G H v ≤ 7 := by have hc := ctx.spokesCap v hvH; omega
    by_cases hv10 : bareDegree G v = 10 ∧ spokes G H v = 7
    · exact Or.inl hv10
    · right
      by_contra hNot
      have hLower : 10 + (7 - spokes G H v) ≤ bareDegree G v := by omega
      by_cases hc7 : spokes G H v = 7
      · have hb10 : bareDegree G v = 10 := by rw [hc7] at hEnv; omega
        exact hv10 ⟨hb10,hc7⟩
      · by_cases hc6 : spokes G H v = 6
        · have hb11 : bareDegree G v = 11 := by rw [hc6] at hEnv; omega
          exact no_selected_eleven_six ctx hH hAlpha hP e hm5 hk4 hKle hProfile v hv hb11 hc6
        · by_cases hc5 : spokes G H v = 5
          · have hb12 : bareDegree G v = 12 := by rw [hc5] at hEnv; omega
            have hFour := rank_twelve_no_p_degree_twelve_spokes_le_four
              ctx hH hAlpha hP hvH hb12
            omega
          · have hc4 : spokes G H v ≤ 4 := by omega
            have hb13 : 13 ≤ bareDegree G v := by omega
            have hbAlpha : bareDegree G v ≤ G.indepNum := bare_degree_le_independence_number G v
            omega

theorem inactive_ten_seven_has_inactive_neighbor
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hMarks5 : (H.filter (fun z => spokes G H z = 8)).card ≤ 5)
    {x : Fin 67} (hxH : x ∈ H) (hx10 : bareDegree G x = 10)
    (hx7 : spokes G H x = 7) (hxInactive : InactiveMark G H x) :
    ∃ y ∈ H, Bare G x y ∧ bareDegree G y = 10 ∧ spokes G H y = 7 ∧
      InactiveMark G H y := by
  obtain ⟨e,he12,heWidth,hRaw90,hProfile⟩ :=
    exists_ten_seven_endpoint_profile ctx hH hAlpha hP hxH hx10 hx7
  let S := e.J ∩ H
  let Old := bareRow G x ∩ H
  let T := S.filter (fun z => bareDegree G z = 10 ∧ spokes G H z = 7)
  let ActiveOld := (T ∩ Old).filter (fun z => 0 < bareContacts G e.marks z)
  let New := T \ Old
  let M := e.J ∩ e.marks
  let O := e.marks \ e.J
  have hm : e.marks.card ≤ 5 := by simpa [Endpoint.marks] using hMarks5
  have hRowCard : Old.card = 3 := by
    have hc := (bare_row_cut (G := G) (H := H) x).1
    change Old.card + spokes G H x = bareDegree G x at hc
    omega
  have hSteps : e.steps = 2 := by
    have hs := e.size
    have hr := (bare_row_card (G := G) x).trans hx10
    rw [he12,hr] at hs
    omega
  have hOld : Old ⊆ e.J := by
    have hg := e.high_growth
    change e.width + (Old \ e.J).card ≤ Old.card + 2 * e.steps at hg
    rw [heWidth,hRowCard,hSteps] at hg
    have hLost : (Old \ e.J).card = 0 := by omega
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
  have hOldDisj : Disjoint Old M := by
    apply Finset.disjoint_left.mpr
    intro z hzOld hzM
    have hzBare : Bare G x z := (mem_filter.mp (mem_inter.mp hzOld).1).2
    have hzMark : z ∈ H.filter (fun w => spokes G H w = 8) := by
      simpa [Endpoint.marks] using (mem_inter.mp hzM).2
    exact hxInactive z hzMark hzBare
  have hk4 : e.markCount ≤ 4 := by
    have hSub : Old ∪ M ⊆ S := by
      intro z hz
      rcases mem_union.mp hz with hOldz | hMz
      · exact mem_inter.mpr ⟨hOld hOldz,(mem_inter.mp hOldz).2⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp hMz).1,(mem_filter.mp (mem_inter.mp hMz).2).1⟩
    have hCard := card_le_card hSub
    have hUnion := card_union_of_disjoint hOldDisj
    have hS : S.card = 7 := by simpa [S,Endpoint.width] using heWidth
    rw [hUnion,hRowCard,show M.card = e.markCount from rfl,hS] at hCard
    omega
  have hKle : e.markCount ≤ e.marks.card := card_le_card inter_subset_right
  have hNo116 := no_selected_eleven_six ctx hH hAlpha hP e hm hk4 hKle hProfile
  have hEnvelope := selected_high_grade_envelope ctx hH hAlpha hP e hm hk4 hKle hProfile
  have hTcard := T.card
  have hTgrade : ∀ z ∈ S, bareDegree G z ≤
      9 + (7 - spokes G H z) + (if z ∈ T then 1 else 0) := by
    intro z hz
    by_cases hzt : z ∈ T
    · have h := (mem_filter.mp hzt).2.1
      have hc := (mem_filter.mp hzt).2.2
      rw [h,hc]
      simp [hzt]
    · have hEnv := hEnvelope z hz
      rcases hEnv with ⟨hb,hc⟩ | hb
      · exact False.elim (hzt (mem_filter.mpr ⟨hz,⟨hb,hc⟩⟩))
      · simpa [hzt] using hb
  have hRawBound : e.raw ≤ 88 + e.deficit + T.card := by
    have hLow : (∑ z ∈ e.J \ H, bareDegree G z) ≤ 5 * (e.J \ H).card := by
      calc
        _ ≤ ∑ z ∈ e.J \ H, (5 : ℕ) := by
          apply sum_le_sum
          intro z hz
          exact ctx.lowGrade z (mem_sdiff.mp hz).2
        _ = 5 * (e.J \ H).card := by simp [Nat.mul_comm]
    have hHigh : (∑ z ∈ S, bareDegree G z) ≤
        9 * S.card + e.deficit + T.card := by
      have hp := sum_le_sum (s := S) hTgrade
      have hDef : (∑ z ∈ S, (7 - spokes G H z)) = e.deficit := by
        simp [S,Endpoint.deficit]
      have hTsum : (∑ z ∈ S, (if z ∈ T then 1 else 0)) = T.card := by
        rw [← sum_filter]
        have hFilter : S.filter (fun z => z ∈ T) = T := by
          ext z
          simp [T]
        rw [hFilter]
        simp
      rw [sum_add_distrib,sum_add_distrib,hDef,hTsum,sum_const,smul_eq_mul] at hp
      omega
    have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ e.J from inter_subset_left)
    change (∑ z ∈ e.J \ (e.J ∩ H), bareDegree G z) +
      (∑ z ∈ S, bareDegree G z) = e.raw at hSplit
    rw [sdiff_inter_self_left] at hSplit
    have hCard : (e.J \ H).card + S.card = e.J.card := by
      simpa [S] using card_sdiff_add_card_inter e.J H
    have hScard : S.card = 7 := by simpa [S,Endpoint.width] using heWidth
    have hLowCard : (e.J \ H).card = 5 := by rw [he12,hScard] at hCard; omega
    calc
      e.raw = (∑ z ∈ e.J \ H, bareDegree G z) + (∑ z ∈ S, bareDegree G z) := hSplit.symm
      _ ≤ 5 * (e.J \ H).card + (9 * S.card + e.deficit + T.card) := Nat.add_le_add hLow hHigh
      _ = 88 + e.deficit + T.card := by rw [hLowCard,hScard]; omega
  have hSupply := ten_seven_supply hm hKle hk4 hRaw90 hProfile hRawBound
  rcases hSupply with ⟨hmt, hK3, hk34⟩
  let A := (T ∩ Old).filter (fun z => 0 < bareContacts G e.marks z)
  have hAmarkCapacity : A.card + e.markCount ≤ e.marks.card := by
    have hAMarkPos : ∀ z ∈ A, 1 ≤ bareContacts G e.marks z := by
      intro z hz
      have hp := (mem_filter.mp hz).2
      omega
    have hLower : A.card ≤ ∑ z ∈ A, bareContacts G e.marks z := by
      calc
        _ = ∑ z ∈ A, (1 : ℕ) := by simp
        _ ≤ _ := sum_le_sum (s := A) hAMarkPos
    have hSwap := sum_bareContacts_comm (G := G) A e.marks
    rw [hSwap] at hLower
    have hOsub : O ⊆ e.marks := sdiff_subset
    have hOpartition : (∑ z ∈ e.marks \ O, bareContacts G A z) +
        (∑ z ∈ O, bareContacts G A z) = ∑ z ∈ e.marks, bareContacts G A z :=
      sum_sdiff (f := fun z => bareContacts G A z) hOsub
    have hZ : e.marks \ O = e.marks ∩ e.J := by
      ext z
      simp [O,mem_sdiff,mem_inter]
    have hZsum : (∑ z ∈ e.marks \ O, bareContacts G A z) = 0 := by
      rw [hZ]
      apply sum_eq_zero
      intro z hz
      have hzJ := (mem_inter.mp hz).2
      have hZero : bareContacts G A z = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        have hwA := (mem_filter.mp hw).1
        have hwBare := (mem_filter.mp hw).2
        have hwAT := (mem_filter.mp hwA).1
        have hwJ := hOld (mem_inter.mp hwAT).2
        exact e.independent hwJ hzJ hwBare.1.ne.symm hwBare.1.symm
      exact hZero
    have hEachO : ∀ z ∈ O, bareContacts G A z ≤ 1 := by
      intro z hz
      have hzM : z ∈ e.marks := (mem_sdiff.mp hz).1
      have hzH : z ∈ H := (mem_filter.mp hzM).1
      have hz8 : spokes G H z = 8 := (mem_filter.mp hzM).2
      have hEnv := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hzH
      have hDeg : bareDegree G z ≤ 9 := by rw [hz8] at hEnv; omega
      have hRow := (bare_row_cut (G := G) (H := H) z).1
      change (bareRow G z ∩ H).card + spokes G H z = bareDegree G z at hRow
      have hSub : (A.filter (Bare G z)) ⊆ bareRow G z ∩ H := by
        intro w hw
        have hwA := (mem_filter.mp hw).1
        have hwBare := (mem_filter.mp hw).2
        have hwAT := (mem_filter.mp hwA).1
        have hwT := (mem_inter.mp hwAT).1
        have hwS := (mem_filter.mp hwT).1
        have hwH := (mem_inter.mp hwS).2
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hwBare⟩,hwH⟩
      have hContact := card_le_card hSub
      change bareContacts G A z ≤ (bareRow G z ∩ H).card at hContact
      rw [hz8] at hRow
      omega
    have hOupper : (∑ z ∈ O, bareContacts G A z) ≤ O.card := by
      calc
        _ ≤ ∑ z ∈ O, (1 : ℕ) := sum_le_sum (s := O) hEachO
        _ = O.card := by simp
    have hOcard : O.card + e.markCount = e.marks.card := by
      have hc := card_sdiff_add_card_inter e.marks e.J
      rw [inter_comm] at hc
      change O.card + e.markCount = e.marks.card at hc
      exact hc
    rw [← hOpartition,hZsum] at hLower
    omega
  let B := T \ Old
  have hBmarkCapacity : B.card + e.markCount ≤ 4 := by
    have hS : S.card = 7 := by simpa [S,Endpoint.width] using heWidth
    have hOldSub : Old ⊆ S := by
      intro z hz
      exact mem_inter.mpr ⟨hOld hz,(mem_inter.mp hz).2⟩
    have hOutside : (S \ Old).card = 4 := by
      have hc := card_sdiff_add_card_inter S Old
      have hInter : S ∩ Old = Old := inter_eq_right.mpr hOldSub
      rw [hInter,hS,hRowCard] at hc
      omega
    have hMsub : M ⊆ S \ Old := by
      intro z hz
      have hzS : z ∈ S := mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_filter.mp (mem_inter.mp hz).2).1⟩
      have hzNotOld : z ∉ Old := by
        intro hzOld
        have hzBare := (mem_filter.mp (mem_inter.mp hzOld).1).2
        have hzMark : z ∈ H.filter (fun w => spokes G H w = 8) := by
          simpa [Endpoint.marks] using (mem_inter.mp hz).2
        exact hxInactive z hzMark hzBare
      exact mem_sdiff.mpr ⟨hzS,hzNotOld⟩
    have hBsub : B ⊆ S \ Old := by
      intro z hz
      exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hz).1).1,(mem_sdiff.mp hz).2⟩
    have hDisj : Disjoint B M := by
      apply Finset.disjoint_left.mpr
      intro z hzB hzM
      have hc7 := (mem_filter.mp (mem_sdiff.mp hzB).1).2.2
      have hc8 := (mem_filter.mp (mem_inter.mp hzM).2).2
      omega
    have hUnion := card_union_of_disjoint hDisj
    have hSub := card_le_card (union_subset hBsub hMsub)
    rw [hUnion,show M.card = e.markCount from rfl,hOutside] at hSub
    omega
  have hNeighborNumerical := inactive_has_inactive_neighbour
    hmt (by
      intro hk3
      rcases hK3 hk3 with ⟨hmEq,htwo⟩
      exact ⟨hmEq,htwo⟩) hk34 hAmarkCapacity hBmarkCapacity
  have hDisjAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z hzA hzB
    exact (mem_sdiff.mp hzB).2 (mem_inter.mp (mem_filter.mp hzA).1).2
  have hUnionAB := card_union_of_disjoint hDisjAB
  have hUnionSub : A ∪ B ⊆ T := by
    intro z hz
    rcases mem_union.mp hz with hA | hBz
    · exact (mem_inter.mp (mem_filter.mp hA).1).1
    · exact (mem_sdiff.mp hBz).1
  have hLeftover : 0 < (T \ (A ∪ B)).card := by
    have hc := card_sdiff_add_card_inter T (A ∪ B)
    have hInter : T ∩ (A ∪ B) = A ∪ B := inter_eq_right.mpr hUnionSub
    rw [hInter,hUnionAB] at hc
    have hNum : A.card + B.card < T.card := by dsimp [T] at hmt; omega
    omega
  obtain ⟨y,hy⟩ := card_pos.mp hLeftover
  have hyT : y ∈ T := (mem_sdiff.mp hy).1
  have hyNotAB : y ∉ A ∪ B := (mem_sdiff.mp hy).2
  have hyOld : y ∈ Old := by
    by_contra hyOld
    exact hyNotAB (mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hyT,hyOld⟩)))
  have hyNotActive : y ∉ A := by intro hh; exact hyNotAB (mem_union.mpr (Or.inl hh))
  have hyBase := (mem_filter.mp hyT).2
  have hy10 : bareDegree G y = 10 := hyBase.1
  have hy7 : spokes G H y = 7 := hyBase.2
  have hyBare : Bare G x y := by
    exact (mem_filter.mp (mem_inter.mp hyOld).1).2
  have hyInactive : InactiveMark G H y := by
    intro z hzM hzy
    have hzEmarks : z ∈ e.marks := by simpa [Endpoint.marks] using hzM
    have hPositive : 0 < bareContacts G e.marks y := by
      exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hzEmarks,hzy⟩⟩
    have hyA : y ∈ A := by
      apply mem_filter.mpr
      refine ⟨mem_inter.mpr ⟨hyT,hyOld⟩,hPositive⟩
    exact hyNotActive hyA
  exact ⟨y,(mem_inter.mp hyOld).2,hyBare,hy10,hy7,hyInactive⟩

#print axioms inactive_ten_seven_has_inactive_neighbor

theorem no_inactive_ten_seven_root
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hMarks5 : (H.filter (fun z => spokes G H z = 8)).card ≤ 5)
    {x : Fin 67} (hxH : x ∈ H) (hx10 : bareDegree G x = 10)
    (hx7 : spokes G H x = 7) (hxInactive : InactiveMark G H x) : False := by
  obtain ⟨y,hyH,hxy,hy10,hy7,hyInactive⟩ :=
    inactive_ten_seven_has_inactive_neighbor ctx hH hAlpha hP hMarks5 hxH hx10 hx7 hxInactive
  exact no_adjacent_inactive_ten_seven_roots ctx hH hAlpha hP hxH hyH hx10 hy10 hx7 hy7
    hxy hxInactive hyInactive

#print axioms selected_high_grade_envelope
#print axioms no_inactive_ten_seven_root
end Erdos151.Order67.SevenSpokes
