import Order67ThirteenHighTwelveTallPairProjection
import Order67ThirteenHighTwelveTallPairM1C0
import Order67ThirteenHighTwelveTallPairM1C34
import Order67ThirteenHighTwelveTallPairM2C0
import Order67ThirteenHighTwelveTallPairM2C34
import Order67ThirteenHighTwelveThreeMarksNoWideEleven

/-! At every positive mark count an independent set contains at most ten highs. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open scoped Classical

theorem tall_pair_all_rejected {q : ℕ} (hq : q = 1 ∨ q = 2)
    (k : Fin (coreWords 2).size) {rs : List Nat}
    (hr : WideMarkedRows q 2 (row (coreWords 2) k) rs)
    (ht : wideTall 2 (row (coreWords 2) k) (packMasks rs) = true) :
    ∃ tr, positiveFloorTraceRejected (packedCutRows 2 (row (coreWords 2) k) (packMasks rs))
        ((2^q-1) <<< 2) tr = true := by
  change Fin 2 at k
  rcases hq with rfl|rfl <;> fin_cases k
  · exact tall_1_0_covered hr ht
  · exact tall_1_34_covered hr ht
  · exact tall_2_0_covered hr ht
  · exact tall_2_34_covered hr ht

theorem rank_twelve_original_positive_high_width_le_ten {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    let q := (H.filter (fun z => spokes G H z = 8)).card
    1 ≤ q → ∀ I : Finset (Fin 67), G.IsIndepSet I → (I ∩ H).card ≤ 10 := by
  intro H q hPos I hi
  have h3 : q ≤ 3 := thirteen_high_rank_twelve_eight_spoke_count_le_three hG hc hn ha
  by_cases hThree : q = 3
  · exact rank_twelve_original_three_marks_high_width_le_ten hG hc hn ha hThree I hi
  have h2 : q ≤ 2 := by omega
  have hH : H.card = 13 := hc
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hb
    exact hv (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hTall (P : Finset (Fin 67)) (hp : P ⊆ H) (hind : G.IsIndepSet P) (h11 : P.card = 11)
      (x : Fin 67) (hx : x ∈ H \ P) : 7 ≤ bareContacts G H x := by
    have hb := (AfterIsolation.original_few_marks_eleven_highs_omit_two_pure_elevens hG hc hn ha
      hPos h2 P hp hind h11).2 x hx
    have hSp := (rank_twelve_original_grade_eleven_pure hG hc hn ha hb.1).2.2.2.1
    change spokes G H x ≤ 4 at hSp
    have hSplit := (ManyHigh.bare_row_cut (G := G) (H := H) x)
    have hGrade := hSplit.1
    rw [hSplit.2] at hGrade
    change bareContacts G H x + spokes G H x = bareDegree G x at hGrade
    omega
  by_contra! hWidth
  obtain ⟨k,rs,hr,ht,hSurv⟩ := wide_tall_cut_requires_floor_survivor ctx hH ha
    (fun _ hz => (mem_filter.mp hz).2) (AfterIsolation.original_graph_after_isolation hG hc hn ha hPos)
    hi (r := 2) (w := 11) (q := q) (by decide) (by decide) (by decide) hWidth rfl (by omega) hTall
  obtain ⟨tr,he⟩ := tall_pair_all_rejected (show q = 1 ∨ q = 2 by omega) k hr ht
  rw [hSurv tr] at he
  contradiction

#print axioms tall_pair_all_rejected
#print axioms rank_twelve_original_positive_high_width_le_ten
end Erdos151.Order67.RankTwelveSupport
