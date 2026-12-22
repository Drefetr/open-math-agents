import Order67ThirteenHighTwelveSevenAMixedCertificate
import Order67ThirteenHighTwelveSevenAMixedLabels
import Order67ThirteenHighTwelveSevenAMixedExteriorBridge
import Order67ThirteenHighTwelveSevenAStarImpossible
import Order67ThirteenHighTwelveNoEightAllNineRange

/-! Seven seven-spoke highs force the other six highs to have six spokes. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTwelveCrossing

open Classical in
theorem rank_twelve_no_eight_all_nine_seven_a_exterior_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hA7 : (H.filter (fun v => spokes G H v = 7)).card = 7) :
    ∀ v ∈ H \ H.filter (fun v => spokes G H v = 7), spokes G H v = 6 := by
  let A := H.filter (fun v => spokes G H v = 7)
  let D := H \ A
  let T := H.filter (fun v => spokes G H v = 6)
  let R := H.filter (fun v => spokes G H v = 5)
  let W := H.filter (fun v => spokes G H v = 4)
  obtain ⟨hD, hTR, _, hSum, hEven, _, _⟩ :=
    rank_twelve_no_eight_all_nine_seven_a_exterior_types ctx hH hAlpha hSp hB hA7
  change D = T ∪ R ∪ W at hD
  change T.card + R.card + W.card = 6 at hSum
  change Even (T.card + W.card) at hEven
  have hW : W = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hwH, hw4⟩ := mem_filter.mp hw
    exact rank_twelve_no_eight_all_nine_seven_a_no_four_spoke ctx hH hAlpha hSp hB hwH hw4 hA7
  rw [hW, union_empty] at hD
  rw [hW, card_empty, add_zero] at hSum hEven
  have hTpos : 0 < T.card := by
    have hApos : 0 < A.card := by change A.card = 7 at hA7; omega
    obtain ⟨a, ha⟩ := card_pos.mp hApos
    obtain ⟨haH, ha7⟩ := mem_filter.mp ha
    obtain ⟨_, _, t, htH, ht6⟩ := rank_twelve_no_eight_all_nine_a_range ctx hH hAlpha hSp hB haH ha7
    exact card_pos.mpr ⟨t, mem_filter.mpr ⟨htH, ht6⟩⟩
  obtain ⟨k, hk⟩ := hEven
  have hT6 : T.card = 6 := by
    by_contra hn
    have ht : T.card = 2 ∨ T.card = 4 := by omega
    obtain ⟨e, he⟩ := seven_a_mixed_exterior_labels hSum hD hTR rfl rfl
    obtain ⟨g, hg⟩ := seven_a_mixed_exterior_candidate ctx hH hAlpha hSp hB hA7 e he
    exact seven_a_mixed_exterior_checked T.card ht g hg
  have hR : R = ∅ := card_eq_zero.mp (by omega)
  change ∀ v ∈ D, spokes G H v = 6
  rw [hD, hR, union_empty]
  exact fun v hv => (mem_filter.mp hv).2

open Classical in
theorem rank_twelve_no_eight_all_nine_exterior_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (haH : a ∈ H) (ha7 : spokes G H a = 7) :
    let A := H.filter (fun v => spokes G H v = 7)
    (A.card = 7 ∨ A.card = 9) ∧ ∀ v ∈ H \ A, spokes G H v = 6 := by
  intro A
  rcases rank_twelve_no_eight_all_nine_seven_or_nine_a ctx hH hAlpha hSp hB haH ha7 with h7 | ⟨h9, hExt⟩
  · exact ⟨Or.inl h7, rank_twelve_no_eight_all_nine_seven_a_exterior_six ctx hH hAlpha hSp hB h7⟩
  · exact ⟨Or.inr h9, hExt⟩

#print axioms rank_twelve_no_eight_all_nine_seven_a_exterior_six
#print axioms rank_twelve_no_eight_all_nine_exterior_six
end Erdos151.Order67
