import Order67ThirteenHighTwelveTwoMarkSparseOriginal
import Order67ThirteenHighTwelveTwoMarkSixCutImpossible
import Order67ThirteenHighTwelveTwoMarkGradeNineRowProfile
import Order67ThirteenHighTwelveTwoMarksTenRegularExcluded

/-! With exactly two eight-spoke highs, a ceiling of nine contradicts the ordinary missed-low bound. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem rank_twelve_original_two_marks_need_grade_ten {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum=12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    let M := H.filter fun z => spokes G H z=8
    M.card=2 → ∃ z ∈ H, 10 ≤ bareDegree G z := by
  intro H M hm
  by_contra! hSmall
  have hH : H.card=13 := hc
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun z _ => bare_low_spokes_le_eight hG hn hLow z⟩
  have hCap (z : Fin 67) (hz : z ∈ H) : bareDegree G z ≤ 9 := by have hh := hSmall z hz; omega
  have h := original_graph_after_isolation hG hc hn ha (show 1≤M.card by omega)
  have hP := RankTwelveCrossing.thirteen_high_rank_twelve_eight_ten_empty hG hc hn ha
  have probe {b : Fin 67} (hbH : b ∈ H) (hb9 : bareDegree G b=9) (hb7 : spokes G H b=7) :=
    two_mark_grade_nine_root_row_profile ctx hH ha h hm hCap hbH hb9 hb7
  have hNext (b : Fin 67) (hbH : b ∈ H) (hb9 : bareDegree G b=9) (hb7 : spokes G H b=7)
      (y : Fin 67) (hyH : y ∈ H) (hby : Bare G b y) : spokes G H y=7 := by
    obtain ⟨f,_,_,_,_,_,_,_,hKeep,_,_,hSeven,_⟩ := probe hbH hb9 hb7
    have hyJ := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hby⟩,hyH⟩)
    have hyM : y ∉ M := fun hy => (h.1 y hyH (mem_filter.mp hy).2).1 b hbH hby.1.symm
    exact hSeven y (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hyJ,hyH⟩,hyM⟩)
  have hPriv (b : Fin 67) (hbH : b ∈ H) (hb9 : bareDegree G b=9) (hb7 : spokes G H b=7) :
      4 ≤ (privateHighLows G H b).card := by
    obtain ⟨f,hbJ,hN,hW,hM,hDef,_⟩ := probe hbH hb9 hb7
    exact nine_seven_twelve_two_marks_four_private_lows ctx hH f hbH hb9 hb7 hbJ hN hW hM hDef
  obtain ⟨x,hx⟩ := card_pos.mp (rank_twelve_original_few_marks_nine_seven hG hc hn ha hCap hm.le).1
  obtain ⟨hxH,hx9,hx7⟩ := mem_filter.mp hx
  change spokes G H x=7 at hx7
  obtain ⟨e,hxJ,_,hw,_,_,_,_,hKeep,hMarks,hAc,hSeven,hCols,_⟩ := probe hxH hx9 hx7
  let S := e.J ∩ H
  let A := S \ M
  let O := H \ S
  have hS : S.card=8 := hw
  have hSH : S ⊆ H := inter_subset_right
  have ho : O.card=5 := by change (H \ S).card=5; rw [card_sdiff_of_subset hSH,hH,hS]
  have hR (y : Fin 67) (hy : y ∈ O) : 2 ≤ bareContacts G A y := by
    obtain ⟨hyH,hyS⟩ := mem_sdiff.mp hy
    by_cases hyx : y=x
    · subst y
      have hSub : H.filter (Bare G x) ⊆ A.filter (Bare G x) := by
        intro t ht
        obtain ⟨htH,hb⟩ := mem_filter.mp ht
        have htJ := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb⟩,htH⟩)
        have htM : t ∉ M := fun hh => (h.1 t htH (mem_filter.mp hh).2).1 x hxH hb.1.symm
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨htJ,htH⟩,htM⟩,hb⟩
      have hxc : bareContacts G H x=2 := by
        have hh := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
        omega
      exact hxc.symm.trans_le (card_le_card hSub)
    · exact hCols y (mem_erase.mpr ⟨hyx,mem_sdiff.mpr ⟨hyH,fun hh => hyS (mem_inter.mpr ⟨hh,hyH⟩)⟩⟩)
  have hNine := two_mark_six_columns_force_four_nines (H := H) (A := A) (O := O)
    (sdiff_subset.trans hSH) sdiff_subset hAc ho hCap hSeven hR
  obtain ⟨hDeg,hFour⟩ := two_mark_nine_row_degree_and_private hH e.independent h hCap hNext hPriv
    hS hAc hSeven hNine hR
  have hEq : (H \ M) \ A=O := by
    ext z
    change z ∈ (H \ M) \ (S \ M) ↔ z ∈ H \ S
    simp only [mem_sdiff]
    constructor
    · rintro ⟨⟨hzH,hzM⟩,hn⟩
      exact ⟨hzH,fun hzS => hn ⟨hzS,hzM⟩⟩
    · rintro ⟨hzH,hzS⟩
      exact ⟨⟨hzH,fun hzM => hzS (mem_inter.mpr ⟨hMarks hzM,hzH⟩)⟩,fun hh => hzS hh.1⟩
  apply two_mark_six_cut_missed_pool_impossible ctx hH ha h hP hm hCap (fun z hz _ => hDeg z hz)
    e.independent (rank_twelve_original_two_marks_isolate_needs_another_exception hG hc hn ha hm)
    hS hMarks hSeven
  · rw [hEq]
    exact hR
  · rw [hEq]
    exact hFour

#print axioms rank_twelve_original_two_marks_need_grade_ten
end Erdos151.Order67.AfterIsolation
