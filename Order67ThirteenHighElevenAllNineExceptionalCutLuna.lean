import Order67ThirteenHighElevenZeroSixSpokeMatchedCutBridge
import Order67ThirteenHighSixSpokeCutoff

/-! The exceptional-neighbour conclusion in the all-grade-nine branch, with the
spoke cap derived from the grade-nine cutoff rather than assumed globally. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical

theorem rank_eleven_all_grade_nine_cut_exceptional_neighbour
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ I, Safe G I → I.card ≤ 13) (hAlpha : G.indepNum = 11)
    (hAllNine : ∀ x ∈ ((univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)),
      bareDegree G x = 9)
    (u : Fin 67)
    (hu : u ∈ ((univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)))
    (hu9 : bareDegree G u = 9) (hu6 : spokes G
      ((univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)) u = 6) :
    ∃ v ∈ bareRow G u ∩ ((univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)),
      bareDegree G v ≤ 8 ∨ spokes G
        ((univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)) v ≤ 4 := by
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hh
    exact hv (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have ctx : ManyHigh.Context G H :=
    ⟨hG,hNo14,by omega,hLow,fun v hv => (bare_low_spokes_le_eight hG hNo14 hLow v).trans (by decide)⟩
  have cut := original_six_spokes_above_eight hG hHigh hNo14 (Or.inr hAlpha)
  have hSp (x : Fin 67) (hx : x ∈ H) : spokes G H x ≤ 6 := by
    have sub : (ElevenHighThirteen.lows H).filter (Bare G x) ⊆
        univ.filter fun z => Bare G x z ∧ bareDegree G z ≤ 5 :=
      fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2,
        hLow z (mem_sdiff.mp (mem_filter.mp hz).1).2⟩
    exact (card_le_card sub).trans
      (cut x (by rw [hAllNine x hx]))
  have hGrade (x : Fin 67) (hx : x ∈ H) : bareDegree G x ≤ 9 := by
    exact le_of_eq (hAllNine x hx)
  simpa [H] using
    (rank_eleven_six_spoke_nine_six_has_exceptional_high_neighbour
      ctx hH hAlpha hSp hGrade hu hu9 hu6)

#print axioms rank_eleven_all_grade_nine_cut_exceptional_neighbour
end Erdos151.Order67
