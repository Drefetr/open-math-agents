import Order67ThirteenHighTwelveThreeMarksSixSpokesExcluded

/-! With three marks, a subcubic unmarked graph needs a seven-spoke high of degree at most two. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem rank_twelve_original_three_mark_subcubic_needs_seven {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    let M := H.filter fun z => spokes G H z = 8
    M.card = 3 → (∀ z ∈ H \ M, bareContacts G H z ≤ 3) →
      ∃ z ∈ H \ M, spokes G H z = 7 ∧ bareContacts G H z ≤ 2 := by
  intro H M hm hDeg
  have h := original_graph_after_isolation hG hc hn ha (show 1 ≤ M.card by omega)
  have hGrade (z : Fin 67) (hz : z ∈ H) : bareDegree G z ≤ 9 := by
    by_cases hmz : spokes G H z = 8
    · rw [marked_grade h z hz hmz]
      decide
    have hU : z ∈ H \ M := mem_sdiff.mpr ⟨hz,fun hv => hmz (mem_filter.mp hv).2⟩
    have hd := hDeg z hU
    have hCut := (h.2 z hz).2
    change 10 ≤ bareDegree G z → bareDegree G z + spokes G H z ≤ 15 at hCut
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
    omega
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hBig
    exact hv (mem_filter.mpr ⟨mem_univ _,hBig⟩)
  by_contra! hNo
  have hSix (z : Fin 67) (hz : z ∈ H) (hOff : spokes G H z ≠ 8) : spokes G H z ≤ 6 := by
    have hU : z ∈ H \ M := mem_sdiff.mpr ⟨hz,fun hv => hOff (mem_filter.mp hv).2⟩
    have hb := hGrade z hz
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
    have hs := bare_low_spokes_le_eight hG hn hLow z
    have hBan := hNo z hU
    omega
  apply rank_twelve_original_three_marks_six_spokes_impossible hG hc hn ha hm hGrade hSix
  intro z hz hNine
  change spokes G H z = 6
  have hOff : spokes G H z ≠ 8 := fun he => (by omega : bareDegree G z ≠ 8) (marked_grade h z hz he)
  have hd := hDeg z (mem_sdiff.mpr ⟨hz,fun hv => hOff (mem_filter.mp hv).2⟩)
  have hs := hSix z hz hOff
  have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
  omega

#print axioms rank_twelve_original_three_mark_subcubic_needs_seven
end Erdos151.Order67.AfterIsolation
