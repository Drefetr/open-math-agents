import Order67ThirteenHighElevenFiveTenThreeStar

/-! A degree-ten three-spoke star leaves at most one isolated hub missing
its low spokes. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open Classical

/-- For a degree-ten high with exactly three low spokes, at most one of the
five eight-spoke highs can miss all three low vertices in its bare row. Two
such highs could be added to that independent bare row, giving twelve. -/
theorem rank_eleven_five_eights_three_star_at_most_one_misses_low
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) :
    ((H.filter fun y => spokes G H y = 8).filter
      fun u => ∀ x ∈ ManyHigh.bareRow G p \ H, ¬ G.Adj u x).card ≤ 1 := by
  let U := H.filter fun y => spokes G H y = 8
  let B := ManyHigh.bareRow G p
  let F := U.filter fun u => ∀ x ∈ B \ H, ¬ G.Adj u x
  have hB : G.IsIndepSet B := TwelveHighUpper.bare_row_independent p
  have hBcard : B.card = 10 := (TwelveHighUpper.bare_row_card p).trans hp10
  have hpU : p ∉ U := by
    intro hpU
    have hp8 := (mem_filter.mp hpU).2
    have hExact := rank_eleven_five_eights_grade_eight c hH hAlpha hMany hpH hp8
    omega
  have hNotB (u : Fin 67) (hu : u ∈ U) : u ∉ B := by
    intro huB
    have hpAdj : G.Adj p u := (mem_filter.mp huB).2.1
    exact rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
      ((mem_filter.mp hu).1) ((mem_filter.mp hu).2) hpH hpAdj.symm
  have hFpair : ∀ u ∈ F, ∀ v ∈ F, u = v := by
    intro u hu v hv
    by_contra huv
    have huU : u ∈ U := (mem_filter.mp hu).1
    have hvU : v ∈ U := (mem_filter.mp hv).1
    have huMiss : ∀ x ∈ B \ H, ¬ G.Adj u x := (mem_filter.mp hu).2
    have hvMiss : ∀ x ∈ B \ H, ¬ G.Adj v x := (mem_filter.mp hv).2
    have hNoUB (w : Fin 67) (hw : w ∈ U) (hMiss : ∀ x ∈ B \ H, ¬ G.Adj w x)
        (x : Fin 67) (hx : x ∈ B) : ¬ G.Adj w x := by
      by_cases hxH : x ∈ H
      · intro hAdj
        exact rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
          ((mem_filter.mp hw).1) ((mem_filter.mp hw).2) hxH hAdj
      · exact hMiss x (mem_sdiff.mpr ⟨hx, hxH⟩)
    have hVInd : G.IsIndepSet (insert v B : Finset (Fin 67)) :=
      indep_insert_of_misses hB (fun x hx => hNoUB v hvU hvMiss x hx)
    have hUNew : G.IsIndepSet
        (insert u (insert v B : Finset (Fin 67)) : Finset (Fin 67)) :=
      indep_insert_of_misses hVInd (by
        intro x hx
        rcases mem_insert.mp hx with rfl | hxB
        · intro hAdj
          exact rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
            ((mem_filter.mp hvU).1) ((mem_filter.mp hvU).2)
            ((mem_filter.mp huU).1) hAdj.symm
        · exact hNoUB u huU huMiss x hxB)
    have hCardV : (insert v B).card = 11 := by
      rw [card_insert_of_notMem (hNotB v hvU), hBcard]
    have hCardU : (insert u (insert v B)).card = 12 := by
      have huNot : u ∉ insert v B := by
        intro hx
        rcases mem_insert.mp hx with hEq | hxB
        · exact huv hEq
        · exact hNotB u huU hxB
      rw [card_insert_of_notMem huNot, hCardV]
    have hBound := hUNew.card_le_indepNum
    rw [hCardU, hAlpha] at hBound
    omega
  have hFcard : F.card ≤ 1 := card_le_one.mpr hFpair
  simpa [U, F] using hFcard

#print axioms rank_eleven_five_eights_three_star_at_most_one_misses_low

end Erdos151.Order67
