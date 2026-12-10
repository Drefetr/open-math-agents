import Order67ThirteenHighElevenFiveTerminal

/-! A five-hub terminal excludes bare edges between eight-spoke highs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)

open Classical in
/-- If there are exactly five eight-spoke highs, no two are joined by a bare edge.
The missed-high terminal around one endpoint retains six of its low spokes, and
the rank-eleven equality profile leaves room for exactly those six contacts. -/
theorem rank_eleven_five_eights_no_bare_edge
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hvH : v ∈ H) (hv8 : spokes G H v = 8) (huv : u ≠ v) :
    ¬ Bare G u v := by
  intro huvBare
  have hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x := by
    intro x hx hvx
    have hux := (mem_filter.mp hx).2.1
    have hNoCommon := huvBare.2
    exact hNoCommon ⟨x, hux.symm, hvx.symm⟩
  obtain ⟨J, hJ, hJ11, hvJ, hWidth, hRet⟩ :=
    rank_eleven_five_eights_missed_high_terminal c hH hAlpha (by omega)
      huH hu8 hvH huv.symm hMiss
  have hEq := rank_eleven_five_eights_terminal_equality c hH hAlpha huH hu8
    hJ hJ11 hWidth (le_of_eq hRet.symm) hMany
  have hTotal : bareContacts G J u = 6 := hEq.2.2.2.2
  let A := (J \ H).filter (Bare G u)
  have hA : A.card = 6 := by
    change bareContacts G (J \ H) u = 6 at hRet
    simpa [A, bareContacts] using hRet
  have hvBare : Bare G u v := huvBare
  have hvIn : v ∈ J.filter (Bare G u) := mem_filter.mpr ⟨hvJ, hvBare⟩
  have hAIn : A ⊆ J.filter (Bare G u) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_sdiff.mp (mem_filter.mp hx).1 |>.1, (mem_filter.mp hx).2⟩
  have hvNotA : v ∉ A := by
    intro hvA
    exact (mem_sdiff.mp (mem_filter.mp hvA).1).2 hvH
  have hInsert : insert v A ⊆ J.filter (Bare G u) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxA
    · exact hvIn
    · exact hAIn hxA
  have hCard : (insert v A).card = 7 := by
    rw [card_insert_of_notMem hvNotA, hA]
  have hContr : 7 ≤ bareContacts G J u := by
    have := card_le_card hInsert
    change (insert v A).card ≤ bareContacts G J u at this
    omega
  omega

#print axioms rank_eleven_five_eights_no_bare_edge

end Erdos151.Order67
