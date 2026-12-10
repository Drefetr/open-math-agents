import Order67ThirteenHighElevenFiveIsolateEdge

/-! The exact five-hub terminal excludes ordinary mixed high edges. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)

open Classical in
/-- With exactly five eight-spoke highs, an eight-spoke high has no ordinary
high neighbor outside that class. The terminal profile makes such a neighbor
pure, and purity would exceed the center's exact six-contact total. -/
theorem rank_eleven_five_eights_no_mixed_ordinary_edge
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hvH : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : G.Adj u v) : False := by
  have hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x := by
    intro x hx hvx
    have hux := (mem_filter.mp hx).2.1
    have hNoCommon := (mem_filter.mp hx).2.2
    exact hNoCommon ⟨v, huv.symm, hvx⟩
  obtain ⟨J, hJ, hJ11, hvJ, hWidth, hRet⟩ :=
    rank_eleven_five_eights_missed_high_terminal c hH hAlpha (by omega)
      huH hu8 hvH huv.ne.symm hMiss
  have hProfile := rank_eleven_five_eights_terminal_exterior_profile c hH hAlpha
    huH hu8 hJ hJ11 hWidth (le_of_eq hRet.symm) hMany
  let U := H.filter fun y => spokes G H y = 8
  obtain ⟨x, y, hXY, hxy, hTypes⟩ := hProfile
  have hxH : x ∈ H := by
    have hx : x ∈ (J ∩ H) \ U := by rw [hXY]; simp
    exact (mem_inter.mp (mem_sdiff.mp hx).1).2
  have hyH : y ∈ H := by
    have hy : y ∈ (J ∩ H) \ U := by rw [hXY]; simp
    exact (mem_inter.mp (mem_sdiff.mp hy).1).2
  have hvXorY : v = x ∨ v = y := by
    have hvNonU : v ∈ (J ∩ H) \ U := by
      refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvJ, hvH⟩, ?_⟩
      intro hvU
      exact hv8 (mem_filter.mp hvU).2
    rw [hXY] at hvNonU
    simpa using hvNonU
  have hvuBare : Bare G v u := by
    rcases hvXorY with hvx | hvy
    · subst v
      rcases hTypes with ⟨hb11, _, _, _⟩ | ⟨hb10, hc6, _, _⟩
      · exact rank_eleven_grade_eleven_pure hAlpha hb11 u huv.symm
      · exact rank_eleven_ten_six_pure c hH hAlpha hxH hb10 hc6 u huv.symm
    · subst v
      rcases hTypes with ⟨_, _, hb10, hc6⟩ | ⟨_, _, hb11, _⟩
      · exact rank_eleven_ten_six_pure c hH hAlpha hyH hb10 hc6 u huv.symm
      · exact rank_eleven_grade_eleven_pure hAlpha hb11 u huv.symm
  have huvBare : Bare G u v := by
    refine ⟨huv, ?_⟩
    intro hCommon
    obtain ⟨z, hzu, hzv⟩ := hCommon
    exact hvuBare.2 ⟨z, hzv, hzu⟩
  have hEq := rank_eleven_five_eights_terminal_equality c hH hAlpha huH hu8
    hJ hJ11 hWidth (le_of_eq hRet.symm) hMany
  have hTotal : bareContacts G J u = 6 := hEq.2.2.2.2
  let A := (J \ H).filter (Bare G u)
  have hA : A.card = 6 := by
    change bareContacts G (J \ H) u = 6 at hRet
    simpa [A, bareContacts] using hRet
  have hvIn : v ∈ J.filter (Bare G u) := mem_filter.mpr ⟨hvJ, huvBare⟩
  have hAIn : A ⊆ J.filter (Bare G u) := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hz).1).1, (mem_filter.mp hz).2⟩
  have hvNotA : v ∉ A := by
    intro hvA
    exact (mem_sdiff.mp (mem_filter.mp hvA).1).2 hvH
  have hInsert : insert v A ⊆ J.filter (Bare G u) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hzA
    · exact hvIn
    · exact hAIn hzA
  have hCard : (insert v A).card = 7 := by
    rw [card_insert_of_notMem hvNotA, hA]
  have hContr : 7 ≤ bareContacts G J u := by
    have h := card_le_card hInsert
    change (insert v A).card ≤ bareContacts G J u at h
    omega
  omega

#print axioms rank_eleven_five_eights_no_mixed_ordinary_edge

end Erdos151.Order67
