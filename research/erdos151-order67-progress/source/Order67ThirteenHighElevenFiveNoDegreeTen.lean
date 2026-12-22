import Order67ThirteenHighElevenFiveNoTerminalFourSpokes

/-! Degree-ten exclusion in the isolated five-hub branch. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)

open Classical in
/-- With exactly five isolated eight-spoke highs, a degree-ten high has at
most four low bare neighbors. Otherwise its bare ten-set cannot be local,
yet every one-step maximum successor is ruled out by the marked budget. -/
theorem rank_eleven_five_eights_degree_ten_spokes_le_four
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) : spokes G H p ≤ 4 := by
  by_contra! hSpokes
  have hpU : p ∉ H.filter fun y => spokes G H y = 8 := by
    intro hpU
    have hb := rank_eleven_five_eights_grade_eight c hH hAlpha hMany hpH
      (mem_filter.mp hpU).2
    omega
  let U := H.filter fun y => spokes G H y = 8
  let B := ManyHigh.bareRow G p
  let C := (lows H).filter (Bare G p)
  have hB : G.IsIndepSet B := TwelveHighUpper.bare_row_independent p
  have hB10 : B.card = 10 := (TwelveHighUpper.bare_row_card p).trans hp10
  have hpNotB : p ∉ B := by
    intro hpB
    exact ((mem_filter.mp hpB).2.1).ne rfl
  have hBU : B ∩ U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hqU := (mem_inter.mp hq).2
    have hqH := (mem_filter.mp hqU).1
    have hq8 := (mem_filter.mp hqU).2
    have hqB := (mem_inter.mp hq).1
    exact (rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
      hqH hq8 hpH ((mem_filter.mp hqB).2.1.symm)).elim
  have hCcard : C.card = spokes G H p := by
    unfold C spokes ElevenHighThirteen.lows
    rfl
  have hCsubset : C ⊆ B := by
    intro x hx
    have hxLow := (mem_filter.mp hx).1
    have hxBare := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ x, hxBare⟩
  have hNotLocal : ¬ OrdinaryLocal G B := by
    intro hLocal
    exact rank_eleven_five_eights_bare_ten_not_local c hH hAlpha hMany hpH hp10
      (by omega) hLocal
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hB hNotLocal
  have hJ11 : J.card = 11 := by rw [hStep.size, hB10]
  have hChain : EnlargementChain B J 1 := .step hStep.size hStep.lost (.refl J)
  have hBounds := enlargement_chain_bounds hChain
  have hNew : (J \ B).card ≤ 2 := hBounds.2.2
  have hCLoss : (C \ J).card ≤ 1 := by
    have hSub : C \ J ⊆ B \ J := by
      intro x hx
      exact mem_sdiff.mpr ⟨hCsubset (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    exact (card_le_card hSub).trans hBounds.2.1
  have hCret : 4 ≤ (C ∩ J).card := by
    have hPart := card_sdiff_add_card_inter C J
    change (C \ J).card + (C ∩ J).card = C.card at hPart
    rw [hCcard] at hPart
    omega
  have hRet : 4 ≤ bareContacts G (J \ H) p := by
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G p) := by
      intro x hx
      have hxC := (mem_inter.mp hx).1
      have hxJ := (mem_inter.mp hx).2
      have hxLow := (mem_sdiff.mp (mem_filter.mp hxC).1).2
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ, hxLow⟩, (mem_filter.mp hxC).2⟩
    have h := card_le_card hSub
    change (C ∩ J).card ≤ bareContacts G (J \ H) p at h
    omega
  have hpJ : p ∉ J := by
    intro hpJ
    have hPos : 0 < bareContacts G (J \ H) p := by omega
    have hNon : ((J \ H).filter (Bare G p)).Nonempty := by
      apply card_pos.mp
      simpa [bareContacts] using hPos
    obtain ⟨x, hx⟩ := hNon
    exact (hJ hpJ (mem_sdiff.mp (mem_filter.mp hx).1).1 (mem_filter.mp hx).2.1.ne)
      (mem_filter.mp hx).2.1
  have hSelected : (J ∩ U).card ≤ 2 := by
    have hSub : J ∩ U ⊆ J \ B := by
      intro q hq
      have hqU := (mem_inter.mp hq).2
      have hqNotB : q ∉ B := by
        intro hqB
        have : q ∈ B ∩ U := mem_inter.mpr ⟨hqB, hqU⟩
        rw [hBU] at this
        exact Finset.notMem_empty q this
      exact mem_sdiff.mpr ⟨(mem_inter.mp hq).1, hqNotB⟩
    exact (card_le_card hSub).trans hNew
  exact rank_eleven_five_eights_no_terminal_four_spokes c hH hAlpha hMany hpH hpU
    hJ hJ11 hpJ hRet hSelected

#print axioms rank_eleven_five_eights_degree_ten_spokes_le_four

end Erdos151.Order67
