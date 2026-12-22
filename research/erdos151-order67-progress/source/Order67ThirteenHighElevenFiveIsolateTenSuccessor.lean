import Order67ThirteenHighElevenFiveIsolateTerminalExactFour

/-! Successors of a selected (10,4) terminal anchor retain all six high spokes. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open Classical

/-- A one-step maximum successor of a selected (10,4) anchor's bare row
cannot discard any of its six high bare neighbors. -/
theorem rank_eleven_five_eights_ten_anchor_successor_keeps_all_high_spokes
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p = 4)
    (hJ : G.IsIndepSet J) (hJ11 : J.card = 11)
    (hChain : EnlargementChain (ManyHigh.bareRow G p) J 1) :
    ManyHigh.bareRow G p ∩ H ⊆ J := by
  let B := ManyHigh.bareRow G p
  let U := H.filter fun y => spokes G H y = 8
  let C := (lows H).filter (Bare G p)
  have hB : G.IsIndepSet B := TwelveHighUpper.bare_row_independent p
  have hB10 : B.card = 10 := (TwelveHighUpper.bare_row_card p).trans hp10
  have hpNotU : p ∉ U := by
    intro hpU
    have hp8 := (mem_filter.mp hpU).2
    omega
  have hBounds := enlargement_chain_bounds hChain
  have hLost : (B \ J).card ≤ 1 := hBounds.2.1
  have hNew : (J \ B).card ≤ 2 := hBounds.2.2
  have hBU : B ∩ U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hqB := (mem_inter.mp hq).1
    have hqU := (mem_inter.mp hq).2
    exact (rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
      (mem_filter.mp hqU).1 (mem_filter.mp hqU).2 hpH
      (mem_filter.mp hqB).2.1.symm).elim
  have hSelectedSub : J ∩ U ⊆ J \ B := by
    intro q hq
    have hqU := (mem_inter.mp hq).2
    have hqB : q ∉ B := by
      intro hqB
      have : q ∈ B ∩ U := mem_inter.mpr ⟨hqB, hqU⟩
      rw [hBU] at this
      exact Finset.notMem_empty q this
    exact mem_sdiff.mpr ⟨(mem_inter.mp hq).1, hqB⟩
  have hSelected : (J ∩ U).card ≤ 2 := (card_le_card hSelectedSub).trans hNew
  have hCcard : C.card = 4 := by
    change spokes G H p = 4
    simpa [C, spokes] using hp4
  have hCsub : C ⊆ B := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
  have hAll (q : Fin 67) (hq : q ∈ B ∩ H) : q ∈ J := by
    by_contra hqJ
    have hqLost : q ∈ B \ J := mem_sdiff.mpr ⟨(mem_inter.mp hq).1, hqJ⟩
    have hCkeep : C ⊆ J := by
      intro x hx
      by_contra hxJ
      have hxLost : x ∈ B \ J := mem_sdiff.mpr ⟨hCsub hx, hxJ⟩
      have hxLow : x ∉ H := (mem_sdiff.mp (mem_filter.mp hx).1).2
      have hqHigh : q ∈ H := (mem_inter.mp hq).2
      have hNe : q ≠ x := by
        intro heq
        subst x
        exact hxLow hqHigh
      have hPairSub : ({q, x} : Finset (Fin 67)) ⊆ B \ J := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hqLost
        · exact hxLost
      have hCard := card_le_card hPairSub
      rw [card_pair hNe] at hCard
      omega
    have hContact : 4 ≤ bareContacts G (J \ H) p := by
      have hSub : C ⊆ (J \ H).filter (Bare G p) := by
        intro x hx
        have hxLow : x ∉ H := (mem_sdiff.mp (mem_filter.mp hx).1).2
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hCkeep hx, hxLow⟩,
          (mem_filter.mp hx).2⟩
      change 4 ≤ ((J \ H).filter (Bare G p)).card
      calc
        4 = C.card := hCcard.symm
        _ ≤ ((J \ H).filter (Bare G p)).card := card_le_card hSub
    have hpJ : p ∉ J := by
      intro hpJ
      have hPos : 0 < bareContacts G (J \ H) p := by omega
      have hNon : ((J \ H).filter (Bare G p)).Nonempty := by
        apply card_pos.mp
        simpa [bareContacts] using hPos
      obtain ⟨x, hx⟩ := hNon
      exact (hJ hpJ (mem_sdiff.mp (mem_filter.mp hx).1).1
        (mem_filter.mp hx).2.1.ne) (mem_filter.mp hx).2.1
    have hTerminal := rank_eleven_five_eights_terminal_contact_profile c hH hAlpha hMany
      hpH hpNotU hJ hJ11 hpJ
    have hSevenProfile : 7 ≤ 3 *
        (J ∩ H.filter fun y => spokes G H y = 8).card := by omega
    have hSeven : 7 ≤ 3 * (J ∩ U).card := by simpa [U] using hSevenProfile
    have hSelectedLower : 3 ≤ (J ∩ U).card := by omega
    omega
  intro q hq
  exact hAll q hq

#print axioms rank_eleven_five_eights_ten_anchor_successor_keeps_all_high_spokes

end Erdos151.Order67
