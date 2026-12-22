import Order67ThirteenHighElevenFiveIsolateTenSuccessor

/-! Exact profile forced at the successor of an isolate-terminal (10,4) anchor. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open Classical

/-- A one-step successor of an isolate-terminal (10,4) anchor is forced into
the equality case: it retains exactly three low spokes and selects exactly two
of the five isolated eight-spoke highs. It drops one old low vertex and adds
two vertices, both counted among those selected isolates. -/
theorem rank_eleven_five_eights_ten_anchor_successor_exact_profile
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p = 4)
    (hJ : G.IsIndepSet J) (hJ11 : J.card = 11)
    (hChain : EnlargementChain (ManyHigh.bareRow G p) J 1) :
    bareContacts G (J \ H) p = 3 ∧
      (J ∩ H.filter fun y => spokes G H y = 8).card = 2 ∧
      (ManyHigh.bareRow G p \ J).card = 1 ∧
      (J \ ManyHigh.bareRow G p).card = 2 := by
  let B := ManyHigh.bareRow G p
  let U := H.filter fun y => spokes G H y = 8
  let C := (lows H).filter (Bare G p)
  have hRetHigh := rank_eleven_five_eights_ten_anchor_successor_keeps_all_high_spokes
    c hH hAlpha hMany hpH hp10 hp4 hJ hJ11 hChain
  have hBounds := enlargement_chain_bounds hChain
  have hLost : (B \ J).card ≤ 1 := hBounds.2.1
  have hNew : (J \ B).card ≤ 2 := hBounds.2.2
  have hBU : B ∩ U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    exact (rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
      (mem_filter.mp (mem_inter.mp hq).2).1 (mem_filter.mp (mem_inter.mp hq).2).2
      hpH ((mem_filter.mp (mem_inter.mp hq).1).2.1.symm)).elim
  have hSelectedSub : J ∩ U ⊆ J \ B := by
    intro q hq
    have hqB : q ∉ B := by
      intro hqB
      have : q ∈ B ∩ U := mem_inter.mpr ⟨hqB, (mem_inter.mp hq).2⟩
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
  have hB10 : B.card = 10 := (TwelveHighUpper.bare_row_card p).trans hp10
  have hContactLower : 3 ≤ bareContacts G (J \ H) p := by
    have hCLoss : (C \ J).card ≤ 1 := by
      have hSub : C \ J ⊆ B \ J := by
        intro x hx
        exact mem_sdiff.mpr ⟨hCsub (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
      exact (card_le_card hSub).trans hLost
    have hCret : 3 ≤ (C ∩ J).card := by
      have hPart := card_sdiff_add_card_inter C J
      change (C \ J).card + (C ∩ J).card = C.card at hPart
      rw [hCcard] at hPart
      omega
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G p) := by
      intro x hx
      have hxLow : x ∉ H := (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hx).1).1).2
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxLow⟩,
        (mem_filter.mp (mem_inter.mp hx).1).2⟩
    have hContactCard : (C ∩ J).card ≤ bareContacts G (J \ H) p := by
      change (C ∩ J).card ≤ ((J \ H).filter (Bare G p)).card
      exact card_le_card hSub
    exact hCret.trans hContactCard
  have hpNotU : p ∉ U := by
    intro hpU
    have hp8 := (mem_filter.mp hpU).2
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
  have hProfile := rank_eleven_five_eights_terminal_contact_profile c hH hAlpha hMany
    hpH hpNotU hJ hJ11 hpJ
  have hSelectedLowerProfile : 2 ≤
      (J ∩ H.filter fun y => spokes G H y = 8).card := by omega
  have hSelectedLower : 2 ≤ (J ∩ U).card := by
    simpa [U] using hSelectedLowerProfile
  have hContactNotFour : ¬ 4 ≤ bareContacts G (J \ H) p := by
    intro hRet
    exact rank_eleven_five_eights_no_terminal_four_spokes c hH hAlpha hMany
      hpH hpNotU hJ hJ11 hpJ hRet hSelected
  have hContact : bareContacts G (J \ H) p = 3 := by omega
  have hSelectedExact : (J ∩ U).card = 2 := by omega
  have hCLossExact : (C \ J).card = 1 := by
    have hCret : (C ∩ J).card = 3 := by
      have hSub : C ∩ J ⊆ (J \ H).filter (Bare G p) := by
        intro x hx
        have hxLow : x ∉ H := (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hx).1).1).2
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxLow⟩,
          (mem_filter.mp (mem_inter.mp hx).1).2⟩
      have hCard := card_le_card hSub
      change (C ∩ J).card ≤ bareContacts G (J \ H) p at hCard
      have hCLoss : (C \ J).card ≤ 1 := by
        have hSub' : C \ J ⊆ B \ J := by
          intro x hx
          exact mem_sdiff.mpr ⟨hCsub (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
        exact (card_le_card hSub').trans hLost
      have hLower : 3 ≤ (C ∩ J).card := by
        have hPart := card_sdiff_add_card_inter C J
        change (C \ J).card + (C ∩ J).card = C.card at hPart
        rw [hCcard] at hPart
        omega
      omega
    have hPart := card_sdiff_add_card_inter C J
    change (C \ J).card + (C ∩ J).card = C.card at hPart
    rw [hCcard, hCret] at hPart
    omega
  have hLostExact : (B \ J).card = 1 := by
    have hCLossSub : C \ J ⊆ B \ J := by
      intro x hx
      exact mem_sdiff.mpr ⟨hCsub (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    have hCard := card_le_card hCLossSub
    omega
  have hNewExact : (J \ B).card = 2 := by
    have hBpart := card_sdiff_add_card_inter B J
    have hJpart := card_sdiff_add_card_inter J B
    rw [hLostExact, hB10] at hBpart
    rw [inter_comm, hJ11] at hJpart
    omega
  exact ⟨hContact, by simpa [U] using hSelectedExact, hLostExact, hNewExact⟩

#print axioms rank_eleven_five_eights_ten_anchor_successor_exact_profile

end Erdos151.Order67
