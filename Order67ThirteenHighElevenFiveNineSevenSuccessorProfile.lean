import Order67ThirteenHighElevenFiveNineSevenStart

/-! The first (9,7) successor's selected isolated-hub profile. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
/-- A ten-set successor of a (9,7) bare neighborhood retains six spokes and
can select at most two of the five isolated eight-spoke hubs. -/
theorem rank_eleven_five_eights_nine_seven_ten_successor_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp9 : bareDegree G p = 9) (hp7 : spokes G H p = 7) :
    ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ K.card = 10 ∧
      6 ≤ bareContacts G (K \ H) p ∧
      (K ∩ H.filter fun y => spokes G H y = 8).card ≤ 2 := by
  classical
  let U := H.filter fun y => spokes G H y = 8
  let B := bareRow G p
  have hB : G.IsIndepSet B := TwelveHighUpper.bare_row_independent p
  have hB9 : B.card = 9 := (TwelveHighUpper.bare_row_card p).trans hp9
  have hNotLocal := rank_eleven_five_eights_nine_seven_bare_set_not_local
    c hH hAlpha hMany hpH hp9 hp7
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hB hNotLocal
  have hK10 : K.card = 10 := by rw [hStep.size, hB9]
  have hChain : EnlargementChain B K 1 :=
    .step hStep.size hStep.lost (.refl K)
  have hNew : (K \ B).card ≤ 2 := (enlargement_chain_bounds hChain).2.2
  have hBU : B ∩ U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hqU := (mem_inter.mp hq).2
    have hqB := (mem_inter.mp hq).1
    exact (rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
      (mem_filter.mp hqU).1 (mem_filter.mp hqU).2 hpH
      (mem_filter.mp hqB).2.1.symm).elim
  have hSub : K ∩ U ⊆ K \ B := by
    intro q hq
    have hqU := (mem_inter.mp hq).2
    have hqNotB : q ∉ B := by
      intro hqB
      have : q ∈ B ∩ U := mem_inter.mpr ⟨hqB, hqU⟩
      rw [hBU] at this
      exact Finset.notMem_empty q this
    exact mem_sdiff.mpr ⟨(mem_inter.mp hq).1, hqNotB⟩
  have hSelected : (K ∩ U).card ≤ 2 := (card_le_card hSub).trans hNew
  have hRet : 6 ≤ bareContacts G (K \ H) p := by
    let C := (ElevenHighThirteen.lows H).filter (Bare G p)
    have hCcard : C.card = 7 := by
      change spokes G H p = 7
      simpa [C, spokes] using hp7
    have hCsubset : C ⊆ B := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
    have hLoss : (C \ K).card ≤ 1 := by
      have hSubC : C \ K ⊆ B \ K := by
        intro x hx
        exact mem_sdiff.mpr ⟨hCsubset (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
      exact (card_le_card hSubC).trans hStep.lost
    have hRetC : 6 ≤ (C ∩ K).card := by
      have hPart := card_sdiff_add_card_inter C K
      change (C \ K).card + (C ∩ K).card = C.card at hPart
      omega
    have hContactSub : C ∩ K ⊆ (K \ H).filter (Bare G p) := by
      intro x hx
      have hxC := (mem_inter.mp hx).1
      have hxK := (mem_inter.mp hx).2
      have hxLow := (mem_sdiff.mp (mem_filter.mp hxC).1).2
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxK, hxLow⟩,
        (mem_filter.mp hxC).2⟩
    have hCard := card_le_card hContactSub
    change (C ∩ K).card ≤ bareContacts G (K \ H) p at hCard
    omega
  refine ⟨K, hK, hK10, hRet, ?_⟩
  simpa [U] using hSelected

#print axioms rank_eleven_five_eights_nine_seven_ten_successor_profile

end Erdos151.Order67
