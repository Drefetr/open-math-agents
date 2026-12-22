import Order67ThirteenHighElevenTwoNearNine

/-! An isolated eight-spoke high has no ordinary neighbor beyond its bare row. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_two_eights_isolate_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2) (hu : u ∈ isolates G H) :
    ∀ v, G.Adj u v → Bare G u v := by
  intro v huv
  by_contra hNot
  let C := bareRow G u
  let J := insert v C
  have hIso := rank_eleven_two_eights_high_isolation c hH hAlpha hTwo
  have hvH : v ∉ H := fun h => hIso u hu v h huv
  have hvC : v ∉ C := fun h => hNot (mem_filter.mp h).2
  have hC8 : C.card = 8 := (TwelveHighUpper.bare_row_card u).trans
    (rank_eleven_isolated_high_grade_eight hIso hu)
  have hCL : C ⊆ J \ H := by
    intro z hz
    exact mem_sdiff.mpr ⟨mem_insert_of_mem hz,fun hzH => hIso u hu z hzH (mem_filter.mp hz).2.1⟩
  have hJ : G.IsIndepSet J := indep_insert_of_misses (TwelveHighUpper.bare_row_independent u)
    (fun z hz hvz => (mem_filter.mp hz).2.2 ⟨v,huv.symm,hvz⟩)
  have hJ9 : J.card = 9 := by rw [card_insert_of_notMem hvC,hC8]
  have hJh : J ∩ H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hzJ,hzH⟩ := mem_inter.mp hz
    rcases mem_insert.mp hzJ with h | h
    · exact hvH (h ▸ hzH)
    · exact (mem_sdiff.mp (hCL h)).2 hzH
  have hCont : 8 ≤ bareContacts G (J \ H) u := hC8 ▸
    card_le_card (fun z hz => mem_filter.mpr ⟨hCL hz,(mem_filter.mp hz).2⟩)
  -- The step can introduce at most two high vertices, starting from none.
  obtain ⟨K,_,hStep,_,ht,_⟩ := rank_eleven_two_eights_near_nine_successor
    c hH hAlpha hTwo hu hJ hJ9 (by rw [hJh,card_empty]; decide) (by omega)
  have hChain : EnlargementChain J K 1 := .step hStep.size hStep.lost (.refl K)
  have hh := enlargement_chain_high_count (H := H) hChain
  rw [hJh,card_empty,ht] at hh
  omega

#print axioms rank_eleven_two_eights_isolate_pure
end Erdos151.Order67
