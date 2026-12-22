import Order67ThirteenHighTwelveLeafCoreMarkRow
import Order67ThirteenHighTwelveThreeMarksMaxNinePure

/-! At most five selected nines rule out an ordinary nonbare low neighbour of a grade-eight leaf. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem leaf_core_eight_seven_low_pure {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 12) (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    (hN : ∀ J : Finset (Fin 67), G.IsIndepSet J →
      ((J ∩ H).filter (fun z => bareDegree G z=9)).card ≤ 5)
    {x : Fin 67} (hxH : x ∈ H) (hx8 : bareDegree G x = 8) (hx7 : spokes G H x = 7) :
    ∀ t ∉ H, G.Adj x t → Bare G x t := by
  intro t ht hxt
  by_contra hNot
  let A := bareRow G x
  let I := insert t A
  have htA : t ∉ A := fun hh => hNot (mem_filter.mp hh).2
  have hI : G.IsIndepSet I := indep_insert_of_misses (TwelveHighUpper.bare_row_independent x)
    (fun z hz htz => (mem_filter.mp hz).2.2 ⟨t,hxt.symm,htz⟩)
  have hAc : A.card = 8 := (TwelveHighUpper.bare_row_card x).trans hx8
  have hIc : I.card = 9 := by change (insert t A).card = 9; rw [card_insert_of_notMem htA,hAc]
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) x).1
  have hInt : I ∩ H = A ∩ H := by
    ext z
    simp only [I,mem_inter,mem_insert]
    constructor
    · rintro ⟨rfl | hA,hH⟩
      · exact (ht hH).elim
      · exact ⟨hA,hH⟩
    · exact fun hz => ⟨Or.inr hz.1,hz.2⟩
  have hiH : (I ∩ H).card = 1 := by rw [hInt]; change (bareRow G x ∩ H).card = 1; omega
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) hI
  have hs := e.size
  have hw := e.high_growth
  have hn := e.independent.card_le_indepNum.trans_eq ha
  have hKeep := e.retains_contacts A (subset_insert _ _)
  have htC : (A ∩ e.J).card ≤ e.totalContacts x := card_le_card (fun z hz =>
    mem_filter.mpr ⟨(mem_inter.mp hz).2,(mem_filter.mp (mem_inter.mp hz).1).2⟩)
  have hxJ : x ∉ e.J := by
    intro hxJ
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (A ∩ e.J).card by omega)
    have hAdj := (mem_filter.mp (mem_inter.mp hz).1).2.1
    exact e.independent hxJ (mem_inter.mp hz).2 hAdj.ne hAdj
  have hF := e.raw_root_floor ctx hxH hxJ
  have hRaw := leaf_core_endpoint_raw ctx e hCap
  have hFour := hN _ e.independent
  rcases e.floor_cases (by omega) ha with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ <;> omega

#print axioms leaf_core_eight_seven_low_pure
end Erdos151.Order67.AfterIsolation
