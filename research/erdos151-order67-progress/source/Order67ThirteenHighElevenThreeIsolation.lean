import Order67ThirteenHighElevenThreeTerminal

/-! The three eight-spoke highs have no ordinary high edges. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bare_row_cut)

open Classical in
theorem rank_eleven_three_eights_high_isolation
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hThree : (isolates G H).card = 3) :
    ∀ u ∈ isolates G H, ∀ v ∈ H, ¬G.Adj u v := by
  let U := isolates G H
  have hUH : U ⊆ H := isolates_subset
  have hSym {s t : Fin 67} (h : Bare G s t) : Bare G t s :=
    ⟨h.1.symm,fun ⟨z,hzt,hzs⟩ => h.2 ⟨z,hzs,hzt⟩⟩
  have hMiss (u v : Fin 67) (hu : u ∈ U) (huv : G.Adj u v) :
      ∀ x ∈ (lows H).filter (Bare G u), ¬G.Adj v x := by
    intro x hx hvx
    exact (mem_filter.mp hx).2.2 ⟨v,huv.symm,hvx⟩
  have hMixed (u : Fin 67) (hu : u ∈ U) (v : Fin 67) (hv : v ∈ H) (hvU : v ∉ U) :
      ¬G.Adj u v := by
    intro huv
    have hu8 := (mem_filter.mp hu).2
    obtain ⟨J,hJ,hvJ,_,hAll,hRet,_,hPure⟩ := rank_eleven_three_eights_missed_high_exact c hH hAlpha
      hThree (hUH hu) hu8 hv huv.ne.symm (hMiss u v hu huv)
    have hv8 : spokes G H v ≠ 8 := fun he => hvU (mem_filter.mpr ⟨hv,he⟩)
    have huvB := hSym (hPure v (mem_inter.mpr ⟨hvJ,hv⟩) hv8 u huv.symm)
    have hSub : insert v ((J \ H).filter (Bare G u)) ⊆ J.filter (Bare G u) :=
      insert_subset (mem_filter.mpr ⟨hvJ,huvB⟩) (filter_subset_filter _ sdiff_subset)
    have hh := card_le_card hSub
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hv)] at hh
    change bareContacts G (J \ H) u + 1 ≤ bareContacts G J u at hh
    omega
  intro u hu v hv huv
  by_cases hvU : v ∈ U
  swap
  · exact hMixed u hu v hv hvU huv
  have hu8 := (mem_filter.mp hu).2
  obtain ⟨J,hJ,_,hk,_,hRet,hEq,_⟩ := rank_eleven_three_eights_missed_high_exact c hH hAlpha
    hThree (hUH hu) hu8 hv huv.ne.symm (hMiss u v hu huv)
  change (J ∩ U).card = 2 at hk
  have huJ : u ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hSub : insert u (J ∩ U) ⊆ U := insert_subset hu inter_subset_right
  have hU : insert u (J ∩ U) = U := eq_of_subset_of_card_le hSub (by
    rw [card_insert_of_notMem (fun h => huJ (mem_inter.mp h).1),hk,show U.card = 3 from hThree])
  have hRow : J ∩ U ⊆ H.filter (Bare G u) := by
    intro x hx
    obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
    have hxH := hUH hxU
    have hx8 := (mem_filter.mp hxU).2
    have hx9 := hEq x (mem_inter.mpr ⟨hxJ,hxH⟩)
    obtain ⟨hCut,hCard⟩ := bare_row_cut (G := G) (H := H) x
    rw [hCard] at hCut
    change bareContacts G H x + spokes G H x = bareDegree G x at hCut
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < bareContacts G H x by omega)
    obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
    have hyU : y ∈ U := by
      by_contra hn
      exact hMixed x hxU y hyH hn hxy.1
    rw [←hU,mem_insert] at hyU
    rcases hyU with rfl | hyJ
    · exact mem_filter.mpr ⟨hxH,hSym hxy⟩
    · exact (hJ hxJ (mem_inter.mp hyJ).1 hxy.1.ne hxy.1).elim
  have hLe := card_le_card hRow
  change (J ∩ U).card ≤ bareContacts G H u at hLe
  have hOne := rank_eleven_eight_spoke_high_contacts_le_one c hH hAlpha (hUH hu) hu8
  omega

#print axioms rank_eleven_three_eights_high_isolation
end Erdos151.Order67
