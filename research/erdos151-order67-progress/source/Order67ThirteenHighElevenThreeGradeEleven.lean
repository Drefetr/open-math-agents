import Order67ThirteenHighElevenThreeIsolation

/-! Exclusion of bare degree eleven with three isolated eight-spoke highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_three_eights_no_bare_degree_eleven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hThree : (isolates G H).card = 3) (huH : u ∈ H) : bareDegree G u ≠ 11 := by
  intro hu11
  let B := bareRow G u
  let U := isolates G H
  have hIso := rank_eleven_three_eights_high_isolation c hH hAlpha hThree
  have hB : G.IsIndepSet B := TwelveHighUpper.bare_row_independent u
  have hB11 : B.card = 11 := (TwelveHighUpper.bare_row_card u).trans hu11
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have huU : u ∉ U := by
    intro h
    have h5 := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha huH hu11
    have h8 := (mem_filter.mp h).2
    omega
  have hBU : B ∩ U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvB,hvU⟩ := mem_inter.mp hv
    exact hIso v hvU u huH (mem_filter.mp hvB).2.1.symm
  have hSpan : insert u U ⊆ H := insert_subset huH isolates_subset
  have hSpanCard : (H \ insert u U).card = 9 := by
    rw [card_sdiff_of_subset hSpan,card_insert_of_notMem huU,show U.card = 3 from hThree,hH]
  have hSub : B ∩ H ⊆ H \ insert u U := by
    intro v hv
    obtain ⟨hvB,hvH⟩ := mem_inter.mp hv
    refine mem_sdiff.mpr ⟨hvH,?_⟩
    rintro hv
    rcases mem_insert.mp hv with rfl | hvU
    · exact huB hvB
    · exact hIso v hvU u huH (mem_filter.mp hvB).2.1.symm
  have hWidth := card_le_card hSub
  rw [hSpanCard] at hWidth
  have hRet : bareContacts G (B \ H) u = spokes G H u := by
    unfold bareContacts spokes ElevenHighThirteen.lows
    congr 1
    ext v
    simp only [B,bareRow,mem_filter,mem_sdiff,mem_univ,true_and]
    tauto
  have hDegree := (bare_row_cut (G := G) (H := H) u).1
  change (B ∩ H).card + spokes G H u = bareDegree G u at hDegree
  have hLoc := ordinary_local_of_maximum_independent hB (hB11.trans hAlpha.symm)
  have hEff : 74 ≤ effective G B := effective_floor_at_local_eleven c.fourFree c.no14 hB hLoc hB11
  have hBudget := rank_eleven_isolated_marked_budget c hH hIso hB (mem_sdiff.mpr ⟨huH,huB⟩)
  rw [hThree,hB11,hBU,card_empty,if_neg huU,hRet] at hBudget
  omega

#print axioms rank_eleven_three_eights_no_bare_degree_eleven
end Erdos151.Order67
