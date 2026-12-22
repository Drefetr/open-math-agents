import Order67ThirteenHighTwelveWidePairGradeEleven

/-! At three marks an independent eleven of highs needs two omitted grades whose sum exceeds twenty. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem rank_twelve_original_three_marks_high_width_le_ten {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13) (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    (H.filter (fun z => spokes G H z = 8)).card = 3 →
    ∀ I : Finset (Fin 67), G.IsIndepSet I → (I ∩ H).card ≤ 10 := by
  intro H hm I hI
  by_contra! hW
  obtain ⟨P,hP,h11⟩ := exists_subset_card_eq (show 11 ≤ (I ∩ H).card by omega)
  have hPI : G.IsIndepSet P := by
    intro a ha b hb hab
    exact hI (mem_inter.mp (hP ha)).1 (mem_inter.mp (hP hb)).1 hab
  have hPos : 1 ≤ (H.filter (fun z => spokes G H z = 8)).card := by omega
  obtain ⟨hQ,_,hRow⟩ := AfterIsolation.original_positive_eleven_omitted_pair hG hc hn ha hPos P
    (hP.trans inter_subset_right) hPI h11
  have hH : H.card = 13 := hc
  have hHigh (z : Fin 67) (hz : z ∈ H) : 5 ≤ bareDegree G z := (by decide : 5 ≤ 6).trans (mem_filter.mp hz).2
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hBig
    exact hv (mem_filter.mpr ⟨mem_univ _,hBig⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have h := AfterIsolation.original_graph_after_isolation hG hc hn ha hPos
  obtain ⟨u,hu⟩ := card_pos.mp hPos
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) u)
  have hSel := AfterIsolation.positive_wide_pair_in_every_marked_terminal ctx hH ha hHigh h hPI hQ hRow huH hu8 e hm.le
  have hSum := (AfterIsolation.positive_wide_terminal_grade_sum ctx hH ha hHigh h hPI huH hu8 e hm.le hQ hSel).1
  have hEmpty := RankTwelveCrossing.thirteen_high_rank_twelve_eight_ten_empty hG hc hn ha
  have hCap := AfterIsolation.three_marks_high_grade_cap ctx hH ha hEmpty h hm
  have hMax := sum_le_sum (s := H \ P) (g := fun _ => 10) (fun z hz => hCap z (mem_sdiff.mp hz).1)
  rw [sum_const,hQ] at hMax
  norm_num at hMax
  omega

#print axioms rank_twelve_original_three_marks_high_width_le_ten
end Erdos151.Order67
