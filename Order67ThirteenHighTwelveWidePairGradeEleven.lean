import Order67ThirteenHighTwelveWideTwoColumnBudget
import Order67ThirteenHighTwelveGradeElevenPure

/-! The two highs outside any independent eleven are both pure grade eleven when there are one or two marks. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem positive_wide_terminal_grade_sum {G : SimpleGraph (Fin 67)} {H P : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ z ∈ H, 5 ≤ bareDegree G z) (h : Conclusion G H) (hI : G.IsIndepSet P)
    {u : Fin 67} (huH : u ∈ H) (hu8 : spokes G H u = 8) (e : Endpoint G H (bareRow G u))
    (hm : e.marks.card ≤ 3) (hQ : (H \ P).card = 2) (hSel : H \ P ⊆ e.J ∩ H) :
    21 ≤ (∑ z ∈ H \ P, bareDegree G z) ∧ (e.marks.card ≤ 2 → 22 ≤ ∑ z ∈ H \ P, bareDegree G z) := by
  let S := e.J ∩ H
  let Q := H \ P
  let T := S \ Q
  have huG := marked_grade h u huH hu8
  obtain ⟨h9,_,_,huJ,_,_,_,_,_⟩ := e.bare_row_support_bounds ctx hH ha hHigh huH (by omega)
  have hZero (z : Fin 67) (hz : z ∈ T) : bareContacts G H z = 0 := by
    obtain ⟨hzS,hzQ⟩ := mem_sdiff.mp hz
    obtain ⟨hzJ,hzH⟩ := mem_inter.mp hzS
    have hzP : z ∈ P := by by_contra hn; exact hzQ (mem_sdiff.mpr ⟨hzH,hn⟩)
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyH,hb⟩ := mem_filter.mp hy
    by_cases hyP : y ∈ P
    · exact hI hzP hyP hb.1.ne hb.1
    · exact e.independent hzJ (mem_inter.mp (hSel (mem_sdiff.mpr ⟨hyH,hyP⟩))).1 hb.1.ne hb.1
  have hTerm (z : Fin 67) (hz : z ∈ T) : bareDegree G z ≤ 7 + (if z ∈ e.marks then 1 else 0) := by
    have hzH := (mem_inter.mp (mem_sdiff.mp hz).1).2
    have hs := ctx.spokesCap z hzH
    have hb := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
    have hd := hZero z hz
    split
    next => omega
    next hn =>
      have hne : spokes G H z ≠ 8 := fun he => hn (mem_filter.mpr ⟨hzH,he⟩)
      omega
  have hBudget := sum_le_sum hTerm
  rw [sum_add_distrib,sum_const,← sum_filter,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hBudget
  have hMark : u ∈ e.marks := mem_filter.mpr ⟨huH,hu8⟩
  have hSmall : T.filter (fun z => z ∈ e.marks) ⊆ e.marks.erase u := by
    intro z hz
    obtain ⟨hzT,hzM⟩ := mem_filter.mp hz
    have hzJ := (mem_inter.mp (mem_sdiff.mp hzT).1).1
    exact mem_erase.mpr ⟨fun he => huJ (he ▸ hzJ),hzM⟩
  have hCount := card_le_card hSmall
  rw [card_erase_of_mem hMark] at hCount
  have hAdd := sum_sdiff (f := bareDegree G) hSel
  change (∑ z ∈ T, bareDegree G z) + (∑ z ∈ Q, bareDegree G z) = ∑ z ∈ S, bareDegree G z at hAdd
  have hTC : T.card = e.width-2 := by
    change (S \ Q).card = S.card-2
    rw [card_sdiff_of_subset hSel,hQ]
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  have hUpper := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + ∑ z ∈ S, bareDegree G z at hUpper
  have hF := e.raw_root_floor ctx huH huJ
  have hMin := card_le_card hSel
  change (H \ P).card ≤ e.width at hMin
  have hSize := e.bare_row_bounds
  obtain ⟨hSteps,hWidth,_,hContacts⟩ := hSize
  change e.raw ≥ e.floor+(e.totalContacts u-2)+e.lowExcess at hF
  change 21 ≤ (∑ z ∈ Q, bareDegree G z) ∧ (e.marks.card ≤ 2 → 22 ≤ ∑ z ∈ Q, bareDegree G z)
  rcases e.floor_cases h9 ha with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩
  · have hEmpty : T = ∅ := card_eq_zero.mp (by omega)
    simp only [hEmpty,sum_empty,zero_add] at hAdd
    omega
  · omega
  · omega
  · omega

theorem original_few_marks_eleven_highs_omit_two_pure_elevens {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13) (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    let m := (H.filter (fun z => spokes G H z = 8)).card
    1 ≤ m → m ≤ 2 → ∀ P : Finset (Fin 67), P ⊆ H → G.IsIndepSet P → P.card = 11 →
      G.IsIndepSet (H \ P : Finset (Fin 67)) ∧
      ∀ z ∈ H \ P, bareDegree G z = 11 ∧ PureAt G z ∧ G.degree z = 11 := by
  intro H m hm h2 P hP hI h11
  obtain ⟨hQ,hQI,hRow⟩ := original_positive_eleven_omitted_pair hG hc hn ha hm P hP hI h11
  have hH : H.card = 13 := hc
  have hHigh (z : Fin 67) (hz : z ∈ H) : 5 ≤ bareDegree G z := (by decide : 5 ≤ 6).trans (mem_filter.mp hz).2
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hBig
    exact hv (mem_filter.mpr ⟨mem_univ _,hBig⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have h := original_graph_after_isolation hG hc hn ha hm
  obtain ⟨u,hu⟩ := card_pos.mp hm
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) u)
  have h3 : e.marks.card ≤ 3 := h2.trans (by decide : 2 ≤ 3)
  have hSel := positive_wide_pair_in_every_marked_terminal ctx hH ha hHigh h hI hQ hRow huH hu8 e h3
  have hSum := (positive_wide_terminal_grade_sum ctx hH ha hHigh h hI huH hu8 e h3 hQ hSel).2 h2
  refine ⟨hQI,?_⟩
  intro z hz
  have hAdd := sum_erase_add (H \ P) (bareDegree G) hz
  have hOther := sum_le_sum (s := (H \ P).erase z) (g := fun _ => 11)
    (fun v hv => (h.2 v (mem_sdiff.mp (mem_erase.mp hv).2).1).1)
  rw [sum_const,card_erase_of_mem hz,hQ] at hOther
  norm_num at hOther
  have hcZ := (h.2 z (mem_sdiff.mp hz).1).1
  have hzG : bareDegree G z = 11 := by omega
  obtain ⟨_,_,_,_,hPure,hD⟩ := rank_twelve_original_grade_eleven_pure hG hc hn ha hzG
  exact ⟨hzG,hPure,hD⟩

#print axioms positive_wide_terminal_grade_sum
#print axioms original_few_marks_eleven_highs_omit_two_pure_elevens
end Erdos151.Order67.AfterIsolation
