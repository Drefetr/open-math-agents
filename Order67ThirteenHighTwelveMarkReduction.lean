import Order67ThirteenHighTwelveElevenTwoImpossible
import Order67ThirteenHighTwelveAtMostThreeMarks
import Order67ThirteenHighTwelveElevenThreeImpossible
import Order67ThirteenHighTwelveHighEdge
import Order67ThirteenHighTwelveFourLeafGraph
import Order67ThirteenHighTwelveThreeOmitted
import Order67ThirteenHighTwelveWidthEightCore
import Order67ThirteenHighTwelveLeafReplayFirst
import Order67ThirteenHighTwelveMaximumCore
import Order67ThirteenHighTwelveThreeMarksTwelveLowOrdinary

/-! Remaining original-graph cases at independence twelve after the four- and five-mark exclusions. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

def RankTwelveMarkCases (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
  let m := (H.filter (fun x => spokes G H x = 8)).card
  (m = 0 ∧ (∃ x ∈ H, bareDegree G x = 10) ∧
    (∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7) ∧
    (∃ (k : Fin 1897) (p : Fin 4 → Fin 9), Monotone p ∧
      ¬ (k = 5 ∧ p = RankTwelveSupport.firstReplayParents) ∧
      RankTwelveSupport.Feasible (fourLeafFinGraph (atlasGraphAtNine k) p)) ∧
    (∃ (r w : ℕ) (hw : r+w=13) (B : SimpleGraph (Fin r)) (m : Fin w → ℕ),
      3 ≤ r ∧ r ≤ 5 ∧ B ∈ RankTwelveSupport.smallCoreList r ∧ Monotone m ∧
      (∀ j, m j < 2^r) ∧ RankTwelveSupport.CutPossible hw B m) ∧
    ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 12 →
      8 ≤ (I ∩ H).card ∧ 3 ≤ (H \ I).card ∧ (H \ I).card ≤ 5 ∧
      ((I ∩ H).card = 8 →
        (∃ x ∈ H \ I, ∃ y ∈ H \ I, bareDegree G x = 10 ∧ Bare G x y) ∧
        ((∀ x ∈ H \ I, bareContacts G (H \ I) x ≤ 2) →
          ∃ T ⊆ H \ I, G.IsIndepSet T ∧ T.card = 3)) ∧
      ((I ∩ H).filter (fun x => 2 ≤ bareContacts G H x)).card ≤ 2 ∧
      (∀ x ∈ I ∩ H, bareDegree G x ≤ 9 ∧ bareContacts G H x ≤ 4) ∧
      4 ≤ ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ∧
      ∃ (k : Fin 1897) (parent : Fin 4 → Fin 9) (e : (Fin 9 ⊕ Fin 4) ↪ Fin 67),
        univ.map e = H ∧
        (∀ i j, (fourLeafGraph (atlasGraphAtNine k) parent).Adj i j ↔ Bare G (e i) (e j)) ∧
        ∀ a, e (.inr a) ∈ I ∧ bareDegree G (e (.inr a)) = 8 ∧
          spokes G H (e (.inr a)) = 7 ∧ e (.inl (parent a)) ∉ I) ∨
  (1 ≤ m ∧ m ≤ 3 ∧ AfterIsolation.Conclusion G H ∧
    (∀ x ∈ H, bareDegree G x ≤ 9 + (7 - spokes G H x)) ∧
    (m = 3 → ∀ x ∈ H, bareDegree G x ≤ 10) ∧
    (m = 3 → (∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) →
      ∀ x ∈ H, spokes G H x ≠ 8 → ∃ e : LocalEndpoint.Endpoint G H (ManyHigh.bareRow G x),
        e.J.card = 12 ∧ e.width = 8 ∧ ∃ D : Finset (Fin 67), D ⊆ ElevenHighThirteen.lows H ∧
          12 ≤ D.card ∧ (∀ l ∈ D, ∀ z ∈ e.J ∩ H, ¬ G.Adj z l) ∧
          ∀ T ⊆ D, G.IsIndepSet T → T.card ≤ 4) ∧
    ∀ x ∈ H, bareDegree G x = 11 →
      2 * m + spokes G H x ≤ 9 ∧
      (2 < 2 * m + spokes G H x → ∀ y, G.Adj x y → Bare G x y))

theorem rank_twelve_original_mark_cases {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 12) : RankTwelveMarkCases G := by
  let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
  let M := H.filter (fun x => spokes G H x = 8)
  have hH : H.card = 13 := hHigh
  have hLow (x : Fin 67) (hx : x ∉ H) : bareDegree G x ≤ 5 := by
    by_contra! hb
    exact hx (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have hSp (x : Fin 67) (_ : x ∈ H) : spokes G H x ≤ 8 := bare_low_spokes_le_eight hG hNo14 hLow x
  have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSp⟩
  by_cases hZero : M.card = 0
  · have h7 (x : Fin 67) (hx : x ∈ H) : spokes G H x ≤ 7 := by
      have hs := hSp x hx
      by_contra! hh
      have hm : x ∈ M := mem_filter.mpr ⟨hx,by omega⟩
      have hp := card_pos.mpr ⟨x,hm⟩
      omega
    have ⟨ht,ha⟩ := rank_twelve_no_eight_weighted_grade_ten_no_nine_seven hG hHigh hNo14 hAlpha h7
    obtain ⟨k,p,hMon,hSep,hFeas⟩ :=
      RankTwelveSupport.four_leaf_avoids_first_of_original hG hHigh hNo14 hAlpha h7
    have transport (F : SimpleGraph (Fin 13)) (D E : DecidableRel F.Adj) :
        @RankTwelveSupport.Feasible F D → @RankTwelveSupport.Feasible F E := Subsingleton.elim D E ▸ id
    refine Or.inl ⟨hZero,ht,ha,⟨k,p,hMon,hSep,transport _ _ _ hFeas⟩,
      RankTwelveSupport.three_to_five_cut_of_original hG hHigh hNo14 hAlpha h7,?_⟩
    intro I hI hn
    obtain ⟨hw,hO,hE,hC,_⟩ := rank_twelve_no_mark_maximum_core ctx hH hAlpha h7 ha hI hn
    exact ⟨hw,(RankTwelveSupport.rank_twelve_zero_mark_maximum_omits_three_highs hG hHigh hNo14 hAlpha hI hn h7).1,
      hO,rank_twelve_width_eight_sparse_core_has_triple hG hHigh hNo14 hAlpha hI hn h7,
      hE,hC,rank_twelve_no_eight_original_maximum_four_eight_seven hG hHigh hNo14 hAlpha h7 I hI hn,
      rank_twelve_no_mark_four_leaf_graph hG hHigh hNo14 hAlpha hI hn h7⟩
  · have hPos : 1 ≤ M.card := by omega
    have h := AfterIsolation.original_graph_after_isolation hG hHigh hNo14 hAlpha hPos
    refine Or.inr ⟨hPos,thirteen_high_rank_twelve_eight_spoke_count_le_three hG hHigh hNo14 hAlpha,h,
      SevenSpokes.original_graph_pointwise_grade_spoke_cap hG hHigh hNo14 hAlpha,?_⟩
    constructor
    · intro hm x hx
      change M.card = 3 at hm
      change x ∈ H at hx
      by_contra! hBig
      have hTop := (h.2 x hx).1
      have hb : bareDegree G x = 11 := by omega
      have hx8 : spokes G H x ≠ 8 := fun h8 => by have := AfterIsolation.marked_grade h x hx h8; omega
      have hN := AfterIsolation.high_neighbours_and_marks (H := H) h hH hx hx8
      change bareContacts G H x + M.card ≤ 12 at hN
      have hs := (AfterIsolation.grade_eleven_spokes_and_purity (H := H) ctx hH hAlpha h hx hb).1
      change 2 * M.card + spokes G H x ≤ 9 at hs
      obtain ⟨hcut,heq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
      have hc : spokes G H x = 2 ∨ spokes G H x = 3 := by omega
      rcases hc with h2 | h3
      · exact AfterIsolation.three_marks_no_eleven_two ctx hH hAlpha
          (RankTwelveCrossing.thirteen_high_rank_twelve_eight_ten_empty hG hHigh hNo14 hAlpha) h hm hx hb h2
      · exact AfterIsolation.three_marks_no_eleven_three ctx hH hAlpha h hm hx hb h3
    · constructor
      · intro hm hRows x hx hc
        exact AfterIsolation.three_marks_all_nine_seven_ordinary_twelve_low_reservoir ctx hH hAlpha
          (RankTwelveCrossing.thirteen_high_rank_twelve_eight_ten_empty hG hHigh hNo14 hAlpha) h hm hRows hx hc
      · intro x hx hb
        exact AfterIsolation.grade_eleven_spokes_and_purity ctx hH hAlpha h hx hb

#print axioms rank_twelve_original_mark_cases
end Erdos151.Order67
