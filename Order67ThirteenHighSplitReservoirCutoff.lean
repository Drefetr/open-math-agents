import Order67ThirteenHighLargeGradeCutoff
import Order67ThirteenHighElevenSixHubLeafRows
import Order67ThirteenHighTenRootedAllMaskThreeLuna
import Order67ThirteenHighTwelveFewMarksNineNoWideEleven
import Order67ThirteenHighTwelveRegularReservoirCycles
import Order67ThirteenHighTwelveThreeMarksTenTwo

/-! The remaining contradictions after the rooted ten, degree-one hub and seventeen-low reservoir exclusions. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical

def RankTenJointRootCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  RankTenEdgeCoreRows G ∧ ∀ x : Fin 67, bareContacts G H x = 10 →
    let P := H.filter (Bare G x)
    let Q := H \ insert x P
    ∀ q ∈ Q, ∀ r ∈ Q, q ≠ r → ¬ (∀ y ∈ P, Bare G y q ∧ Bare G y r)

def RankElevenLeafCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  let P := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 6)
  RankElevenSixHubRows G ∧ ((∀ z ∈ H, spokes G H z ≤ 6) → (∀ z ∈ H, bareDegree G z = 9) →
    ∀ p ∈ P, (P.filter (Bare G p)).card = 1 →
      ∃ q ∈ bareRow G p ∩ H, spokes G H q = 4 ∧
        (∃! y, y ∈ bareRow G p ∩ H ∧ y ≠ q ∧ spokes G H y = 5) ∧
        ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
          OrdinaryEnlargementStep G (bareRow G p) J ∧ bareRow G p ∩ H ⊆ J ∧ q ∈ J ∧
          (J ∩ H).card = 5 ∧ ((J ∩ H).filter (fun z => spokes G H z = 6)).card = 3)

def RankTwelveSplitReservoirCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  let m := (H.filter (fun z => spokes G H z = 8)).card
  RankTwelveLargeGradeCuts G ∧
    (1 ≤ m → m ≤ 2 → (∀ z ∈ H, bareDegree G z ≤ 9) → ∀ I : Finset (Fin 67), G.IsIndepSet I → (I ∩ H).card ≤ 10) ∧
    (m = 3 → ∀ x ∈ H, bareDegree G x = 10 → 3 ≤ spokes G H x ∧ spokes G H x ≤ 5) ∧
    (m = 3 → (∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) → AfterIsolation.RegularSplitSeventeen G H)

private theorem split_cut_context {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G = 13)
    (hn : ∀ S, Safe G S → S.card ≤ 13) :
    ManyHigh.Context G ((univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)) := by
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  have hH : H.card = 13 := hc
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hg
    exact hz (mem_filter.mpr ⟨mem_univ _,hg⟩)
  exact ⟨hG,hn,by change H.card ≤ 14; omega,hLow,fun z _ => bare_low_spokes_le_eight hG hn hLow z⟩

theorem rank_ten_original_joint_root_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 10) : RankTenJointRootCuts G := by
  have ctx := split_cut_context hG hc hn
  refine ⟨rank_ten_original_edge_core_rows hG hc hn ha,?_⟩
  intro x hx P Q q hq r hr hne
  exact RankTenJoint.top_high_contact_all_mask_three_impossible ctx hc ha (fun z hz => (mem_filter.mp hz).2) hx hq hr hne

theorem rank_eleven_original_leaf_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 11) : RankElevenLeafCuts G := by
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  have ctx := split_cut_context hG hc hn
  refine ⟨rank_eleven_original_six_hub_rows hG hc hn ha,?_⟩
  intro hSp hGrade p hp hLeaf
  obtain ⟨hpH,_,hp6⟩ := mem_filter.mp hp
  obtain ⟨q,hq,y,hy,hq4,_⟩ := rank_eleven_degree_one_hub_leaf_row_profile ctx hc ha hSp hGrade hpH hp6 hLeaf
  obtain ⟨J,hJ,hLoc,hStep,hWidth,hOld,hqJ,hEach,hFive,_,_⟩ :=
    rank_eleven_exception_served_hub_ten_profile ctx hc ha hSp hGrade hpH hp6 hq (Or.inr hq4)
  have hEach4 := fun z hz hne => (hEach z hz hne).2 hq4
  exact ⟨q,hq,hq4,rank_eleven_c4_leaf_has_unique_five_spoke_old_contact hSp hGrade hpH hp6 hq hq4 hLeaf J hOld hqJ hEach4,
    J,hJ,hLoc,hStep,hOld,hqJ,hWidth,rank_eleven_c4_leaf_terminal_exactly_three_selected_hubs
      hSp hGrade hpH hp6 hq hq4 hLeaf J hWidth hOld hqJ hEach4 (hFive hq4)⟩

theorem rank_twelve_original_split_reservoir_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 12) : RankTwelveSplitReservoirCuts G := by
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  let m := (H.filter (fun z => spokes G H z = 8)).card
  have ctx := split_cut_context hG hc hn
  have hHi (z : Fin 67) (hz : z ∈ H) : 6 ≤ bareDegree G z := (mem_filter.mp hz).2
  have hH : H.card = 13 := hc
  refine ⟨rank_twelve_original_large_grade_cuts hG hc hn ha,?_,?_,AfterIsolation.rank_twelve_original_regular_split_seventeen hG hc hn ha⟩
  · intro hPos hFew hGrade I hI
    exact AfterIsolation.few_marks_grade_nine_independent_high_width_le_ten ctx hH ha
      (fun z hz => (by decide : 5 ≤ 6).trans (hHi z hz)) (AfterIsolation.original_graph_after_isolation hG hc hn ha hPos)
      hGrade hPos hFew hI
  · intro hm x hx hg
    change m = 3 at hm
    have hPos : 1 ≤ m := by omega
    have h := AfterIsolation.original_graph_after_isolation hG hc hn ha hPos
    have hP := RankTwelveCrossing.thirteen_high_rank_twelve_eight_ten_empty hG hc hn ha
    have h2 := RankTwelveSupport.three_marks_no_grade_ten_two_spokes ctx hH ha hHi hP h hm hx hg
    change spokes G H x ≠ 2 at h2
    have hSp := (AfterIsolation.original_positive_high_width_and_spokes hG hc hn ha hPos).2 x hx
    change bareDegree G x + m ≤ 11 + spokes G H x at hSp
    have hLimit := (h.2 x hx).2 hg.ge
    change bareDegree G x + spokes G H x ≤ 15 at hLimit
    change 3 ≤ spokes G H x ∧ spokes G H x ≤ 5
    omega

theorem safe_fourteen_of_thirteen_high_remaining_split_reservoir_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenJointRootCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenLeafCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveSplitReservoirCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) : ∃ S, 14 ≤ S.card ∧ Safe G S :=
  safe_fourteen_of_thirteen_high_remaining_large_grade_cuts
    (fun F hF hH hn ha _ => excludeTen F hF hH hn ha (rank_ten_original_joint_root_cuts hF hH hn ha))
    (fun F hF hH hn ha _ => excludeEleven F hF hH hn ha (rank_eleven_original_leaf_cuts hF hH hn ha))
    (fun F hF hH hn ha _ => excludeTwelve F hF hH hn ha (rank_twelve_original_split_reservoir_cuts hF hH hn ha)) hG hHigh

theorem transversal_of_thirteen_high_remaining_split_reservoir_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenJointRootCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenLeafCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveSplitReservoirCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) : G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_split_reservoir_cuts excludeTen excludeEleven excludeTwelve hG hHigh)

#print axioms rank_ten_original_joint_root_cuts
#print axioms rank_eleven_original_leaf_cuts
#print axioms rank_twelve_original_split_reservoir_cuts
#print axioms safe_fourteen_of_thirteen_high_remaining_split_reservoir_cuts
#print axioms transversal_of_thirteen_high_remaining_split_reservoir_cuts
end Erdos151.Order67
