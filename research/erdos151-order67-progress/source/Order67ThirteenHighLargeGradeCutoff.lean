import Order67ThirteenHighCutsAndHubsCutoff
import Order67ThirteenHighElevenSixHubThreeSpokeRoots
import Order67ThirteenHighTenRootedHighContactChildLuna
import Order67ThirteenHighTwelveLargeGradeCuts

/-! Remaining contradictions after the high-contact, six-hub and marked-endpoint reductions. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical

def RankTenEdgeCoreRows (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  RankTenRemainingShapes G ∧ ∀ x : Fin 67,
    let P := H.filter (Bare G x)
    let Q := H \ insert x P
    (bareContacts G H x = 10 → ∀ y ∈ P, bareDegree G y = 9 → ∃ z ∈ Q, Bare G y z) ∧
    (bareContacts G H x = 10 → ∀ q ∈ Q, ∀ r ∈ Q, Bare G q r → ¬ (∀ y ∈ P, Bare G y q)) ∧
    ((∃ u ∈ Q, ∃ v ∈ Q, Bare G u v) →
      ((bareDegree G x = 10 → bareContacts G H x = 9 → ∀ y ∈ P, bareDegree G y = 9 →
        PureAt G y ∧ 6 ≤ spokes G H y) ∧
       (bareContacts G H x = 10 → ∀ y ∈ P, bareDegree G y = 9 →
        bareContacts G H y = 2 ∧ spokes G H y = 7 ∧ PureAt G y)))

def RankElevenSixHubRows (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  let P := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 6)
  RankElevenResidualHubs G ∧ ((∀ z ∈ H, spokes G H z ≤ 6) → (∀ z ∈ H, bareDegree G z = 9) →
    P.card = 6 → (P.filter (fun p => ∃ q ∈ bareRow G p ∩ H, spokes G H q = 3)).card ≤ 2 ∧
    ∀ p ∈ P, ∀ q ∈ bareRow G p ∩ H, spokes G H q = 4 →
      ∃ T : Finset (Fin 67), T ⊆ P.erase p ∧ 3 ≤ T.card ∧ T.card ≤ 4 ∧
        (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ Bare G x y) ∧ (∀ x ∈ P, Bare G p x → x ∈ T))

private theorem original_context {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G = 13)
    (hn : ∀ S, Safe G S → S.card ≤ 13) :
    ManyHigh.Context G ((univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)) := by
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  have hH : H.card = 13 := hc
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hg
    exact hv (mem_filter.mpr ⟨mem_univ _,hg⟩)
  exact ⟨hG,hn,by change H.card ≤ 14; omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩

theorem rank_ten_original_edge_core_rows {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 10) : RankTenEdgeCoreRows G := by
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  have ctx := original_context hG hc hn
  have hH : H.card = 13 := hc
  have hHigh (y : Fin 67) (hy : y ∈ H) : 6 ≤ bareDegree G y := (mem_filter.mp hy).2
  refine ⟨rank_ten_original_remaining_shapes hG hc hn ha,?_⟩
  intro x P Q
  refine ⟨RankTenJoint.top_high_contact_grade_nine_reaches_omitted_high ctx hH ha hHigh,
    fun hc q hq r hr hqr => RankTenJoint.top_high_contact_uniform_edge_endpoint_impossible ctx hH ha hHigh hc q r hq hr hqr,?_⟩
  intro hEdge
  obtain ⟨u,hu,v,hv,huv⟩ := hEdge
  exact ⟨fun hb hx => RankTenJoint.next_high_contact_edge_core_grade_nine_rows_pure ctx hH ha hHigh hb hx ⟨u,v,hu,hv,huv⟩,
    fun hx => RankTenJoint.top_high_contact_edge_core_grade_nine_rows_saturated ctx hH ha hHigh hx ⟨u,v,hu,hv,huv⟩⟩

theorem rank_eleven_original_six_hub_rows {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 11) : RankElevenSixHubRows G := by
  have ctx := original_context hG hc hn
  refine ⟨rank_eleven_original_residual_hubs hG hc hn ha,?_⟩
  intro hSp hGrade hSix
  exact ⟨rank_eleven_exact_six_three_spoke_served_roots_card_le_two ctx hc ha hSp hGrade hSix,
    fun _ hp _ hq hq4 => rank_eleven_exact_six_c4_terminal_hub_neighbors ctx hc ha hSp hGrade hSix
      (mem_filter.mp hp).1 (mem_filter.mp hp).2.2 hq hq4⟩

theorem safe_fourteen_of_thirteen_high_remaining_large_grade_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenEdgeCoreRows F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenSixHubRows F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveLargeGradeCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    ∃ S, 14 ≤ S.card ∧ Safe G S :=
  safe_fourteen_of_thirteen_high_remaining_cuts_and_hubs
    (fun F hF hH hn ha _ => excludeTen F hF hH hn ha (rank_ten_original_edge_core_rows hF hH hn ha))
    (fun F hF hH hn ha _ => excludeEleven F hF hH hn ha (rank_eleven_original_six_hub_rows hF hH hn ha))
    (fun F hF hH hn ha _ => excludeTwelve F hF hH hn ha (rank_twelve_original_large_grade_cuts hF hH hn ha))
    hG hHigh

theorem transversal_of_thirteen_high_remaining_large_grade_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenEdgeCoreRows F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenSixHubRows F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveLargeGradeCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_large_grade_cuts excludeTen excludeEleven excludeTwelve hG hHigh)

#print axioms rank_ten_original_edge_core_rows
#print axioms rank_eleven_original_six_hub_rows
#print axioms safe_fourteen_of_thirteen_high_remaining_large_grade_cuts
#print axioms transversal_of_thirteen_high_remaining_large_grade_cuts
end Erdos151.Order67
