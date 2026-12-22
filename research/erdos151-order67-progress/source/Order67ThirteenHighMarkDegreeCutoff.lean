import Order67ThirteenHighThreeMarkDegreeCutoff
import Order67ThirteenHighTwelveTwoMarkGradeNineExcluded
import Order67ThirteenHighTenEightNeighbourContacts
import Order67ThirteenHighTwelveThreeMarkSubcubic

/-! Original-graph restrictions at independence ten and twelve. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem rank_twelve_original_few_marks_need_grade_ten {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    let M := H.filter fun z => spokes G H z = 8
    M.card ≤ 2 → ∃ z ∈ H, 10 ≤ bareDegree G z := by
  intro H M hTwo
  have hPos : 1 ≤ M.card := (rank_twelve_original_positive_mark_cases hG hc hn ha).2.1
  by_cases hOne : M.card = 1
  · exact AfterIsolation.rank_twelve_original_one_mark_needs_grade_ten hG hc hn ha hOne
  · have hEq : M.card = 2 := by omega
    exact AfterIsolation.rank_twelve_original_two_marks_need_grade_ten hG hc hn ha hEq

def RankTwelveMarkDegreeCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
  let M := H.filter fun z => spokes G H z = 8
  RankTwelvePositiveDegreeCuts G ∧
    (M.card ≤ 2 → ∃ z ∈ H, 10 ≤ bareDegree G z ∧ 5 ≤ bareContacts G H z) ∧
    (M.card = 3 → (∀ z ∈ H \ M, bareContacts G H z ≤ 3) →
      ∃ z ∈ H \ M, spokes G H z = 7 ∧ bareContacts G H z ≤ 2)

def RankTenNeighbourContactCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
  RankTenEightContactCuts G ∧ ∀ x, bareDegree G x = 10 → bareContacts G H x = 8 →
    RankTenJoint.bareHighExcess G H (ManyHigh.bareRow G x) ≤ 12 ∧
    (∑ y ∈ H.filter (Bare G x), bareContacts G H y) ≤ 22 ∧
    (∑ y ∈ H.filter (Bare G x), bareContacts G (H \ insert x (H.filter (Bare G x))) y) ≤ 14

theorem rank_ten_original_neighbour_contact_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 10) : RankTenNeighbourContactCuts G :=
  ⟨rank_ten_original_eight_contact_cuts hG hc hn ha,
    RankTenJoint.rank_ten_original_eight_neighbours_contact_bound hG hc hn ha⟩

theorem rank_twelve_original_mark_degree_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) : RankTwelveMarkDegreeCuts G := by
  let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
  refine ⟨rank_twelve_original_positive_degree_cuts hG hc hn ha,?_,
    AfterIsolation.rank_twelve_original_three_mark_subcubic_needs_seven hG hc hn ha⟩
  intro hFew
  obtain ⟨z,hz,hTen⟩ := rank_twelve_original_few_marks_need_grade_ten hG hc hn ha hFew
  have h := AfterIsolation.original_graph_after_isolation hG hc hn ha
    (rank_twelve_original_positive_mark_cases hG hc hn ha).2.1
  have hCut := (h.2 z hz).2 hTen
  change bareDegree G z + spokes G H z ≤ 15 at hCut
  have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
  refine ⟨z,hz,hTen,?_⟩
  change 5 ≤ bareContacts G H z
  omega

theorem safe_fourteen_of_thirteen_high_remaining_mark_degree_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenNeighbourContactCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenSuppliedProfileCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveMarkDegreeCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    ∃ S, 14 ≤ S.card ∧ Safe G S :=
  safe_fourteen_of_thirteen_high_remaining_positive_degree_cuts
    (fun F hF hH hn ha _ => excludeTen F hF hH hn ha (rank_ten_original_neighbour_contact_cuts hF hH hn ha))
    excludeEleven
    (fun F hF hH hn ha _ => excludeTwelve F hF hH hn ha (rank_twelve_original_mark_degree_cuts hF hH hn ha))
    hG hHigh

theorem transversal_of_thirteen_high_remaining_mark_degree_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenNeighbourContactCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenSuppliedProfileCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveMarkDegreeCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_mark_degree_cuts excludeTen excludeEleven excludeTwelve hG hHigh)

#print axioms rank_twelve_original_few_marks_need_grade_ten
#print axioms rank_ten_original_neighbour_contact_cuts
#print axioms rank_twelve_original_mark_degree_cuts
#print axioms safe_fourteen_of_thirteen_high_remaining_mark_degree_cuts
#print axioms transversal_of_thirteen_high_remaining_mark_degree_cuts
end Erdos151.Order67
