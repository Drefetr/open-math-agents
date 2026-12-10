import Order67SevenPDisjointCapacityAudit
import Order67ThirteenHighThirteenPSevenSupport

/-! Equality case for the selected-isolate capacity argument. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ManyHigh (spokeDeficit)
open TwelveHighUpper (eightTenHighs exclusiveLows)

open Classical in
/-- For every selected isolated P vertex and its terminal, the disjoint-pair
selected highs are precisely the two shared selected P vertices. The two P
vertices omitted from I lie in the terminal, and the shared vertices are
isolated within P. -/
theorem selected_isolate_terminal_equality
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, ElevenHighThirteen.spokes G H v ≤ 8)
    (hAlpha : G.indepNum = 13) (hQ : sevenElevenHighs G H = ∅)
    (hP7 : (eightTenHighs G H).card = 7)
    (hI : G.IsIndepSet I) (huI : u ∈ I) (huP : u ∈ eightTenHighs G H)
    (hIso : ∀ v ∈ eightTenHighs G H, ¬ Bare G u v)
    (hFive : 5 ≤ (I ∩ eightTenHighs G H).card)
    (hCap : ∀ y ∉ H, y ∉ I → bareContacts G I y ≤ 2)
    (T : EightTenThirteenTerminal G H u J) :
    let P := eightTenHighs G H
    let S := I ∩ P
    let K := J ∩ P
    let D := S.filter fun x => x ≠ u ∧
      Disjoint (H.filter (Bare G u)) (H.filter (Bare G x))
    S.card = 5 ∧ D.card = 2 ∧ D = S ∩ K ∧ P \ S ⊆ K ∧
      ∀ x ∈ D, ∀ v ∈ P, ¬ Bare G x v := by
  classical
  dsimp only
  let P := eightTenHighs G H
  let S := I ∩ P
  let K := J ∩ P
  let D := S.filter fun x => x ≠ u ∧
      Disjoint (H.filter (Bare G u)) (H.filter (Bare G x))
  change S.card = 5 ∧ D.card = 2 ∧ D = S ∩ K ∧ P \ S ⊆ K ∧
      ∀ x ∈ D, ∀ v ∈ P, ¬ Bare G x v
  have hSsub : S ⊆ P := inter_subset_right
  have hKsub : K ⊆ P := inter_subset_right
  have hK4 : K.card = 4 :=
    (isolated_terminal_exterior hG hNo14 hH hLow hSpokes hAlpha hQ huP hIso T).2.2
  have hDelta := (isolated_terminal_pair_profile hG hNo14 hH hLow hSpokes hAlpha hQ huP hIso T).2
  have hSix : 6 ≤ (exclusiveLows G H u).card := by have := T.exclusiveCount; omega
  have hDsub : D ⊆ I ∩ P := filter_subset _ _
  have hDne : ∀ x ∈ D, x ≠ u := fun x hx => (mem_filter.mp hx).2.1
  have hDpair : ∀ x ∈ D, Disjoint (H.filter (Bare G u)) (H.filter (Bare G x)) :=
    fun x hx => (mem_filter.mp hx).2.2
  have hD2 := disjoint_high_pairs_capacity hG hNo14 hH hLow hSpokes (by omega)
    hI huI huP hDsub hDne hDpair hSix hCap
  have huJ : u ∉ J := eightTen_hub_not_mem T
  have hInter : S ∩ K ⊆ D := by
    intro x hx
    have hxS := (mem_inter.mp hx).1
    have hxK := (mem_inter.mp hx).2
    have hxJ := (mem_inter.mp hxK).1
    refine mem_filter.mpr ⟨hxS, ?_, isolated_exterior_pairs_disjoint huP hIso T hxJ⟩
    intro hxu
    exact huJ (hxu ▸ hxJ)
  have hUnionSub : S ∪ K ⊆ P := union_subset hSsub hKsub
  have hUnion := card_le_card hUnionSub
  have hCross := card_union_add_card_inter S K
  have hInterD := card_le_card hInter
  have hPcard : P.card = 7 := hP7
  have hFive' : 5 ≤ S.card := hFive
  have hS5 : S.card = 5 := by omega
  have hInter2 : (S ∩ K).card = 2 := by omega
  have hDcard : D.card = 2 := by omega
  have hDEq : D = S ∩ K := (eq_of_subset_of_card_le hInter (by omega)).symm
  have hUnionEq : S ∪ K = P := eq_of_subset_of_card_le hUnionSub (by omega)
  have hOmitted : P \ S ⊆ K := by
    intro x hx
    have hxP := (mem_sdiff.mp hx).1
    have hxNot := (mem_sdiff.mp hx).2
    have hxUnion : x ∈ S ∪ K := hUnionEq ▸ hxP
    exact (mem_union.mp hxUnion).resolve_left hxNot
  refine ⟨hS5, hDcard, hDEq, hOmitted, ?_⟩
  intro x hx v hv hxv
  have hxInter : x ∈ S ∩ K := hDEq ▸ hx
  have hxI := (mem_inter.mp (mem_inter.mp hxInter).1).1
  have hxJ := (mem_inter.mp (mem_inter.mp hxInter).2).1
  have hvUnion : v ∈ S ∪ K := hUnionEq ▸ hv
  rcases mem_union.mp hvUnion with hvS | hvK
  · exact hI hxI (mem_inter.mp hvS).1 hxv.1.ne hxv.1
  · exact T.independent hxJ (mem_inter.mp hvK).1 hxv.1.ne hxv.1

#print axioms selected_isolate_terminal_equality
end Erdos151.Order67.ThirteenHighThirteen