import Order67FourFiveDensityEighteen
import Order67NineAnchorDensityTwentyNine
import Order67NineAnchorEighteenBudget
import Order67NineAnchorUntouchedDensity

/-! An eighteen-vertex residue excludes effective sum fifty with the fifteen-vertex density input. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_eighteen_effective_ge_51_of_fifteen_density {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 18)
    (hFifteen : ∀ (B : SimpleGraph (Fin 15)) [DecidableRel B.Adj], B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
      50 ≤ B.edgeFinset.card) : 51 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  let R := residue (G := G) I
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let s (a : Fin 67) := (tenAnchorLink (G := G) I a).card
  let c (a : Fin 67) := crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let edges := (G.induce (R : Set (Fin 67))).edgeFinset.card
  change R.card = 18 at hOrder
  by_contra! hSmall
  have hCensus := local_anchor_packing_census (G := G) I
  change (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + (∑ a ∈ I, p a) =
    2 * (67 - I.card - R.card) at hCensus
  rw [hSize, hOrder] at hCensus
  have hPack : 30 ≤ ∑ a ∈ I, p a := by omega
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ord + (∑ a ∈ I, c a) ≤ 13 * R.card at hBudget
  rw [residue_internal_degree_sum, hOrder] at hBudget
  change 2 * edges + ord + (∑ a ∈ I, c a) ≤ 234 at hBudget
  have hOrd := (ordinary_residue_contacts hLocal).2
  change 2 * R.card ≤ ord + (∑ a ∈ I, q a) at hOrd
  rw [hOrder] at hOrd
  have hLinks : 36 ≤ (∑ a ∈ I, s a) + (∑ a ∈ I, q a) := by
    unfold ord at hOrd
    rwa [ten_anchor_sum_ordinary_links I R] at hOrd
  have hCross (a : Fin 67) (ha : a ∈ I) : nineAnchorConditionedCross 18 (p a) (q a) ≤ c a := by
    have h := nine_anchor_actual_conditioned_cross hG hNo14 hI hLocal hSize ha
    change nineAnchorConditionedCross R.card (p a) (q a) ≤ c a at h
    rwa [hOrder] at h
  obtain ⟨B, hB, hBc, ⟨iso⟩⟩ := nine_anchor_actual_residue_iso hG hNo14 hI hSize hOrder
  have hFloor : 48 ≤ edges := (residual_eighteen_edges_ge_48 hB hBc).trans_eq iso.card_edgeFinset_eq
  have hToPhysical {d : Nat} (hMin : ∀ y : Fin 18, d ≤ B.degree y) (x : Fin 67) (hx : x ∈ R) :
      d ≤ (R.filter (G.Adj x)).card := by
    obtain ⟨y, hy⟩ := iso.surjective ⟨x, hx⟩
    have h := hMin y
    rw [← iso.degree_eq y, hy, induced_degree_eq_card_filter] at h
    exact h
  have hFour (hLimit : edges ≤ 52) (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) : 4 ≤ c a :=
    nine_anchor_size_two_cross_of_untouched_density (k := 15) (floor := 50) (minDeg := 2) (limit := 52)
      hG hNo14 hI hSize ha hOrder (by decide) hLimit hp
      (hToPhysical (four_five_eighteen_sparse_degree_ge_two hB hBc (iso.card_edgeFinset_eq.trans_le hLimit)))
      hFifteen (by decide)
  have hFive (hLimit : edges ≤ 48) (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) : 5 ≤ c a :=
    nine_anchor_size_two_cross_of_untouched_density (k := 14) (floor := 41) (minDeg := 5) (limit := 48)
      hG hNo14 hI hSize ha hOrder (by decide) hLimit hp
      (hToPhysical (four_five_eighteen_sparse_degree_ge_five hB hBc (iso.card_edgeFinset_eq.trans_le hLimit)))
      (fun _ _ => residual_fourteen_edges_ge_41) (by decide)
  have hUpper := nine_anchor_eighteen_edge_cap p q s c hSize hPack hOrd hLinks hBudget
    (fun _ ha => nine_anchor_conditioned_link_cap hG hNo14 hI hLocal hSize ha) hCross hFour hFive
  omega

end Erdos151.Order67
