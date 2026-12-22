import Order67NineAnchorSeventeen
import Order67NineAnchorSeventeenLargeLinkBudget
import Order67NineAnchorSmallEffectiveReduction

/-! At effective sum 51, the order-seventeen residue has a twelve-vertex triangle-free subset. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_seventeen_effective51_large_link {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 17)
    (hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51) :
    ∃ a ∈ I, 12 ≤ (tenAnchorLink (G := G) I a).card := by
  let R := residue (G := G) I
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let s (a : Fin 67) := (tenAnchorLink (G := G) I a).card
  let c (a : Fin 67) := crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let edges := (G.induce (R : Set (Fin 67))).edgeFinset.card
  change R.card = 17 at hOrder
  obtain ⟨hPack, hOrd, hBudget, _, hCross⟩ :=
    nine_anchor_middle_budget_inputs_of_cap hG hNo14 hI hLocal hSize hEff
  change 116 ≤ 51 + (∑ a ∈ I, p a) + 2 * R.card at hPack
  change 2 * R.card ≤ ord + ∑ a ∈ I, q a at hOrd
  change 2 * edges + ord + ∑ a ∈ I, c a ≤ 13 * R.card at hBudget
  change ∀ a ∈ I, nineAnchorConditionedCross R.card (p a) (q a) ≤ c a at hCross
  rw [hOrder] at hPack hOrd hBudget hCross
  have hLinks : 34 ≤ (∑ a ∈ I, s a) + ∑ a ∈ I, q a := by
    unfold ord at hOrd
    rwa [ten_anchor_sum_ordinary_links I R] at hOrd
  have hCap : edges ≤ 42 := nine_anchor_seventeen_effective_fifty_one_edges_le_42 hG hNo14 hI hLocal hSize hOrder hEff
  obtain ⟨B, hB, hBc, ⟨iso⟩⟩ := nine_anchor_actual_residue_iso hG hNo14 hI hSize hOrder
  have hFloor : 41 ≤ edges := (residual_seventeen_edges_ge_41 hB hBc).trans_eq iso.card_edgeFinset_eq
  have hMin := nine_anchor_physical_min_degree (I := I) iso
    (four_five_seventeen_min_degree_ge_three_at_43 hB hBc (iso.card_edgeFinset_eq.trans_le (hCap.trans (by decide))))
  have hTwo (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) : 4 ≤ c a :=
    nine_anchor_size_two_cross_of_untouched_density (k := 14) (floor := 41) (minDeg := 3) (limit := 42)
      hG hNo14 hI hSize ha hOrder (by decide) hCap hp hMin (fun _ _ => residual_fourteen_edges_ge_41) (by decide)
  exact nine_anchor_seventeen_large_link_of_budget p q s c hSize hFloor (by omega) hOrd hLinks hBudget
    (fun _ ha => nine_anchor_conditioned_link_cap hG hNo14 hI hLocal hSize ha) hCross hTwo

open Classical in
theorem nine_anchor_seventeen_effective51_triangle_free_twelve {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 17)
    (hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51) :
    ∃ Q ⊆ residue (G := G) I, Q.card = 12 ∧ (G.induce (Q : Set (Fin 67))).CliqueFree 3 := by
  obtain ⟨a, _, hLink⟩ := nine_anchor_seventeen_effective51_large_link hG hNo14 hI hLocal hSize hOrder hEff
  obtain ⟨Q, hQ, hCard⟩ := exists_subset_card_eq hLink
  refine ⟨Q, fun x hx => (mem_filter.mp (hQ hx)).1, hCard, ?_⟩
  apply (cliqueFree_induce_iff G (Q : Set (Fin 67)) 3).mpr
  intro T hT hTriangle
  exact hG _ (hTriangle.insert (a := a) fun x hx => (mem_filter.mp (hQ (hT hx))).2)

end Erdos151.Order67
