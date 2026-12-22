import Order67NineAnchorEighteenTightBudget
import Order67NineAnchorEighteenTightUniqueCross
import Order67NineAnchorMiddlePhysical
import Order67NineAnchorSizeOnePairs

/-! The exact contact budget of the actual order-eighteen residue. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_eighteen_actual_tight_ledger {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 18)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 49)
    (hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51) :
    let R := residue (G := G) I
    let p (a : Fin 67) := (privateGroup (G := G) I a).card
    ((∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card) +
        (∑ a ∈ I, (ordinaryUnique (G := G) I R a).card) = 2 * R.card) ∧
      (I.filter fun a => p a = 1).card ≤ 2 ∧
      (∃ a ∈ I, p a = 3) ∧
      ∀ a ∈ I, p a = 1 ∨ (p a = 3 ∧ crossContacts (G := G) I R a = 10) ∨
        (p a = 4 ∧ (tenAnchorLink (G := G) I a).card ≤ 2) := by
  dsimp only
  let R := residue (G := G) I
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let s (a : Fin 67) := (tenAnchorLink (G := G) I a).card
  let c (a : Fin 67) := crossContacts (G := G) I R a
  let D := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  change R.card = 18 at hOrder
  obtain ⟨hPack, hOrd, hBudget, _, hCross⟩ :=
    nine_anchor_middle_budget_inputs_of_cap hG hNo14 hI hLocal hSize hEff
  change 116 ≤ 51 + (∑ a ∈ I, p a) + 2 * R.card at hPack
  change 2 * R.card ≤ D + ∑ a ∈ I, q a at hOrd
  change 2 * (G.induce (R : Set (Fin 67))).edgeFinset.card + D + (∑ a ∈ I, c a) ≤ 13 * R.card at hBudget
  change ∀ a ∈ I, nineAnchorConditionedCross R.card (p a) (q a) ≤ c a at hCross
  rw [hOrder] at hPack hOrd hBudget hCross
  rw [hEdges] at hBudget
  have hLinks : 36 ≤ (∑ a ∈ I, s a) + ∑ a ∈ I, q a := by
    unfold D at hOrd
    rwa [ten_anchor_sum_ordinary_links I R] at hOrd
  have hOcc (a : Fin 67) (ha : a ∈ I) : p a + q a ≤ 5 ∧ q a ≤ 2 ∧
      s a ≤ q a + nineAnchorRemainderCap (p a + q a) :=
    nine_anchor_conditioned_link_cap hG hNo14 hI hLocal hSize ha
  obtain ⟨B, hB, hBc, ⟨iso⟩⟩ := nine_anchor_actual_residue_iso hG hNo14 hI hSize hOrder
  have hE : B.edgeFinset.card = 49 := iso.card_edgeFinset_eq.trans hEdges
  have hMin := nine_anchor_physical_min_degree (I := I) iso (eighteen_edge49_min_degree_ge_five hB hBc hE)
  have hTwo (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) : 6 ≤ c a :=
    nine_anchor_size_two_cross_of_untouched_density (k := 13) (floor := 33) (minDeg := 5) (limit := 49)
      hG hNo14 hI hSize ha hOrder (by decide) hEdges.le hp hMin
      (fun _ _ => residual_thirteen_edges_ge_33) (by decide)
  have hOneThree (a : Fin 67) (ha : a ∈ I) (hp : p a = 1) (hq : 0 < q a) : 3 ≤ c a := by
    obtain ⟨x, hx⟩ := card_pos.mp hq
    have hUnique := nine_anchor_eighteen_edge49_small_private_unique_cross hG hNo14 hI hSize ha
      hOrder hEdges hMin (Or.inl hp) hx
    change (if p a = 1 then 3 else 7) ≤ c a at hUnique
    simpa [hp] using hUnique
  have hTwoSeven (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) (hq : 0 < q a) : 7 ≤ c a := by
    obtain ⟨x, hx⟩ := card_pos.mp hq
    have hUnique := nine_anchor_eighteen_edge49_small_private_unique_cross hG hNo14 hI hSize ha
      hOrder hEdges hMin (Or.inr hp) hx
    change (if p a = 1 then 3 else 7) ≤ c a at hUnique
    simpa [hp] using hUnique
  have hTwoUnique (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) (hq : q a = 2) : 8 ≤ c a := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < q a by omega)
    have hUnique := nine_anchor_size_two_two_uniques_cross hG hNo14 hI hLocal hSize ha hp hx hy hxy
    change R.card - 10 ≤ c a at hUnique
    omega
  have hCost : (∑ a ∈ I, c a) ≤ (∑ a ∈ I, q a) + 100 := by omega
  obtain ⟨hCostEq, hOne, hThree, hRows⟩ := nine_anchor_eighteen_e49_exact_rows
    p q s c hSize (by omega) hLinks hCost hOcc hCross hTwo hOneThree hTwoSeven hTwoUnique
  have hExact : D + (∑ a ∈ I, q a) = 2 * R.card := by omega
  exact ⟨hExact, hOne, hThree, hRows⟩

end Erdos151.Order67
