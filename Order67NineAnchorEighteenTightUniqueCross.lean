import Order67FourFiveEighteenEdge49BareDegree
import Order67NineAnchorUntouchedDensity
import Order67ResidualRootDensity

/-! Costs of ordinary unique contacts in a 49-edge residue. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_eighteen_edge49_small_private_unique_cross {G : SimpleGraph (Fin 67)} [DecidableRel G.Adj]
    {I : Finset (Fin 67)} {a x : Fin 67} (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (ha : a ∈ I)
    (hOrder : (residue (G := G) I).card = 18)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 49)
    (hMin : ∀ y ∈ residue (G := G) I, 5 ≤ ((residue (G := G) I).filter (G.Adj y)).card)
    (hP : (privateGroup (G := G) I a).card = 1 ∨ (privateGroup (G := G) I a).card = 2)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    (if (privateGroup (G := G) I a).card = 1 then 3 else 7) ≤
      crossContacts (G := G) I (residue (G := G) I) a := by
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  have hTR : T ⊆ R := fun _ hy => (mem_tenAnchorUntouched.mp hy).1
  have hWR : W ⊆ R := sdiff_subset.trans hTR
  have hxR := hTR (ten_anchor_unique_is_untouched hx)
  have hB : B.card ≤ 2 := (card_le_card (filter_subset_filter _ hTR)).trans
    (nine_anchor_eighteen_edge49_bare_degree_le_two hG hNo14 hI hSize hOrder hEdges hxR)
  obtain ⟨hSplit, _, hRemaining⟩ := local_anchor_untouched_unique_split hNo14 hI ha hx
  change T.card = W.card + B.card + 1 at hSplit
  have hCosts := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hCosts
  change R.card = 18 at hOrder
  rcases hP with h1 | h2
  · have hInd (J : Finset (Fin 67)) (hJ : J ⊆ W) (hJI : G.IsIndepSet J) : J.card ≤ 3 := by
      have h := hRemaining J hJ hJI
      change (privateGroup (G := G) I a).card + J.card + I.card ≤ 13 at h
      omega
    have hW := four_four_subset_card_lt_of_degree_budget (k := 13) (floor := 33) (minDeg := 5)
      hG hWR hOrder hEdges.le hInd hMin (fun _ _ => residual_thirteen_edges_ge_33) (by decide)
    simp only [h1, if_true]
    change 3 ≤ crossContacts (G := G) I R a
    omega
  · have hInd (J : Finset (Fin 67)) (hJ : J ⊆ W) (hJI : G.IsIndepSet J) : J.card ≤ 2 := by
      have h := hRemaining J hJ hJI
      change (privateGroup (G := G) I a).card + J.card + I.card ≤ 13 at h
      omega
    have hW := card_le_eight_of_independent_two hG hInd
    simp only [h2, show (2 : Nat) ≠ 1 by decide, if_false]
    change 7 ≤ crossContacts (G := G) I R a
    omega

end Erdos151.Order67
