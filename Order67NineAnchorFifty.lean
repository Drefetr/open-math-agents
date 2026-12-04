import Order67NineAnchorFiftySparseArithmetic
import Order67NineAnchorDensityFifteen
import Order67NineAnchorDensitySeventeenEighteen
import Order67NineAnchorTighterOrderBound

/-! The floor of fifty from the residual density and the joint budgets. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

/-- The unassembled density inputs needed for the effective-49 profiles. -/
def NineAnchorFiftyMidDensity : Prop :=
  ∀ (n : Nat), 19 ≤ n → n ≤ 24 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 → nineAnchorFiftyEdgeFloor n ≤ G.edgeFinset.card

def NineAnchorFiftySparseMidDensity : Prop :=
  ∀ (n : Nat), 19 ≤ n → n ≤ 24 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 → nineAnchorFiftySparseEdgeFloor n ≤ G.edgeFinset.card

private theorem nine_anchor_fifty_density {n : Nat} (hLow : 15 ≤ n) (hHigh : n ≤ 26)
    (hFifteen : ResidualFifteenDensity48) (hMid : NineAnchorFiftySparseMidDensity)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : nineAnchorFiftySparseEdgeFloor n ≤ G.edgeFinset.card := by
  by_cases hSmall : n ≤ 18
  · interval_cases n
    · exact (show 8 ≤ 27 by decide).trans (residual_fifteen_four_five_edges_ge_27 hG hGc)
    · exact (show 21 ≤ 32 by decide).trans (residual_sixteen_edges_ge_32 hG hGc)
    · exact (show 31 ≤ 34 by decide).trans (residual_seventeen_edges_ge_34 hG hGc)
    · exact residual_eighteen_edges_ge_45 hG hGc
  by_cases hLarge : 25 ≤ n
  · interval_cases n
    · exact residual_twenty_five_edges_ge_110_of_fifteen_density hG hGc hFifteen
    · exact (show 123 ≤ 124 by decide).trans (residual_twenty_six_edges_ge_124_of_fifteen_density hG hGc hFifteen)
  exact hMid n (by omega) (by omega) G hG hGc

open Classical in
/-- A residue-order bound and the stated middle-order density inputs
suffice for the effective sum of any local independent nine-set. -/
theorem effective_floor_at_local_nine_ge_fifty_of_sparse_bounds {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hHigh : (residue (G := G) I).card ≤ 26) (hFifteen : ResidualFifteenDensity48)
    (hMid : NineAnchorFiftySparseMidDensity) :
    50 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  let R := residue (G := G) I
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let s (a : Fin 67) := (tenAnchorLink (G := G) I a).card
  let c (a : Fin 67) := crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let edges := (G.induce (R : Set (Fin 67))).edgeFinset.card
  by_contra! hLess
  have hLow := nine_anchor_residue_order_ge_fifteen hG hNo14 hI hLocal hSize (by omega)
  have hDensity : nineAnchorFiftySparseEdgeFloor R.card ≤ edges :=
    nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize rfl
      (nine_anchor_fifty_density hLow hHigh hFifteen hMid)
  have hCensus := local_anchor_packing_census (G := G) I
  change (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + (∑ a ∈ I, p a) =
    2 * (67 - I.card - R.card) at hCensus
  rw [hSize] at hCensus
  have hPack : 67 ≤ (∑ a ∈ I, p a) + 2 * R.card := by omega
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ord + (∑ a ∈ I, c a) ≤ 13 * R.card at hBudget
  rw [residue_internal_degree_sum] at hBudget
  have hOrd : 2 * R.card ≤ ord + (∑ a ∈ I, q a) := (ordinary_residue_contacts hLocal).2
  have hLinks : 2 * R.card ≤ (∑ a ∈ I, s a) + (∑ a ∈ I, q a) := by
    unfold ord at hOrd
    rwa [ten_anchor_sum_ordinary_links I R] at hOrd
  exact nine_anchor_fifty_numeric_absurd_with_sparse_cross p q s c hSize hLow hHigh hPack hOrd hLinks hBudget
    (fun _ hi => nine_anchor_conditioned_link_cap hG hNo14 hI hLocal hSize hi)
    (fun i hi => nine_anchor_actual_conditioned_cross hG hNo14 hI hLocal hSize hi)
    (fun hOrderLow hOrderHigh hEdgeCap _ hi hp =>
      nine_anchor_sparse_size_two_cross hG hNo14 hI hSize hi hOrderLow hOrderHigh hEdgeCap hp)
    hDensity

theorem effective_floor_at_local_nine_ge_fifty_of_bounds {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hHigh : (residue (G := G) I).card ≤ 26) (hFifteen : ResidualFifteenDensity48)
    (hMid : NineAnchorFiftyMidDensity) :
    50 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  apply effective_floor_at_local_nine_ge_fifty_of_sparse_bounds hG hNo14 hI hLocal hSize hHigh hFifteen
  intro n hLow hUp B _ hB hBc
  have h := hMid n hLow hUp B hB hBc
  interval_cases n <;> norm_num [nineAnchorFiftySparseEdgeFloor, nineAnchorFiftyEdgeFloor] at h ⊢ <;> omega

open Classical in
theorem effective_floor_at_local_nine_ge_fifty_of_sparse_mid_density {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hMid : NineAnchorFiftySparseMidDensity) :
    50 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  by_contra! hLess
  have hHigh := nine_anchor_residue_order_le_twenty_six hG hNo14 hI hLocal hSize (by omega)
  have hFloor := effective_floor_at_local_nine_ge_fifty_of_sparse_bounds hG hNo14 hI hLocal hSize
    hHigh (fun _ _ => residual_fifteen_edges_ge_48) hMid
  omega

open Classical in
theorem effective_floor_at_local_nine_ge_fifty_of_mid_density {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hMid : NineAnchorFiftyMidDensity) :
    50 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  by_contra! hLess
  have hHigh := nine_anchor_residue_order_le_twenty_six hG hNo14 hI hLocal hSize (by omega)
  have hFloor := effective_floor_at_local_nine_ge_fifty_of_bounds hG hNo14 hI hLocal hSize
    hHigh (fun _ _ => residual_fifteen_edges_ge_48) hMid
  omega

end Erdos151.Order67
