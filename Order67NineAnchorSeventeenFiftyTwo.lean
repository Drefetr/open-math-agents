import Order67FourFiveSeventeenTriangleFreeTwelveClosure
import Order67NineAnchorFiftyOneBoundary
import Order67NineAnchorSeventeenFiftyTwoTransfer
import Order67TriangleFreeTwelveLowAtlas

/-! Eliminate order seventeen from the effective sum 51 boundary. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

theorem triangle_free_twelve_low_rows_covered : TriangleFreeTwelveLowRowsCovered := by
  intro B _ hB hBc hEdges
  obtain ⟨A, hA, hIso⟩ := triangle_free_twelve_low_atlas hB hBc hEdges
  obtain ⟨rows, hRows, rfl⟩ := List.mem_map.mp hA
  exact ⟨rows, hRows, hIso⟩

theorem four_five_seventeen_le_42_no_triangle_free_twelve
    {G : SimpleGraph (Fin 17)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 42)
    (Q : Finset (Fin 17)) (hSize : Q.card = 12) (hTri : G.CliqueFreeOn (Q : Set (Fin 17)) 3) : False :=
  seventeen_triangle_free_twelve_excluded_of_atlas triangle_free_twelve_low_rows_covered
    hG hGc hEdges Q hSize hTri

theorem nine_anchor_seventeen_effective_ge_52 {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 17) :
    52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 :=
  nine_anchor_seventeen_effective_ge_52_of_triangle_free_exclusion
    (fun _ _ => four_five_seventeen_le_42_no_triangle_free_twelve) hG hNo14 hI hLocal hSize hOrder

open Classical in
theorem nine_anchor_effective_fifty_one_forces_eighteen {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51) :
    let R := residue (G := G) I
    R.card = 18 ∧ (G.induce (R : Set (Fin 67))).edgeFinset.card = 49 := by
  dsimp only
  obtain ⟨h17, _, _⟩ | h18 := nine_anchor_effective_fifty_one_remaining_residues hG hNo14 hI hLocal hSize hEff
  · exact False.elim ((Nat.not_le_of_gt (Nat.lt_succ_of_le hEff))
      (nine_anchor_seventeen_effective_ge_52 hG hNo14 hI hLocal hSize h17))
  · exact h18

end Erdos151.Order67
