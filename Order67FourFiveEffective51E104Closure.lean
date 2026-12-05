import Order67NineAnchorTwentyFourFiftyTwoReduction
import Order67FourFiveTwentyFourNoDegreeSix104
import Order67FourFiveSevenOutsideCut
import Order67NineAnchorUntouchedDensity
import Order67NineAnchorMiddlePhysical
import Order67NineAnchorDensityTwentyNine

/-! The effective-51 order-24 endpoint cannot have 104 edges. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_effective51_order24_e104_impossible
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 24)
    (hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 104) : False := by
  let R := residue (G := G) I
  let E := (G.induce (R : Set (Fin 67))).edgeFinset.card
  have hRange := nine_anchor_twenty_four_effective_fifty_one_edge_range
    hG hNo14 hI hLocal hSize hOrder hEff
  have hE' : E = 104 := by simpa [E, R] using hE
  obtain ⟨B, hB, hBc, ⟨iso⟩⟩ := nine_anchor_actual_residue_iso hG hNo14 hI hSize hOrder
  have hBE : B.edgeFinset.card = E := by
    simpa [R, E] using iso.card_edgeFinset_eq
  have hBEdges : B.edgeFinset.card ≤ 104 := by rw [hBE, hE']
  have hMin6 : ∀ x : Fin 24, 6 ≤ B.degree x := by
    intro x
    have hNon : (Bᶜ.neighborFinset x).card ≤ 17 :=
      clique_free_independence_three_card_le_seventeen hB
        (fun J hJ hJI => four_five_root_nonneighbors_independence_le_three hBc x hJ hJI)
    rw [Bᶜ.card_neighborFinset_eq_degree, B.degree_compl,
      Fintype.card_fin] at hNon
    omega
  have hMin7 : ∀ x : Fin 24, 7 ≤ B.degree x := by
    intro x
    have h6 := hMin6 x
    by_contra hn
    have hx : B.degree x = 6 := by omega
    exact (twentyfour_no_degree_six_at_104 hB hBc hBEdges hMin6 hx).elim
  have hMinR : ∀ x ∈ R, 7 ≤ (R.filter (G.Adj x)).card :=
    nine_anchor_physical_min_degree iso hMin7
  obtain ⟨a, ha, hP, hCross⟩ := hRange.2 hE'
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  have hTouch := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hTouch
  have hT : 17 ≤ T.card := by rw [hOrder, hCross] at hTouch; omega
  obtain ⟨Q, hQT, hQ⟩ := exists_subset_card_eq hT
  have hQR : Q ⊆ R := fun x hx => (mem_tenAnchorUntouched.mp (hQT hx)).1
  have hIndQ : ∀ J ⊆ Q, G.IsIndepSet J → J.card ≤ 3 := by
    intro J hJ hJI
    have h := local_anchor_untouched_independent_budget hNo14 hI ha
      (P := P) (S := J) Subset.rfl
      (fun x hx => hQT (hJ hx)) hJI
    change P.card + J.card + I.card ≤ 14 at h
    rw [hSize, hP] at h
    omega
  have hQEdges : 68 ≤ (G.induce (Q : Set (Fin 67))).edgeFinset.card :=
    induced_four_four_edge_floor hG hQ hIndQ
      (fun (H : SimpleGraph (Fin 17)) [DecidableRel H.Adj] hH hHc =>
        four_four_seventeen_coarse_floor hH hHc)
  have hIndR : ∀ J ⊆ R, G.IsIndepSet J → J.card ≤ 4 :=
    fun J hJ hJI => nine_anchor_residue_independence_le_four hNo14 hI hSize hJ hJI
  have hGain := four_five_seven_outside_edge_gain hG hQR hOrder hQ hIndR hMinR hQEdges
  change 105 ≤ E at hGain
  omega

end Erdos151.Order67
