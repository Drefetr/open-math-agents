import Order67NineAnchorFiftyVerifiedFloor
import Order67NineAnchorLargeDensity
import Order67ElevenHighThirteenInitial

/-! The eight-spoke concentration bound from checked residual density and cost bounds. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor
open ElevenHighThirteen (lows spokes effective)

variable {G : SimpleGraph (Fin 67)}

private def edgeFloor (z : Nat) : Nat :=
  if z = 25 then 110 else if z = 26 then 124 else nineAnchorFiftySparseEdgeFloor z

private def allowance (z : Nat) : Nat := if z ≤ 22 then 9 else 6

private theorem small_affine {z p : Nat} (hz : 20 ≤ z) (hp : p ≤ 5) :
    6 * p ≤ allowance z + nineAnchorBaselineCross z p := by
  by_cases h : z ≤ 22 <;> interval_cases p <;>
    norm_num [allowance, h, nineAnchorBaselineCross] <;> omega

private theorem large_affine {z p : Nat} (hz : 27 ≤ z) (hp : p ≤ 5) :
    8 * p ≤ 8 + nineAnchorBaselineCross z p := by
  interval_cases p <;> norm_num [nineAnchorBaselineCross] <;> omega

private theorem small_budget_impossible {z P C e : Nat}
    (hz : 20 ≤ z) (hz' : z ≤ 26) (hP : 78 ≤ P + 2 * z)
    (hCost : 6 * P ≤ 9 * allowance z + C)
    (hBudget : 2 * e + C ≤ 13 * z) (hE : edgeFloor z ≤ e) : False := by
  interval_cases z <;>
    norm_num [allowance, edgeFloor, nineAnchorFiftySparseEdgeFloor, nineAnchorFiftyEdgeFloor] at * <;>
    omega

private theorem large_budget_impossible {z P C d : Nat}
    (hz : 27 ≤ z) (hz' : z ≤ 31) (hP : 78 ≤ P + 2 * z)
    (hCost : 8 * P ≤ 72 + C) (hRes : z * (z - 18) ≤ d)
    (hBudget : d + C ≤ 13 * z) : False := by
  interval_cases z <;> norm_num at * <;> omega

open Classical in
/-- The bare low-spoke cap used in the written order-67 upper-rank cases. -/
theorem bare_low_spokes_le_eight
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    {H : Finset (Fin 67)} (hLow : ∀ v ∉ H, bareDegree G v ≤ 5) (u : Fin 67) :
    spokes G H u ≤ 8 := by
  by_contra! hMany
  let B := (lows H).filter (Bare G u)
  obtain ⟨I, hIB, hI9⟩ := exists_subset_card_eq (show 9 ≤ B.card from hMany)
  have hI : G.IsIndepSet I := (bareNeighbors_independent G (lows H) u).mono (coe_subset.mpr hIB)
  have huI : u ∉ I := fun hx => G.irrefl (mem_filter.mp (hIB hx)).2.1
  have hFull : bareContacts G I u = 9 := by
    change (I.filter (Bare G u)).card = 9
    rw [filter_eq_self.mpr (fun v hv => (mem_filter.mp (hIB hv)).2), hI9]
  have hRaw := sum_le_sum (s := I) (g := fun _ => 5)
    (fun v hv => hLow v (mem_sdiff.mp (mem_filter.mp (hIB hv)).1).2)
  rw [sum_const, smul_eq_mul, hI9] at hRaw
  have hEff := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hEff
  have hLoss := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hW : effective G I ≤ 38 := by omega
  let R := residue (G := G) I
  let z := R.card
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let cross (a : Fin 67) := crossContacts (G := G) I R a
  let P := ∑ a ∈ I, p a
  let X := ∑ a ∈ I, cross a
  let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
  have hResidue : ((univ \ I).filter fun x => bareContacts G I x = 0) = R := by
    ext x
    simp [R, mem_residue, ← card_bareSupport, card_eq_zero]
  have hOutside : (univ \ I).card = 58 := by simp [card_sdiff, hI9]
  have hCovered := card_filter_add_card_filter_not (s := univ \ I) (fun x => bareContacts G I x = 0)
  rw [hResidue, hOutside] at hCovered
  change z + ((univ \ I).filter fun x => bareContacts G I x ≠ 0).card = 58 at hCovered
  have hCredit := sum_le_sum (s := univ \ I)
    (f := fun x => if bareContacts G I x ≠ 0 then 1 else 0)
    (g := fun x => min (bareContacts G I x) 2)
    (fun x _ => by split <;> omega)
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one] at hCredit
  change ((univ \ I).filter fun x => bareContacts G I x ≠ 0).card ≤ effective G I at hCredit
  have hz20 : 20 ≤ z := by omega
  have hCensus := local_anchor_packing_census (G := G) I
  change effective G I + P = 2 * (67 - I.card - z) at hCensus
  rw [hI9] at hCensus
  have hP : 78 ≤ P + 2 * z := by omega
  have hDegree (a : Fin 67) : G.degree a ≤ 13 := by
    simpa using hNo14 (G.neighborFinset a)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG a)
  have hTotal := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + _ + X ≤ 13 * z at hTotal
  have hBaseline (a : Fin 67) (ha : a ∈ I) :
      p a ≤ 5 ∧ nineAnchorBaselineCross z (p a) ≤ cross a :=
    nine_anchor_actual_baseline_cross hG hNo14 hI hI9 ha
  by_cases hz26 : z ≤ 26
  · have hEdge : edgeFloor z ≤ e := by
      by_cases hz24 : z ≤ 24
      · exact nine_anchor_actual_residue_edge_floor hG hNo14 hI hI9 (show R.card = z from rfl)
          (fun _ _ hF hFive => by
            simpa [edgeFloor, show z ≠ 25 by omega, show z ≠ 26 by omega] using
              nine_anchor_fifty_sparse_mid_density z (by omega) hz24 _ hF hFive)
      · by_cases hz25 : z = 25
        · have hE := nine_anchor_actual_residue_edge_floor hG hNo14 hI hI9
            (show R.card = 25 from hz25)
            (fun _ _ hF hFive => residual_twenty_five_edges_ge_110_of_fifteen_density hF hFive
              (fun _ _ => residual_fifteen_edges_ge_48))
          simpa [edgeFloor, hz25, e] using hE
        · have hz26' : z = 26 := by omega
          have hE := nine_anchor_actual_residue_edge_floor hG hNo14 hI hI9
            (show R.card = 26 from hz26')
            (fun _ _ hF hFive => residual_twenty_six_edges_ge_124_of_fifteen_density hF hFive
              (fun _ _ => residual_fifteen_edges_ge_48))
          simpa [edgeFloor, hz26', e] using hE
    have hAff (a : Fin 67) (ha : a ∈ I) : 6 * p a ≤ allowance z + cross a := by
      obtain ⟨hpa, hca⟩ := hBaseline a ha
      exact (small_affine hz20 hpa).trans (Nat.add_le_add_left hca _)
    have hSum := sum_le_sum hAff
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hI9] at hSum
    change 6 * P ≤ 9 * allowance z + X at hSum
    rw [residue_internal_degree_sum] at hTotal
    change 2 * e + _ + X ≤ 13 * z at hTotal
    exact small_budget_impossible hz20 hz26 hP hSum (by omega) hEdge
  · have hEach (x : Fin 67) (hx : x ∈ R) : z - 18 ≤ (R.filter (G.Adj x)).card := by
      have h := nine_anchor_residue_internal_degree hG hNo14 hI hI9
        (show x ∈ residue (G := G) I from hx)
      change z ≤ (R.filter (G.Adj x)).card + 18 at h
      omega
    have hRes := sum_le_sum (s := R) hEach
    rw [sum_const, smul_eq_mul] at hRes
    change z * (z - 18) ≤ _ at hRes
    have hz31 : z ≤ 31 := by
      by_contra! hBig
      have hMul := Nat.mul_le_mul_left z (show 14 ≤ z - 18 by omega)
      have hProd := hMul.trans hRes
      omega
    have hAff (a : Fin 67) (ha : a ∈ I) : 8 * p a ≤ 8 + cross a := by
      obtain ⟨hpa, hca⟩ := hBaseline a ha
      exact (large_affine (by omega) hpa).trans (Nat.add_le_add_left hca _)
    have hSum := sum_le_sum hAff
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hI9] at hSum
    change 8 * P ≤ 72 + X at hSum
    exact large_budget_impossible (by omega) hz31 hP hSum hRes (by omega)

#print axioms bare_low_spokes_le_eight

end Erdos151.Order67
