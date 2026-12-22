import Order67NineAnchorTwentyFiftyTwo
import Order67FourFiveTwentyOneTight
import Order67FourFiveTwentyTwoEdge82
import Order67NineAnchorTwentyThree
import Order67FourFiveTwentyFourVerifiedDensity
import Order67NineAnchorEnhancedWalker
import Order67ResidualSixteenCheckedCached
import Order67ResidualFifteenFortyNineTripleCertificate
import Order67FourFiveEighteenRupVerifiedDensity
import Order67NineAnchorNineteenTwentyDensity
import Order67NineAnchorDensityFifteen
import Order67FourFiveDensitySeventeen
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-! Residual density and private-group costs for a low independent nine-set. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

private def lowNineEdgeFloor : Nat → Nat
  | 13 => 15
  | 14 => 18
  | 15 => 27
  | 16 => 32
  | 17 => 41
  | 18 => 49
  | 19 => 57
  | 20 => 65
  | 21 => 73
  | 22 => 83
  | 23 => 93
  | 24 => 103
  | 25 => 116
  | 26 => 130
  | 27 => 141
  | 28 => 168
  | 29 => 166
  | _ => 0

private def lowNineDegreeFloor (z : Nat) : Nat :=
  if z ≤ 29 then 2 * lowNineEdgeFloor z else z * (z - 18)

private def lowNineSlope : Nat → Nat
  | 15 | 26 | 27 | 28 | 29 => 8
  | 16 | 30 | 31 => 9
  | 17 => 10
  | _ => 7

private def lowNineAllowance : Nat → Nat
  | 13 => 19
  | 14 => 17
  | 15 => 20
  | 16 => 23
  | 17 => 26
  | 25 => 7
  | 26 | 30 | 31 => 9
  | 27 | 28 | 29 => 8
  | z => 31 - z

private def lowNineParityCharge (z : Nat) : Nat :=
  if z = 20 ∨ z = 21 then 2 else 0

private theorem low_nine_affine_finite : ∀ (z : Fin 19) (p : Fin 6),
    let n := 13 + z.val
    lowNineSlope n * p.val + lowNineParityCharge n * (p.val % 2) ≤
      lowNineAllowance n + nineAnchorBaselineCross n p.val := by decide +kernel

private theorem low_nine_affine {z p : Nat} (hz : 13 ≤ z) (hz' : z ≤ 31) (hp : p ≤ 5) :
    lowNineSlope z * p + lowNineParityCharge z * (p % 2) ≤
      lowNineAllowance z + nineAnchorBaselineCross z p := by
  let n : Fin 19 := ⟨z - 13, by omega⟩
  have hOrder : 13 + n.val = z := by dsimp [n]; omega
  simpa only [hOrder] using low_nine_affine_finite n ⟨p, by omega⟩

private theorem low_nine_numeric_absurd {z P T A d C : Nat}
    (hz : 13 ≤ z) (hz' : z ≤ 31) (hPrivate : 71 ≤ P + 2 * z)
    (hParity : P = 2 * A + T)
    (hCost : lowNineSlope z * P + lowNineParityCharge z * T ≤ 9 * lowNineAllowance z + C)
    (hEdges : lowNineDegreeFloor z ≤ d) (hBudget : d + C ≤ 12 * z + 8) : False := by
  interval_cases z <;>
    norm_num [lowNineDegreeFloor, lowNineEdgeFloor, lowNineSlope, lowNineAllowance,
      lowNineParityCharge] at hCost hEdges hBudget hPrivate <;> omega

open Classical in
private theorem small_four_five_edge_floor {n : Nat} {B : SimpleGraph (Fin n)}
    [DecidableRel B.Adj] (hBc : Bᶜ.CliqueFree 5) (hMin : 13 ≤ n) (hMax : n ≤ 14) :
    lowNineEdgeFloor n ≤ B.edgeFinset.card := by
  have hTuran := CliqueFree.card_edgeFinset_le (r := 4) hBc
  change Bᶜ.edgeFinset.card ≤
    ((Fintype.card (Fin n) ^ 2 - (Fintype.card (Fin n) % 4) ^ 2) * (4 - 1)) / (2 * 4) +
      (Fintype.card (Fin n) % 4).choose 2 at hTuran
  rw [Fintype.card_fin] at hTuran
  have hEach (v : Fin n) (_ : v ∈ univ) : B.degree v + Bᶜ.degree v = n - 1 := by
    have h := B.degree_compl v
    have hlt := B.degree_lt_card_verts v
    rw [Fintype.card_fin] at h hlt
    omega
  have hPair := sum_congr rfl hEach
  simp only [sum_add_distrib, B.sum_degrees_eq_twice_card_edges, Bᶜ.sum_degrees_eq_twice_card_edges,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hPair
  interval_cases n <;> norm_num [lowNineEdgeFloor, Nat.choose] at hPair hTuran ⊢ <;> omega

open Classical in
private theorem low_nine_actual_edge_floor {n : Nat}
    (hmin : 13 ≤ n) (hmax : n ≤ 29) :
    ∀ (B : SimpleGraph (Fin n)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 5 → lowNineEdgeFloor n ≤ B.edgeFinset.card := by
  intro B _ hB hBc
  interval_cases n
  · exact small_four_five_edge_floor hBc (by decide) (by decide)
  · exact small_four_five_edge_floor hBc (by decide) (by decide)
  · exact residual_fifteen_four_five_edges_ge_27 hB hBc
  · exact residual_sixteen_edges_ge_32 hB hBc
  · exact residual_seventeen_edges_ge_41 hB hBc
  · exact residual_eighteen_edges_ge_49 hB hBc
  · exact residual_nineteen_edges_ge_57 hB hBc
  · exact residual_twenty_edges_ge_65 hB hBc
  · exact four_five_twenty_one_edges_ge_73 hB hBc
  · exact residual_twenty_two_edges_ge_83 hB hBc
  · exact residual_twenty_three_edges_ge_93 hB hBc
  · exact residual_twenty_four_edges_ge_103 hB hBc
  · exact residual_twenty_five_edges_ge_116_of_enhanced_walker hB hBc
      (fun _ _ => residual_fifteen_edges_ge_50) (fun _ _ => residual_sixteen_edges_ge_60)
  · exact residual_twenty_six_edges_ge_130_of_enhanced_walker hB hBc
      (fun _ _ => residual_fifteen_edges_ge_50) (fun _ _ => residual_sixteen_edges_ge_60)
  · exact residual_twenty_seven_edges_ge_141_of_fifteen_density hB hBc
      (fun _ _ => residual_fifteen_edges_ge_48)
  · exact residual_twenty_eight_edges_ge_168_of_fifteen_density hB hBc
      (fun _ _ => residual_fifteen_edges_ge_48)
  · exact residual_twenty_nine_edges_ge_166 hB hBc

open Classical in
/-- An independent nine-set with low bare degrees cannot dominate all but eight
vertices outside it. -/
theorem low_nine_residue_budget_impossible {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hLow : ∀ v ∈ I, bareDegree G v ≤ 5)
    (hMiss : ((univ \ I).filter fun x => (ordinaryNeighbors (G := G) I x).card = 0).card ≤ 8) :
    False := by
  let R := residue (G := G) I
  let z := R.card
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let cross (a : Fin 67) := crossContacts (G := G) I R a
  let P := ∑ a ∈ I, p a
  let T := ∑ a ∈ I, p a % 2
  let A := ∑ a ∈ I, p a / 2
  let C := ∑ a ∈ I, cross a
  let d := ∑ x ∈ R, (R.filter (G.Adj x)).card
  let O := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let W := ∑ x ∈ univ \ I, min (bareContacts G I x) 2
  have hRaw := sum_le_sum (s := I) (g := fun _ => 5) hLow
  rw [sum_const, smul_eq_mul, hI9] at hRaw
  have hPacking := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = W + _ at hPacking
  have hW : W ≤ 45 := by omega
  have hP := local_anchor_packing_census (G := G) I
  change W + P = 2 * (67 - I.card - z) at hP
  rw [hI9] at hP
  have hZero : ((univ \ I).filter fun x => bareContacts G I x = 0) = R := by
    ext x
    simp [R, mem_residue, ← card_bareSupport, card_eq_zero]
  have hOut : (univ \ I).card = 58 := by simp [card_sdiff, hI9]
  have hCover := card_filter_add_card_filter_not (s := univ \ I) (fun x => bareContacts G I x = 0)
  rw [hZero, hOut] at hCover
  change z + ((univ \ I).filter fun x => bareContacts G I x ≠ 0).card = 58 at hCover
  have hCovered := sum_le_sum (s := univ \ I)
    (f := fun x => if bareContacts G I x ≠ 0 then 1 else 0)
    (g := fun x => min (bareContacts G I x) 2) (fun _ _ => by split <;> omega)
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one] at hCovered
  change ((univ \ I).filter fun x => bareContacts G I x ≠ 0).card ≤ W at hCovered
  have hz13 : 13 ≤ z := by omega
  have hPrivate : 71 ≤ P + 2 * z := by omega
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hTotal := residue_degree_budget_counting (I := I) hDegree
  change d + O + C ≤ 13 * z at hTotal
  have hEach (x : Fin 67) (hx : x ∈ R) : z - 18 ≤ (R.filter (G.Adj x)).card := by
    have h := nine_anchor_residue_internal_degree hG hNo14 hI hI9
      (show x ∈ residue (G := G) I from hx)
    change z ≤ (R.filter (G.Adj x)).card + 18 at h
    omega
  have hInternal := sum_le_sum (s := R) hEach
  rw [sum_const, smul_eq_mul] at hInternal
  change z * (z - 18) ≤ d at hInternal
  have hz31 : z ≤ 31 := by
    by_contra! hBig
    have hMul := Nat.mul_le_mul_left z (show 14 ≤ z - 18 by omega)
    have hProd := hMul.trans hInternal
    omega
  let U := R.filter fun x => (ordinaryNeighbors (G := G) I x).card = 0
  let V := R.filter fun x => (ordinaryNeighbors (G := G) I x).card ≠ 0
  have hMissR : U.card ≤ 8 :=
    (card_le_card (filter_subset_filter _
      (show R ⊆ univ \ I from fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_residue.mp hx).1⟩))).trans hMiss
  have hPart := card_filter_add_card_filter_not (s := R)
    (fun x => (ordinaryNeighbors (G := G) I x).card = 0)
  change U.card + V.card = z at hPart
  have hPositive := sum_le_sum (s := V) (f := fun _ => 1)
    (g := fun x => (ordinaryNeighbors (G := G) I x).card)
    (fun x hx => Nat.pos_of_ne_zero (mem_filter.mp hx).2)
  rw [sum_const, smul_eq_mul, mul_one] at hPositive
  have hOrd : V.card ≤ O := hPositive.trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
  have hBudget : d + C ≤ 12 * z + 8 := by omega
  have hEdges : lowNineDegreeFloor z ≤ d := by
    by_cases hSmall : z ≤ 29
    · have hEdge := nine_anchor_actual_residue_edge_floor hG hNo14 hI hI9 (show R.card = z from rfl)
        (low_nine_actual_edge_floor hz13 hSmall)
      rw [lowNineDegreeFloor, if_pos hSmall]
      change _ ≤ ∑ x ∈ R, (R.filter (G.Adj x)).card
      rw [residue_internal_degree_sum]
      exact Nat.mul_le_mul_left 2 hEdge
    · simpa [lowNineDegreeFloor, hSmall] using hInternal
  have hAffine (a : Fin 67) (ha : a ∈ I) :
      lowNineSlope z * p a + lowNineParityCharge z * (p a % 2) ≤ lowNineAllowance z + cross a := by
    obtain ⟨hpa, hca⟩ := nine_anchor_actual_baseline_cross hG hNo14 hI hI9 ha
    exact (low_nine_affine hz13 hz31 hpa).trans (Nat.add_le_add_left hca _)
  have hCosts := sum_le_sum hAffine
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hI9] at hCosts
  change lowNineSlope z * P + lowNineParityCharge z * T ≤ 9 * lowNineAllowance z + C at hCosts
  have hParity : P = 2 * A + T := by
    change (∑ a ∈ I, p a) = 2 * (∑ a ∈ I, p a / 2) + ∑ a ∈ I, p a % 2
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by omega
  exact low_nine_numeric_absurd hz13 hz31 hPrivate hParity hCosts hEdges hBudget

#print axioms low_nine_residue_budget_impossible

end Erdos151.Order67
