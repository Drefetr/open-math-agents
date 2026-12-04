import Order67FourFiveRootWidths

/-! Check integer multiples of the width inequalities in a root cut. -/
namespace Erdos151.Order67

open Finset SimpleGraph

/-- Subtract the root spokes, the link edges, and the lower bound on
nonneighbor edges from the total edge limit. -/
def fourFiveRootWidthBudget (d nonneighborFloor limit : Nat) (neighbors : Array Nat) : Nat :=
  limit - (d + nonneighborFloor + (atlasGraphOfRows (n := d) neighbors).edgeFinset.card)

/-- Nonnegative coefficients for lower bounds on independent sets of
rows, and for the individual upper bounds. -/
structure FourFiveWidthCertificate (d : Nat) where
  scale : Nat
  lower : List (Nat × Finset (Fin d))
  upper : Array Nat

private def lowerFloor (s d : Nat) (neighbors : Array Nat) (P : Finset (Fin d)) : Nat :=
  if P.card = 1 then ∑ i ∈ P, (d - 1 - residualRootNeighborDegree d neighbors i.val)
  else if 2 ≤ P.card ∧ P.card ≤ 4 then s - fourFiveCommonMissCap P.card else 0

private def lowerWeightAt {d : Nat} (terms : List (Nat × Finset (Fin d))) (i : Fin d) : Nat :=
  (terms.map fun (a, P) => if i ∈ P then a else 0).sum

private def independentCheck {d : Nat} (neighbors : Array Nat) (P : Finset (Fin d)) : Bool :=
  (List.finRange d).all fun i => (List.finRange d).all fun j =>
    if i ∈ P ∧ j ∈ P then !residualRootAdj neighbors i.val j.val else true

def fourFiveWidthCertificateCheck (s d budget : Nat) (neighbors : Array Nat)
    (certificate : FourFiveWidthCertificate d) : Bool :=
  certificate.lower.all (fun (_, P) => independentCheck neighbors P) &&
    decide (∀ i : Fin d, lowerWeightAt certificate.lower i ≤ certificate.scale + certificate.upper[i.val]?.getD 0) &&
    decide (certificate.scale * budget +
        (∑ i : Fin d, certificate.upper[i.val]?.getD 0 * (12 - residualRootNeighborDegree d neighbors i.val)) <
      (certificate.lower.map fun (a, P) => a * lowerFloor s d neighbors P).sum)

private theorem independent_of_check {d : Nat} {neighbors : Array Nat} {P : Finset (Fin d)}
    (hChecked : independentCheck neighbors P = true) : (atlasGraphOfRows (n := d) neighbors).IsIndepSet P := by
  intro i hi j hj _ hAdj
  change i ∈ P at hi
  change j ∈ P at hj
  have hFirst := List.all_eq_true.mp hChecked i (by simp)
  have hPair := List.all_eq_true.mp hFirst j (by simp)
  have hEdge := (residualRootAdj_iff neighbors i j).mpr hAdj
  simpa [hi, hj, hEdge] using hPair

private theorem width_floor_of_check {s d budget : Nat} {neighbors : Array Nat} {w : Fin d → Nat}
    (model : FourFiveRootWidthModel s d budget neighbors w) {P : Finset (Fin d)}
    (hChecked : independentCheck neighbors P = true) : lowerFloor s d neighbors P ≤ ∑ i ∈ P, w i := by
  unfold lowerFloor
  split
  · exact sum_le_sum fun i _ => model.rowLower i
  split
  · rename_i hCard
    exact model.independent P (independent_of_check hChecked) hCard.1 hCard.2
  · exact Nat.zero_le _

private theorem sum_map_le {α : Type*} (terms : List α) (lo hi : α → Nat)
    (h : ∀ a ∈ terms, lo a ≤ hi a) : (terms.map lo).sum ≤ (terms.map hi).sum := by
  induction terms with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

private theorem sum_weighted_widths {d : Nat} (terms : List (Nat × Finset (Fin d))) (w : Fin d → Nat) :
    (terms.map fun (a, P) => a * ∑ i ∈ P, w i).sum =
      ∑ i : Fin d, lowerWeightAt terms i * w i := by
  induction terms with
  | nil => simp [lowerWeightAt]
  | cons entry rest ih =>
      obtain ⟨a, P⟩ := entry
      rw [List.map_cons, List.sum_cons, ih]
      simp only [lowerWeightAt, List.map_cons, List.sum_cons, Nat.add_mul, sum_add_distrib]
      have h : (∑ i : Fin d, (if i ∈ P then a else 0) * w i) = a * ∑ i ∈ P, w i := by
        simp only [ite_mul, zero_mul, ← sum_filter, mul_sum]
        congr 1
        ext i
        simp
      rw [h]

theorem four_five_width_certificate_excludes {s d budget : Nat} {neighbors : Array Nat}
    {w : Fin d → Nat} (model : FourFiveRootWidthModel s d budget neighbors w)
    (certificate : FourFiveWidthCertificate d)
    (hChecked : fourFiveWidthCertificateCheck s d budget neighbors certificate = true) : False := by
  simp only [fourFiveWidthCertificateCheck, Bool.and_eq_true, decide_eq_true_eq] at hChecked
  obtain ⟨⟨hSets, hCoeffs⟩, hExceed⟩ := hChecked
  have hLower := sum_map_le certificate.lower (fun (a, P) => a * lowerFloor s d neighbors P)
    (fun (a, P) => a * ∑ i ∈ P, w i) (fun (a, P) hMem =>
      Nat.mul_le_mul_left a (width_floor_of_check model (List.all_eq_true.mp hSets (a, P) hMem)))
  rw [sum_weighted_widths] at hLower
  have hUpper : (∑ i : Fin d, lowerWeightAt certificate.lower i * w i) ≤
      ∑ i : Fin d, (certificate.scale * w i + certificate.upper[i.val]?.getD 0 *
        (12 - residualRootNeighborDegree d neighbors i.val)) := by
    apply sum_le_sum
    intro i _
    calc
      lowerWeightAt certificate.lower i * w i ≤
          (certificate.scale + certificate.upper[i.val]?.getD 0) * w i :=
        Nat.mul_le_mul_right (w i) (hCoeffs i)
      _ = certificate.scale * w i + certificate.upper[i.val]?.getD 0 * w i := Nat.add_mul _ _ _
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (model.rowUpper i)) _
  rw [sum_add_distrib, ← mul_sum] at hUpper
  have hTotal := Nat.mul_le_mul_left certificate.scale model.total
  exact (not_lt_of_ge (hLower.trans (hUpper.trans (Nat.add_le_add_right hTotal _)))) hExceed

/-- An atlas graph is excluded by an independent five-set in the link
or by a weighted width certificate. -/
inductive FourFiveWidthObstruction (d : Nat) where
  | independent (P : Finset (Fin d))
  | width (certificate : FourFiveWidthCertificate d)

def fourFiveWidthObstructionCheck (s d budget : Nat) (neighbors : Array Nat) :
    FourFiveWidthObstruction d → Bool
  | .independent P => independentCheck neighbors P && decide (P.card = 5)
  | .width certificate => fourFiveWidthCertificateCheck s d budget neighbors certificate

theorem four_five_width_obstruction_excludes {s d budget : Nat} {neighbors : Array Nat}
    {w : Fin d → Nat} (model : FourFiveRootWidthModel s d budget neighbors w)
    (obstruction : FourFiveWidthObstruction d)
    (hChecked : fourFiveWidthObstructionCheck s d budget neighbors obstruction = true) : False := by
  cases obstruction with
  | independent P =>
      simp only [fourFiveWidthObstructionCheck, Bool.and_eq_true, decide_eq_true_eq] at hChecked
      have h := model.independenceBound P (independent_of_check hChecked.1)
      omega
  | width certificate =>
      exact four_five_width_certificate_excludes model certificate hChecked

end Erdos151.Order67
