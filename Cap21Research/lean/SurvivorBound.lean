import FutureContacts
import LiveCharge

namespace Erdos151.Adaptive.Component
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G Q : SimpleGraph (Fin n)}
  {P T U K A R : Finset (Fin n)} {x y z : Fin n} {D : Fin n → Finset (Fin n)}

/-- Only crossings from a currently live witness are needed. Vertices
    already extinguished cannot supply any of these crossings. -/
theorem layer_price {M : ℤ} (h4 : G.CliqueFree 4) (m : 0 ≤ M)
    (sel : Live G P x) (outside : x ∉ U) (F : Finset (Fin n)) :
    let H := markedGraph G
    let K := layer G U P x
    let V := (F ∩ activeSet G) \ U
    let A := U ∩ liveSet G (P.erase x)
    let B := (P \ F).erase x
    5*into H K x ≤ M*(cutMass H K V + cutMass H K A + cutMass H K B +
        (∑ i ∈ K, extraAt G P i) + max 0 (extraAt G P x - 11)) +
      5*max 0 (8+extraAt G P x-M) := by
  intro H K V A B
  by_cases hit : K.Nonempty
  · have hi : into H K x ≤ 8 + extraAt G P x := by
      have le : into (markedGraph G) K x ≤ into (markedGraph G) (liveSet G P) x :=
        into_mono _ layer_on _
      unfold extraAt H
      omega
    have enough := live_charge h4 sel (show K ⊆ liveSet G P from layer_on)
      (fun h => outside (layer_sub h)) hit
    have le : cutMass H K ((liveSet G P \ K).erase x) ≤
        cutMass H K V + cutMass H K A + cutMass H K B := live_crossings G U P F x
    have strong := mul_le_mul_of_nonneg_left
      (enough.trans (add_le_add_left (add_le_add_left le _) _)) m
    omega
  · have zero : K = ∅ := not_nonempty_iff_eq_empty.mp hit
    simp only [zero,cutMass,into,sum_empty,zero_add,mul_zero]
    exact add_nonneg (mul_nonneg m (le_max_left ..)) (mul_nonneg (by decide) (le_max_left ..))

/-- One unit of M per initial excess suffices. The delayed paid contacts
    cost five each and each later-layer contact costs M. The terms are
    disjoint and the remaining stock funds confined witnesses. -/
theorem survivor_bound {M : ℤ} (h4 : G.CliqueFree 4) (m : 5 ≤ M)
    (u : Survivors G T z U) (s : Series C q β G T z D univ k p) :
    let H := markedGraph G
    let R := univ \ T.erase z
    let V := (T.erase z ∩ activeSet G) \ U
    let δ := ∑ x ∈ R, missed G (D x) x
    let O := ∑ x ∈ R, max 0 (8+extraAt G (D x) x-M)
    let J := ∑ x ∈ R, max 0 (extraAt G (D x) x-11)
    5*cutMass H U R ≤ M*cutMass H U V + (M+5)*δ + 5*O + M*initialExcess G U + M*J := by
  intro H R V δ O J
  let K x := layer G U (D x) x
  let A x := U ∩ liveSet G ((D x).erase x)
  let B x := ((D x) \ T.erase z).erase x
  have nn : 0 ≤ M := by omega
  have localCost (x) (hx : x ∈ R) :
      5*into H (K x) x ≤ M*(cutMass H (K x) V + cutMass H (K x) (A x) + cutMass H (K x) (B x) +
          (∑ i ∈ K x, extraAt G (D x) i) + max 0 (extraAt G (D x) x - 11)) +
        5*max 0 (8+extraAt G (D x) x-M) :=
    layer_price h4 nn (s.chosen hx).2
      (fun h => (mem_sdiff.mp hx).2 (mem_inter.mp (u.sub h)).1) (T.erase z)
  have boundary : (∑ x ∈ R, cutMass H (K x) V) = cutMass H U V :=
    (layer_sum_general s u (into H V)).trans (by
      rw [root_live,inter_eq_left.mpr (u.sub.trans inter_subset_right)]; rfl)
  have total := sum_le_sum localCost
  simp only [sum_add_distrib,← mul_sum,boundary] at total
  have cost : 5*(∑ x ∈ R, into H (A x) x) ≤ M*(∑ x ∈ R, into H (A x) x) :=
    mul_le_mul_of_nonneg_right m (sum_nonneg fun x _ => into_nonneg ..)
  obtain ⟨eq,le⟩ := future_contacts s u
  have stockLimit := earlier_loss s u
  unfold δ O J
  rw [← eq]
  linear_combination total + cost + mul_le_mul_of_nonneg_left stockLimit nn +
    mul_le_mul_of_nonneg_left le (show 0 ≤ M+5 by omega)

/-- The proposed two-unit coefficient follows from nonnegative excess. -/
theorem survivor_bound_two {M : ℤ} (h4 : G.CliqueFree 4) (m : 5 ≤ M)
    (u : Survivors G T z U) (s : Series C q β G T z D univ k p) :
    let H := markedGraph G
    let R := univ \ T.erase z
    let V := (T.erase z ∩ activeSet G) \ U
    let δ := ∑ x ∈ R, missed G (D x) x
    let O := ∑ x ∈ R, max 0 (8+extraAt G (D x) x-M)
    let J := ∑ x ∈ R, max 0 (extraAt G (D x) x-11)
    5*cutMass H U R ≤ M*cutMass H U V + (M+5)*δ + 5*O + 2*M*initialExcess G U + M*J := by
  have nn : 0 ≤ initialExcess G U := by
    apply sum_nonneg
    intro i hi
    have on := (mem_inter.mp (u.sub hi)).2
    rw [← root_live] at on ⊢
    exact live_weight_nonneg h4 on
  have le := survivor_bound h4 m u s
  have pos := mul_nonneg (show 0 ≤ M by omega) nn
  rw [show 2*M*initialExcess G U = 2*(M*initialExcess G U) by ring]
  omega

#print axioms layer_price
#print axioms survivor_bound
#print axioms survivor_bound_two
end
end Erdos151.Adaptive.Component
