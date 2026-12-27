import LinkLayers

/-! Sum the initial link estimates across the deletion sequence. -/
namespace Erdos151.Adaptive.Component
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G Q : SimpleGraph (Fin n)}
  {P T U K A R : Finset (Fin n)} {x y z : Fin n} {D : Fin n → Finset (Fin n)}

/-- With F marked contacts from U to deletions, B boundary contacts
    and δ misses, 9F ≤ 6|U| + B + 10δ. The second conclusion is the
    weaker count allowing all eight slots of each unpaid vertex. -/
theorem initial_link_bound (h4 : G.CliqueFree 4) (u : Eligible G T z U)
    (s : Series C q β G T z D univ k p) :
    let H := markedGraph G
    let R := univ \ T.erase z
    let V := (T.erase z ∩ activeSet G) \ U
    let δ := ∑ x ∈ R, missed G (D x) x
    9*cutMass H U R ≤ 6*(U.card:ℤ) + cutMass H U V + 10*δ ∧
    11*cutMass H U R ≤ 8*(U.card:ℤ) + cutMass H U V + 12*δ := by
  intro H R V δ
  let K x := layer G U (D x) x
  let a x := into H (K x) x
  have cover (j) (hj : j ∈ activeSet G) : j ∈ T.erase z ∩ activeSet G ∨ j ∈ R := by
    by_cases h : j ∈ T.erase z
    · exact Or.inl (mem_inter.mpr ⟨h,hj⟩)
    exact Or.inr (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  have split (f : Fin n → ℤ) : (∑ x ∈ R, ∑ y ∈ K x, f y) = ∑ y ∈ U, f y := by
    have sub : U ⊆ activeSet G := u.sub.trans inter_subset_right
    exact (layer_sum s u f).trans (by rw [root_live,inter_eq_left.mpr sub])
  have counts : (∑ x ∈ R, ((K x).card:ℤ)) = U.card := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using split (fun _ => 1)
  have mass_eq (S) : (∑ x ∈ R, cutMass H (K x) S) = cutMass H U S := split (into H S)
  have local_bound (x) (hx : x ∈ R) :
      9*a x ≤ 6*((K x).card:ℤ) + cutMass H (K x) V + (cutMass H (K x) R - a x) :=
    endpoint_layer (P:=D x) h4 u hx cover
  have cap : (∑ x ∈ R, a x) ≤ (U.card:ℤ) := by
    rw [← counts]
    refine sum_le_sum fun x _ => ?_
    rw [show a x = _ from into_card H (K x) x]
    exact_mod_cast card_le_card (filter_subset _ _)
  have total := sum_le_sum local_bound
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,counts,mass_eq] at total
  have slack : cutMass H U R - (∑ x ∈ R, a x) ≤ δ := by
    rw [cross_comm,cutMass,← sum_sub_distrib]
    exact sum_le_sum fun x hx => missed_layer h4 u (s.chosen hx).2 (s.chosen hx).1
  omega

#print axioms initial_link_bound
end
end Erdos151.Adaptive.Component
