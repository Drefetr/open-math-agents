import ComponentBound

/-! Sum the four-crossing rule over the extinction layers. -/
namespace Erdos151.Adaptive.Component
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G Q : SimpleGraph (Fin n)}
  {P T U K A R : Finset (Fin n)} {x y z : Fin n} {D : Fin n → Finset (Fin n)}

theorem four_bound {M : ℤ} (h4 : G.CliqueFree 4) (cap : graphCap G C) (small : C ≤ 23)
    (m : 0 ≤ M) (u : Eligible G T z U) (s : Series C q β G T z D univ k p) :
    let H := markedGraph G
    let R := univ \ T.erase z
    let V := (T.erase z ∩ activeSet G) \ U
    let δ := ∑ x ∈ R, missed G (D x) x
    let O := ∑ x ∈ R, max 0 (8+extraAt G (D x) x-M)
    4*cutMass H U R ≤ M*cutMass H U V + (M+4)*δ + 4*O := by
  intro H R V δ O
  let K x := layer G U (D x) x
  let a x := into H (K x) x
  have cover (j) (hj : j ∈ activeSet G) : j ∈ T.erase z ∩ activeSet G ∨ j ∈ R := by
    by_cases h : j ∈ T.erase z
    · exact Or.inl (mem_inter.mpr ⟨h,hj⟩)
    exact Or.inr (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  have split (f : Fin n → ℤ) : (∑ x ∈ R, ∑ y ∈ K x, f y) = ∑ y ∈ U, f y := by
    have sub : U ⊆ activeSet G := u.sub.trans inter_subset_right
    exact (layer_sum s u f).trans (by rw [root_live,inter_eq_left.mpr sub])
  have mass_eq (S) : (∑ x ∈ R, cutMass H (K x) S) = cutMass H U S := split (into H S)
  have local_bound (x) (hx : x ∈ R) :
      4*a x ≤ M*(cutMass H (K x) V + (cutMass H (K x) R - a x)) +
        4*max 0 (8+extraAt G (D x) x-M) :=
    layer_bound_four (P:=D x) h4 ((graphDegree_le_of_cap h4 cap x).trans small) m u hx cover
  have total := sum_le_sum local_bound
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,mass_eq] at total
  have slack : cutMass H U R - (∑ x ∈ R, a x) ≤ δ := by
    rw [cross_comm,cutMass,← sum_sub_distrib]
    exact sum_le_sum fun x hx => missed_layer h4 u (s.chosen hx).2 (s.chosen hx).1
  unfold O
  linear_combination total + mul_le_mul_of_nonneg_left slack (show 0 ≤ M+4 by omega)

theorem three_bound {M : ℤ} (h4 : G.CliqueFree 4) (cap : graphCap G C) (small : C ≤ 23)
    (m : 0 ≤ M) (u : Eligible G T z U) (s : Series C q β G T z D univ k p) :
    let H := markedGraph G
    let R := univ \ T.erase z
    let V := (T.erase z ∩ activeSet G) \ U
    let δ := ∑ x ∈ R, missed G (D x) x
    let O := ∑ x ∈ R, max 0 (8+extraAt G (D x) x-M)
    3*cutMass H U R ≤ M*cutMass H U V + (M+3)*δ + 3*O := by
  intro H R V δ O
  have bound := four_bound h4 cap small m u s
  have pos : 0 ≤ M * cutMass H U V :=
    mul_nonneg m (sum_nonneg fun _ _ => into_nonneg ..)
  have nn : 0 ≤ M * δ := mul_nonneg m (sum_nonneg fun x hx =>
    sub_nonneg.mpr (into_mono H live_in_active x))
  dsimp only [H,R,V,δ,O] at pos nn ⊢
  linarith only [bound,pos,nn]

#print axioms four_bound
#print axioms three_bound
end
end Erdos151.Adaptive.Component
