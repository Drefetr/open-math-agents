import ComponentCharge

/-! Sum the charges over the series. The unpaid part of the crossing
    to U is bounded by the original missed-contact count. -/
namespace Erdos151.Adaptive.Component
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G Q : SimpleGraph (Fin n)}
  {P T U K A R : Finset (Fin n)} {x y z : Fin n} {D : Fin n → Finset (Fin n)}

theorem missed_layer (h4 : G.CliqueFree 4) (u : Eligible G T z U)
    (sel : Live G P x) (sub : T ⊆ P) :
    into (markedGraph G) U x - into (markedGraph G) (layer G U P x) x ≤ missed G P x := by
  let H := markedGraph G
  let S := liveSet G P
  have on : U ⊆ P ∩ activeSet G := u.sub.trans
    (inter_subset_inter ((erase_subset ..).trans sub) Subset.rfl)
  have first : into H (U \ S) x + into H (U ∩ S) x = into H U x := by
    rw [show U \ S = U \ (U ∩ S) by ext; simp]
    exact sum_sdiff inter_subset_left
  have second : into H ((P ∩ activeSet G) \ S) x + into H S x =
      into H (P ∩ activeSet G) x := sum_sdiff live_in_active
  have le := into_mono H (sdiff_subset_sdiff on (Subset.rfl (s:=S))) x
  rw [paid_layer h4 u sel,missed]
  change into H U x - into H (U ∩ S) x ≤ into H (P ∩ activeSet G) x - into H S x
  omega

theorem component_bound {L : ℕ} {M : ℤ} (h4 : G.CliqueFree 4) (floor : OrderFloor G (L+1))
    (m : 0 ≤ M) (ml : M ≤ L) (u : Eligible G T z U) (s : Series C q β G T z D univ k p) :
    let H := markedGraph G
    let R := univ \ T.erase z
    let V := (T.erase z ∩ activeSet G) \ U
    let δ := ∑ x ∈ R, missed G (D x) x
    let O := ∑ x ∈ R, max 0 (8+extraAt G (D x) x-M)
    (L:ℤ)*cutMass H U R ≤ M*U.card + M*(L-M)*cutMass H U V +
      (L+M*(L-M))*δ + L*O := by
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
  have counts : (∑ x ∈ R, ((K x).card:ℤ)) = U.card := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using split (fun _ => 1)
  have mass_eq (S) : (∑ x ∈ R, cutMass H (K x) S) = cutMass H U S := split (into H S)
  have local_bound (x) (hx : x ∈ R) :
      (L:ℤ)*a x ≤ M*(K x).card + M*(L-M)*(cutMass H (K x) V + (cutMass H (K x) R - a x)) +
        L*max 0 (8+extraAt G (D x) x-M) :=
    layer_bound (P:=D x) h4 floor m ml u hx cover
  have total := sum_le_sum local_bound
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,counts,mass_eq] at total
  have slack : cutMass H U R - (∑ x ∈ R, a x) ≤ δ := by
    rw [cross_comm,cutMass,← sum_sub_distrib]
    exact sum_le_sum fun x hx => missed_layer h4 u (s.chosen hx).2 (s.chosen hx).1
  have weight : 0 ≤ (L:ℤ)+M*(L-M) := add_nonneg (Int.natCast_nonneg _)
    (mul_nonneg m (sub_nonneg.mpr ml))
  unfold O
  linear_combination total + mul_le_mul_of_nonneg_left slack weight

/-- The intrinsic order floor and threshold 14 give the proposed cut
    on the actual boundary, independently of the cap and peak. -/
theorem component14 (h4 : G.CliqueFree 4) (u : Eligible G T z U)
    (s : Series C q β G T z D univ k p) :
    let H := markedGraph G
    let R := univ \ T.erase z
    let V := (T.erase z ∩ activeSet G) \ U
    let δ := ∑ x ∈ R, missed G (D x) x
    let O := ∑ x ∈ R, max 0 (extraAt G (D x) x-6)
    19*cutMass H U R ≤ 14*(U.card:ℤ) + 70*cutMass H U V + 89*δ + 19*O := by
  have floor : OrderFloor G (19+1) := fun _ h => (intrinsic20 h4 h).1
  have bound := component_bound (M:=14) h4 floor (by decide) (by decide) u s
  have norm (x : ℤ) : 8+x-14 = x-6 := by omega
  norm_num only [norm] at bound
  exact bound

#print axioms component14
#print axioms missed_layer
#print axioms component_bound
end
end Erdos151.Adaptive.Component
