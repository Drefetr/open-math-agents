import FiveExits
import FourBound

namespace Erdos151.Adaptive.Component
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G Q : SimpleGraph (Fin n)}
  {P T U K A R : Finset (Fin n)} {x y z : Fin n} {D : Fin n → Finset (Fin n)}

theorem layer_bound_five {M : ℤ} (h4 : G.CliqueFree 4) (bound : graphDegree G x ≤ 23)
    (m : 0 ≤ M) (u : Eligible G T z U)
    (outside : x ∉ U) (xr : x ∈ R) (cover : ∀ j ∈ activeSet G, j ∈ T.erase z ∩ activeSet G ∨ j ∈ R) :
    let H := markedGraph G
    let V := (T.erase z ∩ activeSet G) \ U
    let K := layer G U P x
    let a := into H K x
    5*a ≤ M*(cutMass H K V + (cutMass H K R - a)) +
      5*max 0 (8+extraAt G P x-M) := by
  intro H V K a
  have sub : K ⊆ U := fun _ h => (mem_inter.mp (mem_sdiff.mp h).1).1
  have on : K ⊆ liveSet G P := fun _ h => (mem_inter.mp (mem_sdiff.mp h).1).2
  have hi : a ≤ 8 + extraAt G P x := by
    have le : a ≤ into (markedGraph G) (liveSet G P) x := into_mono H on x
    unfold extraAt
    omega
  have split : cutMass H K R - a = cutMass H K (R.erase x) := by
    rw [cross_comm H K R,cross_comm H K (R.erase x)]
    exact sub_eq_of_eq_add (sum_erase_add R (into H K) xr).symm
  have nn (S) : 0 ≤ cutMass H K S := sum_nonneg fun i _ => into_nonneg ..
  by_cases empty : K.Nonempty
  · have enough := Five.five_exits h4 bound (fun h => outside (sub h)) (sub.trans (u.sub.trans inter_subset_right))
      (fun i hi => u.eight i (sub hi)) empty
    have inc : extras G K x ⊆
        ((K ×ˢ V).filter fun e => H.Adj e.1 e.2) ∪
        ((K ×ˢ R.erase x).filter fun e => H.Adj e.1 e.2) := by
      rintro ⟨i,j⟩ h
      obtain ⟨ik,jx,ja,jk,e⟩ := mem_extras.mp h
      rcases cover j ja with stay|gone
      · have ju : j ∉ U := fun h => jk (layer_closed h4 u ik h e)
        exact mem_union_left _ (mem_filter.mpr
          ⟨mem_product.mpr ⟨ik,mem_sdiff.mpr ⟨stay,ju⟩⟩,e⟩)
      · exact mem_union_right _ (mem_filter.mpr
          ⟨mem_product.mpr ⟨ik,mem_erase.mpr ⟨jx,gone⟩⟩,e⟩)
    have pays : 5 ≤ cutMass H K V + (cutMass H K R - a) := by
      rw [split,cutMass_card,cutMass_card]
      exact_mod_cast (enough.trans (card_le_card inc)).trans (card_union_le _ _)
    have := mul_le_mul_of_nonneg_left pays m
    omega
  · have zero : a = 0 := by simp [a,not_nonempty_iff_eq_empty.mp empty,into]
    rw [split,zero,mul_zero]
    exact add_nonneg (mul_nonneg m (add_nonneg (nn V) (nn _)))
      (mul_nonneg (by decide) (le_max_left ..))

theorem five_bound {M : ℤ} (h4 : G.CliqueFree 4) (cap : graphCap G C) (small : C ≤ 23)
    (m : 0 ≤ M) (u : Eligible G T z U) (s : Series C q β G T z D univ k p) :
    let H := markedGraph G
    let R := univ \ T.erase z
    let V := (T.erase z ∩ activeSet G) \ U
    let δ := ∑ x ∈ R, missed G (D x) x
    let O := ∑ x ∈ R, max 0 (8+extraAt G (D x) x-M)
    5*cutMass H U R ≤ M*cutMass H U V + (M+5)*δ + 5*O := by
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
      5*a x ≤ M*(cutMass H (K x) V + (cutMass H (K x) R - a x)) +
        5*max 0 (8+extraAt G (D x) x-M) :=
    layer_bound_five (P:=D x) h4 ((graphDegree_le_of_cap h4 cap x).trans small) m u
      (fun h => (mem_sdiff.mp hx).2 (mem_inter.mp (u.sub h)).1) hx cover
  have total := sum_le_sum local_bound
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,mass_eq] at total
  have slack : cutMass H U R - (∑ x ∈ R, a x) ≤ δ := by
    rw [cross_comm,cutMass,← sum_sub_distrib]
    exact sum_le_sum fun x hx => missed_layer h4 u (s.chosen hx).2 (s.chosen hx).1
  unfold O
  linear_combination total + mul_le_mul_of_nonneg_left slack (show 0 ≤ M+5 by omega)

#print axioms layer_bound_five
#print axioms five_bound
end
end Erdos151.Adaptive.Component
