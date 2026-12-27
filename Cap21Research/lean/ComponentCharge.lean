import FourExits
import ComponentLayers

/-! Price a layer once, even if several components disappear at that
    step. Any nonempty layer with just one exit has at least L sites. -/
namespace Erdos151.Adaptive.Component
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G Q : SimpleGraph (Fin n)}
  {P T U K A R : Finset (Fin n)} {x y z : Fin n} {D : Fin n → Finset (Fin n)}

theorem account {L M a b d s o : ℤ} (m : 0 ≤ M) (ml : M ≤ L)
    (b0 : 0 ≤ b) (d0 : 0 ≤ d) (o0 : 0 ≤ o) (hits : a ≤ s) (limit : a ≤ M+o)
    (clean : b = 0 → d = 0 → s = 0 ∨ L ≤ s) :
    L*a ≤ M*s + M*(L-M)*(b+d) + L*o := by
  have l := m.trans ml
  have c := mul_nonneg m (sub_nonneg.mpr ml)
  by_cases zero : b+d = 0
  · rw [zero,mul_zero,add_zero]
    rcases clean (by omega) (by omega) with h|h
    · rw [h,mul_zero,zero_add]
      exact mul_le_mul_of_nonneg_left (by omega) l
    · nlinarith only [mul_le_mul_of_nonneg_left limit l,mul_le_mul_of_nonneg_left h m]
  · have pay := mul_le_mul_of_nonneg_left (show 1 ≤ b+d by omega) c
    nlinarith only [pay,mul_le_mul_of_nonneg_left hits m,
      mul_le_mul_of_nonneg_left limit (sub_nonneg.mpr ml),mul_nonneg m o0]

theorem layer_bound {L : ℕ} {M : ℤ} (h4 : G.CliqueFree 4) (floor : OrderFloor G (L+1))
    (m : 0 ≤ M) (ml : M ≤ L) (u : Eligible G T z U)
    (xr : x ∈ R) (cover : ∀ j ∈ activeSet G, j ∈ T.erase z ∩ activeSet G ∨ j ∈ R) :
    let H := markedGraph G
    let V := (T.erase z ∩ activeSet G) \ U
    let K := layer G U P x
    let a := into H K x
    (L:ℤ)*a ≤ M*K.card + M*(L-M)*(cutMass H K V + (cutMass H K R - a)) +
      L*max 0 (8+extraAt G P x-M) := by
  intro H V K a
  have sub : K ⊆ U := fun _ h => (mem_inter.mp (mem_sdiff.mp h).1).1
  have cap : a ≤ K.card := by
    unfold a
    rw [into_card]
    exact_mod_cast card_le_card (filter_subset _ _)
  have on : K ⊆ liveSet G P := fun _ h => (mem_inter.mp (mem_sdiff.mp h).1).2
  have hi : a ≤ 8 + extraAt G P x := by
    have le : a ≤ into (markedGraph G) (liveSet G P) x := into_mono H on x
    unfold extraAt
    omega
  have split : cutMass H K R - a = cutMass H K (R.erase x) := by
    rw [cross_comm H K R,cross_comm H K (R.erase x)]
    exact sub_eq_of_eq_add (sum_erase_add R (into H K) xr).symm
  have nn (S) : 0 ≤ cutMass H K S := sum_nonneg fun i _ => into_nonneg ..
  apply account m ml (nn V) (split.symm ▸ nn (R.erase x)) (le_max_left ..) cap (by omega)
  intro boundary gone
  rw [split] at gone
  by_cases empty : K.card = 0
  · exact Or.inl (by omega)
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero empty)
  right
  suffices L ≤ K.card by exact_mod_cast this
  apply clean_size (x:=x) floor hi (mem_inter.mp (u.sub (sub hi))).2
  intro j hj w hw edge
  have avoid (S) (zero : cutMass H K S = 0) : w ∉ S := by
    intro ws
    have hit := touch ws edge
    have tot : into H S j ≤ cutMass H K S :=
      single_le_sum (f:=into H S) (fun _ _ => into_nonneg ..) hj
    exact (show (1:ℤ) ≤ 0 from hit.trans (tot.trans_eq zero)).not_gt (by decide)
  rcases cover w hw with survivor|erased
  · have wu : w ∈ U := by
      by_contra out
      exact avoid V boundary (mem_sdiff.mpr ⟨survivor,out⟩)
    exact mem_insert_of_mem (layer_closed h4 u hj wu edge)
  · have eq : w = x := by
      by_contra ne
      exact avoid (R.erase x) gone (mem_erase.mpr ⟨ne,erased⟩)
    simp [eq]

/-- Price the four extra contacts of a nonempty extinction layer.
    The old order-floor argument remains available at arbitrary caps. -/
theorem layer_bound_four {M : ℤ} (h4 : G.CliqueFree 4) (bound : graphDegree G x ≤ 23)
    (m : 0 ≤ M) (u : Eligible G T z U)
    (xr : x ∈ R) (cover : ∀ j ∈ activeSet G, j ∈ T.erase z ∩ activeSet G ∨ j ∈ R) :
    let H := markedGraph G
    let V := (T.erase z ∩ activeSet G) \ U
    let K := layer G U P x
    let a := into H K x
    4*a ≤ M*(cutMass H K V + (cutMass H K R - a)) +
      4*max 0 (8+extraAt G P x-M) := by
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
  · have enough := four_exits h4 bound (sub.trans (u.sub.trans inter_subset_right))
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
    have pays : 4 ≤ cutMass H K V + (cutMass H K R - a) := by
      rw [split,cutMass_card,cutMass_card]
      exact_mod_cast (enough.trans (card_le_card inc)).trans (card_union_le _ _)
    have := mul_le_mul_of_nonneg_left pays m
    omega
  · have zero : a = 0 := by simp [a,not_nonempty_iff_eq_empty.mp empty,into]
    rw [split,zero,mul_zero]
    exact add_nonneg (mul_nonneg m (add_nonneg (nn V) (nn _)))
      (mul_nonneg (by decide) (le_max_left ..))

#print axioms layer_bound_four
#print axioms account
#print axioms layer_bound
end
end Erdos151.Adaptive.Component
