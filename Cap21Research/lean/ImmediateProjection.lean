import ImmediateLoss

/-! A fee at each prefix length of the sorted capacities is equivalent to
    imposing the capacity inequality on every subset of pending rows. -/
namespace Erdos151.Adaptive.Immediate
open Finset
open scoped Classical
variable {α β : Type} {Y : Finset α} {R : Finset β}

private theorem positive_part (f : α → ℤ) (b t : ℤ) :
    (∑ y ∈ Y, max 0 (f y - b)) ≤ t ↔
    ∀ A ⊆ Y, (∑ y ∈ A, f y) ≤ t + b * A.card := by
  constructor
  · intro h A sub
    have a : (∑ y ∈ A, (f y - b)) ≤ ∑ y ∈ A, max 0 (f y - b) :=
      sum_le_sum fun _ _ => le_max_right ..
    have p := a.trans ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_left ..)).trans h)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm] at p
    omega
  · intro h
    let A := Y.filter fun y => b < f y
    have e : (∑ y ∈ Y, max 0 (f y - b)) = ∑ y ∈ A, (f y - b) := by
      unfold A
      rw [sum_filter]
      refine sum_congr rfl fun _ _ => ?_
      split <;> omega
    rw [e,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm]
    have u := h A (filter_subset ..)
    omega

private theorem minimum_sum (c : β → ℤ) (k t : ℤ) :
    t ≤ ∑ x ∈ R, min k (c x) ↔
    ∀ S ⊆ R, t ≤ (∑ x ∈ S, c x) + ((R.card:ℤ)-S.card)*k := by
  have split (S : Finset β) (sub : S ⊆ R) :
      (∑ x ∈ S, c x) + ((R.card:ℤ)-S.card)*k =
        (∑ _x ∈ R \ S, k) + ∑ x ∈ S, c x := by
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),add_comm]
  constructor
  · intro h S sub
    rw [split S sub]
    refine h.trans ?_
    rw [← sum_sdiff sub]
    exact add_le_add (sum_le_sum fun _ _ => min_le_left ..) (sum_le_sum fun _ _ => min_le_right ..)
  · intro h
    let S := R.filter fun x => c x < k
    have sub : S ⊆ R := filter_subset ..
    have a := h S sub
    rw [split S sub] at a
    rw [← sum_sdiff sub]
    refine a.trans (le_of_eq (congrArg₂ (· + ·) ?_ ?_))
    · refine sum_congr rfl fun x hx => ?_
      have u := mem_sdiff.mp hx
      exact (min_eq_left (le_of_not_gt fun lt => u.2 (mem_filter.mpr ⟨u.1,lt⟩))).symm
    · exact sum_congr rfl fun x hx => (min_eq_right (mem_filter.mp hx).2.le).symm

theorem all_subsets_iff (r : α → ℤ) (c : β → ℤ) (δ : ℤ) :
    (∀ S ⊆ R, (∑ y ∈ Y, max 0 (r y - R.card + S.card)) ≤ δ + ∑ x ∈ S, c x) ↔
    ∀ A ⊆ Y, (∑ y ∈ A, r y) ≤ δ + ∑ x ∈ R, min (A.card:ℤ) (c x) := by
  have form (y : α) (S : Finset β) : r y - R.card + S.card = r y - ((R.card:ℤ)-S.card) := by omega
  simp only [form,positive_part]
  constructor
  · intro h A sub
    rw [← sub_le_iff_le_add',minimum_sum]
    intro S sel
    have := h S sel A sub
    omega
  · intro h S sel A sub
    have u := h A sub
    rw [← sub_le_iff_le_add',minimum_sum] at u
    have := u S sel
    omega

/-- Only one cheapest subset at each cardinality is needed, including
    zero and the whole set. Ties can be broken arbitrarily. -/
theorem sorted_iff (r : α → ℤ) (c : β → ℤ) (δ : ℤ) :
    (∀ ell ≤ R.card, ∃ S ⊆ R, S.card = ell ∧
      (∀ A ⊆ R, A.card = ell → (∑ x ∈ S, c x) ≤ ∑ x ∈ A, c x) ∧
      (∑ y ∈ Y, max 0 (r y - R.card + ell)) ≤ δ + ∑ x ∈ S, c x) ↔
    ∀ A ⊆ Y, (∑ y ∈ A, r y) ≤ δ + ∑ x ∈ R, min (A.card:ℤ) (c x) := by
  rw [← all_subsets_iff]
  constructor
  · intro h S sub
    obtain ⟨_,_,_,best,ok⟩ := h S.card (card_le_card sub)
    exact ok.trans (add_le_add le_rfl (best S sub rfl))
  · intro h ell le
    obtain ⟨S,mem,best⟩ := exists_min_image _ (fun s => ∑ x ∈ s, c x) (powersetCard_nonempty.mpr le)
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp mem
    exact ⟨S,sub,eq,fun A ha e => best A (mem_powersetCard.mpr ⟨ha,e⟩),eq ▸ h S sub⟩

#print axioms all_subsets_iff
#print axioms sorted_iff
end Erdos151.Adaptive.Immediate
