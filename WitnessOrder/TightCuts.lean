import WitnessOrder.SmallStars

/-!
# Counting tens at a cut

When the maximum degree is ten, a surviving nine cannot have
an edge across the cut and a ten can have at most one. The same
accounting works after a position at which the centre was retained
is removed.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}


theorem fine_cut (k : Q.CliqueFree 4) (inside : H ⊆ Q.neighborFinset x)
    (hard : Firm Q H) (sub : A ⊆ H) (sz : H.card ≤ 9) (lo : 2 ≤ A.card)
    (hi : A.card ≤ 7) : 2 ≤ cutMass Q A (H \ A) := by
  have := card_sdiff_add_card_eq_card sub
  by_cases few : A.card ≤ 4
  · exact hard.exit_bound k inside sub few (by omega)
  have h := hard.exit_bound k inside (show H \ A ⊆ H from sdiff_subset) (by omega)
    (by rw [Finset.sdiff_sdiff_eq_self sub]; exact hi)
  rw [Finset.sdiff_sdiff_eq_self sub,cross_comm] at h
  exact h

theorem Stable.funded {B : Finset (Fin n)} (s : Stable Q H A)
    (top : ∀ i ∈ H, Q.degree i ≤ 10) (inc : B ⊆ A)
    (cut : 2 ≤ cutMass Q B (H \ A)) : 2 ≤ (large Q B).card := by
  have point (i) (hi : i ∈ B) : into Q (H \ A) i ≤
      if 10 ≤ Q.degree i then (1 : ℤ) else 0 := by
    have b := s.pay i (inc hi)
    have := top i (s.sub (inc hi))
    rw [valence]
    unfold wt at b
    split <;> omega
  have t := cut.trans (sum_le_sum point)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at t
  unfold large
  omega

theorem Stable.funded_after (s : Stable Q H A) (k : Q.CliqueFree 4)
    (inside : H ⊆ Q.neighborFinset x) (top : ∀ i ∈ H, Q.degree i ≤ 10)
    (size : H.card ≤ 10) (lo : 3 ≤ A.card) (hi : A.card ≤ 8)
    (hv : v ∈ A) (kept : Kept Q H v) : 2 ≤ (large Q (A.erase v)).card := by
  have n := card_erase_add_one (s.sub hv)
  have a := card_erase_add_one hv
  have h := fine_cut k ((erase_subset v H).trans inside) kept.after (erase_subset_erase v s.sub)
    (by omega) (by omega) (by omega)
  rw [show H.erase v \ A.erase v = H \ A by ext; simp; grind] at h
  exact s.funded top (erase_subset ..) h

theorem large_le (Q : SimpleGraph (Fin n)) (sub : A ⊆ H) : large Q A ⊆ large Q H :=
  filter_subset_filter _ sub

theorem avoid_large (h : (large Q H).card ≤ 2) (hv : v ∈ large Q H)
    (sub : A ⊆ H) (off : v ∉ A) : (large Q A).card ≤ 1 := by
  have inc : large Q A ⊆ (large Q H).erase v :=
    fun i hi => mem_erase.mpr ⟨fun e => off (e ▸ (mem_filter.mp hi).1),large_le Q sub hi⟩
  have := card_erase_add_one hv
  exact (card_le_card inc).trans (by omega)

theorem lost_size (k : Q.CliqueFree 4) (sub : H ⊆ Q.neighborFinset x)
    (s : Stable Q H A) (small : Q.edgeFinset.card ≤ 105)
    (lo : 9 ≤ H.card) (hi : H.card ≤ 10)
    (bill : 120 + lossBill Q H (H \ A) ≤ 2 * (Q.edgeFinset.card : ℤ)) :
    (H \ A).card ≤ 6 := by
  have b := link_bound k ((show H \ A ⊆ H from sdiff_subset).trans sub)
  have := card_sdiff_add_card_eq_card s.sub
  rw [lossBill] at bill
  by_contra! high
  have d : (H \ A).card = 7 ∨ (H \ A).card = 8 ∨ (H \ A).card = 9 ∨
      (H \ A).card = 10 := by omega
  rcases d with t|t|t|t <;> rw [t] at bill b <;> norm_num at bill b <;> omega

theorem nine_tens (k : Q.CliqueFree 4) (m : Minimal Q)
    (top : ∀ i ∈ sites Q, Q.degree i ≤ 10) (d : Q.degree x = 9)
    (small : Q.edgeFinset.card ≤ 105) (out : Outcomes Q (Q.neighborFinset x)) :
    3 ≤ (large Q (Q.neighborFinset x)).card := by
  let H := Q.neighborFinset x
  have size : H.card = 9 := (card_neighborFinset_eq_degree ..).trans d
  have tops (i) (hi : i ∈ H) := top i (neighbors_in Q _ hi)
  have hx : x ∈ sites Q := mem_sites.mpr (Q.mem_support.mp
    ((Q.degree_pos_iff_mem_support x).mp (by omega)))
  have forced {i A} (hi : i ∈ H) (s : Stable Q H A) (miss : i ∉ A)
      (bill : 120 + lossBill Q H (H \ A) ≤ 2 * (Q.edgeFinset.card : ℤ)) :
      3 ≤ A.card ∧ A.card ≤ 8 ∧ 2 ≤ (large Q A).card := by
    have smallA := lost_size k (Subset.refl H) s small size.ge (by omega) bill
    have pos : 0 < (H \ A).card := card_pos.mpr ⟨_,mem_sdiff.mpr ⟨hi,miss⟩⟩
    have := card_sdiff_add_card_eq_card s.sub
    refine ⟨by omega,by omega,s.funded tops (Subset.refl _) ?_⟩
    by_cases a : A.card ≤ 7
    · exact fine_cut k (Subset.refl H) (hard_link m hx) s.sub size.le (by omega) a
    have p := cost_two (show H \ A ⊆ H from sdiff_subset) k (Subset.refl H)
      (two_link m x) (card_pos.mp pos) (by omega)
    rw [Finset.sdiff_sdiff_eq_self s.sub,cross_comm] at p
    exact p
  by_contra! few
  change (large Q H).card < 3 at few
  obtain ⟨i,hi,A,s,miss,bill⟩ := nine_loss k m d out
  obtain ⟨lo,up,num⟩ := forced hi s miss bill
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < (large Q A).card)
  have vi := (mem_filter.mp hv).1
  have t : v ∈ large Q H := large_le Q s.sub hv
  rcases out v (s.sub vi) with yes|⟨B,b,no,cost⟩
  · obtain ⟨r⟩ := yes
    have a := s.funded_after k (Subset.refl H) tops (by rw [card_neighborFinset_eq_degree,d]; decide) lo up vi r
    have := avoid_large (by omega) t ((erase_subset v A).trans s.sub) (notMem_erase _ _)
    omega
  · have a := (forced (s.sub vi) b no cost).2.2
    have := avoid_large (by omega) t b.sub no
    omega


end
end Erdos151.GeneralLower.Order27
