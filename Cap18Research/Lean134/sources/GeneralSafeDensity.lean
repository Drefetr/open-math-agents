import CompareInfra

/-! Link bound extracted from GeneralSafeDensity. -/
namespace Erdos151.GeneralLower.PaidDeletion.SafeDensity
open Finset SimpleGraph Erdos151.GeneralContactEstimates Erdos151.Order67
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}

theorem link_mass (k : G.CliqueFree 4) (L : Finset (Fin n))
    (inside : ∀ x ∈ L, G.Adj v x) :
    2 * mass G L ≤ (L.card : ℤ)^2 := by
  by_cases empty : L = ∅
  · simp [mass,empty]
  obtain ⟨x,hx,best⟩ := exists_max_image L (into G L) (nonempty_iff_ne_empty.mpr empty)
  let A := L.filter (G.Adj x)
  have sub : A ⊆ L := filter_subset _ _
  have bound (y) (hy : y ∈ A) : into G L y ≤ ((L \ A).card : ℤ) := by
    rw [into_card]
    apply Int.ofNat_le.mpr
    apply card_le_card
    intro z hz
    obtain ⟨uy,xy⟩ := mem_filter.mp hy
    obtain ⟨uz,yz⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨uz,fun h => graphCliqueFour_false k (inside x hx) (inside y uy)
      (inside z uz) xy yz (mem_filter.mp h).2.symm⟩
  have other (y) (hy : y ∈ L \ A) : into G L y ≤ (A.card : ℤ) := by
    simpa only [into_card,A] using best y (mem_sdiff.mp hy).1
  have h := add_le_add (sum_le_sum other) (sum_le_sum bound)
  rw [sum_sdiff sub,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  have eq : (L.card : ℤ) = ((L \ A).card : ℤ) + (A.card : ℤ) := by
    rw [card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  unfold mass
  rw [eq]
  nlinarith only [h,sq_nonneg (((L \ A).card : ℤ) - A.card)]

end Erdos151.GeneralLower.PaidDeletion.SafeDensity
