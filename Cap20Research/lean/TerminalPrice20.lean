import Bid162

/-! Sum one pair of comparison degree prices over the terminal remainder. -/
namespace Erdos151.Cap20
open Erdos151.Cap19 (Slice Bounds)
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {G : SimpleGraph (Fin 162)} {F : Finset (Fin 162)}
  {k : ℕ} {p a U : ℤ} {z : Bool → Fin 162 → ℕ}

private theorem terminal_lines (t : Terminal162 G F k p a U z)
    {paid off price d₀ d₁ : ℤ} (pos : 0 ≤ price)
    (idle : ∀ d : ℕ, d ≤ 20 → price * Z k d - paid*d - off*d ≤ d₀)
    (tag : ∀ d : ℕ, d ≤ 20 → price * Z k d - paid*d ≤ d₁) :
    -paid * (graphWidth G-p-2*a) - off * (loadOn G univ (univ \ activeSet G)-U) ≤
      2*((162-supportSize G : ℕ):ℤ)*d₀ + 2*((supportSize G-(k+1) : ℕ):ℤ)*d₁ := by
  let I := univ \ activeSet G
  let S := F ∩ activeSet G
  have split : I ∪ S = F := by
    ext y
    by_cases hy : y ∈ activeSet G
    · simp [I,S,hy]
    · have inside := t.inside (mem_sdiff.mpr ⟨mem_univ y,hy⟩)
      simp [I,S,hy,inside]
  have apart : Disjoint I S := by
    refine disjoint_left.mpr fun y hi hs => ?_
    exact (mem_sdiff.mp hi).2 (mem_inter.mp hs).2
  have bound (i : Bool) :
      price * (∑ y ∈ F, Z k (z i y)) - paid * (∑ y ∈ F, (z i y : ℤ)) -
        off * (∑ y ∈ I, (z i y : ℤ)) ≤
      ((162-supportSize G : ℕ):ℤ)*d₀ + ((supportSize G-(k+1) : ℕ):ℤ)*d₁ := by
    have offsum := sum_le_sum (s := I) fun y _ => idle (z i y) (t.degree i y)
    have tagsum := sum_le_sum (s := S) fun y _ => tag (z i y) (t.degree i y)
    simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at offsum tagsum
    have ni : I.card = 162-supportSize G := t.inactive_card
    have ns : S.card = supportSize G-(k+1) := t.active_card
    rw [ni] at offsum
    rw [ns] at tagsum
    have combine (f : Fin 162 → ℤ) : ∑ y ∈ F, f y = (∑ y ∈ I, f y) + ∑ y ∈ S, f y := by
      rw [← sum_union apart, split]
    rw [combine,combine]
    linarith only [offsum,tagsum]
  have both := sum_le_sum (s := univ) fun i _ => bound i
  simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_bool,
    nsmul_eq_mul, I, t.total, t.inactive] at both
  have nonneg := mul_nonneg pos t.deficiency
  norm_num at both nonneg
  linarith only [both,nonneg]

/-- The signed inactive term uses only untagged degrees. The nonnegative
price on the combined deficiency permits dropping it after summation. -/
theorem Terminal162.price (t : Terminal162 G F k p a U z)
    {b : Bid} {m : ℤ} {l : Bounds} (fit : b.fits (supportSize G) k m l) :
    -(b.paid:ℤ) * (graphWidth G-p-2*a) -
      b.inactive * (loadOn G univ (univ \ activeSet G)-U) ≤
      2*((162-supportSize G : ℕ):ℤ)*l.d0 + 2*((supportSize G-(k+1) : ℕ):ℤ)*l.d1 := by
  obtain ⟨_, _, _, _, idle, tag, _⟩ := fit
  apply terminal_lines t (Int.natCast_nonneg b.z)
  · exact idle
  · simpa only [Bid.line, if_true, sub_zero] using tag

#print axioms Terminal162.price
end
end Erdos151.Cap20
