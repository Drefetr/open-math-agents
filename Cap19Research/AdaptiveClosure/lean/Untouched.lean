import Prefix19
import WeightedTouch

/-!
Both untouched-vertex inequalities for the same adaptive walk. The unit
charge counts initially high vertices. The weighted charge counts how
many contacts it takes to lower each score below the threshold.
-/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section
variable {n C q k t : ℕ} {β r z : ℤ} {G : SimpleGraph (Fin n)} {P : Finset (Fin n)}

/-- Vertex-side expression with the positive part taken before summation. -/
def touchPrice (C : ℕ) (G : SimpleGraph (Fin n)) (r z : ℤ) (weighted : Bool) : ℤ :=
  let d := fun y => if weighted then weight C G r y else (1:ℤ)
  (∑ y ∈ highRows C G r, d y) -
    ∑ y ∈ highRows C G r,
      max 0 (into (bare G) (liveSet G univ) y + d y - extraAt G univ y - z)

theorem price_exhausted (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (hr : 1 ≤ r) (erased : univ \ P ⊆ highRows C G r)
    (low : ∀ y ∈ liveSet G P, -r < adaptiveScore C G P y) (z : ℤ) (b : Bool) :
    touchPrice C G r z b ≤
      energy G univ - energy G P + z*((univ \ P).card : ℤ) := by
  have sub : highRows C G r ⊆ liveSet G univ := filter_subset ..
  have high (y) (hy : y ∈ highRows C G r) : adaptiveScore C G univ y ≤ -r :=
    (mem_filter.mp hy).2
  cases b
  · have est := touch_bound (z := z) h4 cap hr sub high erased low
    simp only [touchPrice,Bool.false_eq_true,if_false,sum_const,nsmul_eq_mul,mul_one]
    omega
  · have est := weighted_touch_bound (z := z) h4 cap sub high erased low
    simp only [touchPrice,if_true]
    omega

/-- All times, thresholds and offset prices may be used simultaneously. -/
def Untouched (C q : ℕ) (β : ℤ) (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ (r z : ℤ) (t : ℕ) (b : Bool), 1 ≤ r → -8 ≤ z → 1 ≤ t → t ≤ k →
    prefixCost q β (supportSize G) k t r ≤ exc (J G) - β - 8*(k:ℤ) ∨
      touchPrice C G r z b ≤ exc (J G) - β - 8*(k:ℤ) + (8+z)*((t:ℤ)-1)

theorem Trace.untouched (hq : 2 ≤ q) (hb : 8 ≤ β)
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (tr : Trace C q β G univ k) : Untouched C q β G k := by
  intro r z t b hr hz _ len
  rcases tr.prefix_or hq hb h4 cap sz fl len hr with paid | past
  · exact Or.inl paid
  obtain ⟨Z,lt,erased,low,upper⟩ := past
  have hit := price_exhausted h4 cap hr erased low z b
  have scale := mul_le_mul_of_nonneg_left
    (show ((univ \ Z).card:ℤ) ≤ (t:ℤ)-1 by omega) (show 0 ≤ 8+z by omega)
  right
  linarith only [hit,upper,scale]

/-- Forced-prefix form for an arithmetic certificate with a known lower
bound on the root price. -/
theorem Untouched.force (cuts : Untouched C q β G k)
    (hr : 1 ≤ r) (hz : -8 ≤ z) (ht : 1 ≤ t) (len : t ≤ k) (b : Bool)
    (cost : exc (J G) - β - 8*(k:ℤ) + (8+z)*((t:ℤ)-1) < touchPrice C G r z b) :
    prefixCost q β (supportSize G) k t r ≤ exc (J G) - β - 8*(k:ℤ) :=
  (cuts r z t b hr hz ht len).resolve_right (not_le_of_gt cost)

/-- Uniform version with the original row hypotheses. The possible
whole-witness correction vanishes when r is at most β minus eight. -/
theorem Untouched.uniform (cuts : Untouched C q β G k)
    {w a : ℤ} (hr : 1 ≤ r) (hb : r ≤ β-8) (ht : 1 ≤ t) (len : t ≤ k)
    (rows : ∀ y ∈ liveSet G univ,
      w ≤ into (markedGraph G) (liveSet G univ) y ∧
      into (bare G) (liveSet G univ) y ≤ a ∧
      2*(C:ℤ)+8+r ≤ 3*into (markedGraph G) (liveSet G univ) y + 2*into (bare G) univ y)
    (many : exc (J G) - β - 8*(k:ℤ) + max 0 (17+a-w)*((t:ℤ)-1) < supportSize G) :
    2*r*t - r*(min t ((supportSize G - (k+q))/11) : ℕ) ≤ exc (J G) - β - 8*(k:ℤ) := by
  let z := max (-8) (9+a-w)
  have all : highRows C G r = liveSet G univ := by
    apply filter_true_of_mem
    intro x hx
    have := (rows x hx).2.2
    unfold adaptiveScore gapAt shortfall deficit extraAt
    omega
  have zero : (∑ y ∈ liveSet G univ,
      max 0 (into (bare G) (liveSet G univ) y + 1 - extraAt G univ y - z)) = 0 := by
    apply sum_eq_zero
    intro x hx
    have := rows x hx
    unfold extraAt z
    omega
  have price : touchPrice C G r z false = supportSize G := by
    unfold touchPrice
    simp only [Bool.false_eq_true, if_false, all]
    rw [zero]
    simp only [sub_zero, sum_const, nsmul_eq_mul, mul_one, root_live]
    rfl
  have hit := cuts.force hr (show -8 ≤ z by unfold z; omega) ht len false
    (by rw [price,show 8+z = max 0 (17+a-w) by unfold z; omega]; exact many)
  simpa only [prefixCost,max_eq_left (show r-(β-8) ≤ 0 by omega),zero_mul,sub_zero] using hit

/-- Simultaneous payment, terminal colourability and both untouched cuts.
No identification of two separately chosen walks is required. -/
theorem adaptive_walk_untouched (hq : 2 ≤ q) (hc : 8 ≤ C) (hb : 8 ≤ β)
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q) (bad : ¬ Colourable G) :
    ∃ k S p a, Walk G (k+1) S p a ∧ GraphColourable (restrict (markedGraph G) S) ∧
      Trace C q β G univ k ∧ Untouched C q β G k ∧ PaidTrace C q β G univ k p ∧
      q+k ≤ supportSize G ∧ β+8*(k:ℤ) ≤ exc (J G) ∧
      payment C q β (supportSize G) k ≤ ((k:ℤ)+q)*p +
        2*(k+1:ℤ)*reserve C G univ + 2*((q:ℤ)-1)*exc (J G) := by
  obtain ⟨k,S,p,a,w,good,tr,rest⟩ := adaptive_walk_trace hq hc hb h4 cap sz fl bad
  exact ⟨k,S,p,a,w,good,tr,tr.untouched hq hb h4 cap sz fl,rest⟩

#print axioms Untouched.uniform
#print axioms adaptive_walk_untouched
end
end Erdos151.Adaptive
