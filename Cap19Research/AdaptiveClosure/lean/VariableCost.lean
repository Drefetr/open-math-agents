import Prefix19

/-!
The lower bound on selected excess may vary along a trace. Charge each
counter to the largest eligible payments separately, using the elementary
dual formula for the sum of the largest entries of a finite sequence.
-/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
open private erase_card from Prefix19
noncomputable section

variable {n C q k l : ℕ} {β u v : ℤ} {G : SimpleGraph (Fin n)}
  {P : Finset (Fin n)} {m : ℕ → ℤ} {I : Finset (Fin n) → Prop}

/-- A lower bound for each nonterminal choice. The invariant may encode
information carried from earlier positions, e.g. their high-score class. -/
def Forced (C q : ℕ) (β : ℤ) (G : SimpleGraph (Fin n)) (k : ℕ)
    (m : ℕ → ℤ) (I : Finset (Fin n) → Prop) : Prop :=
  ∀ (P : Finset (Fin n)) (l : ℕ) (x : Fin n), Trace C q β G P (l+1) →
    (univ \ P).card + (l+1) = k → I P → Live G P x →
    (∀ y ∈ liveSet G P, adaptiveScore C G P x ≤ adaptiveScore C G P y) →
      m (univ \ P).card ≤ extraAt G P x ∧ I (P.erase x)

/-- The same gap bounds as for constant thresholds, with two independent
nonnegative prices u and v for the costly steps. -/
def variableCost (q : ℕ) (β : ℤ) (s k : ℕ) (m : ℕ → ℤ) (u v : ℤ) : ℤ :=
  let gap := s - (k+q)
  2 * (∑ i ∈ range k, m i) -
    (u * (min k (gap/11) : ℕ) + ∑ i ∈ range k, max 0 (m i-u)) -
    (v * (min k (gap/(q-1)) : ℕ) + ∑ i ∈ range k, max 0 (m i-(β-8)-v))

private def net (β u v r : ℤ) : ℤ :=
  2*r - max 0 (r-u) - max 0 (r-(β-8)-v)

private theorem net_price {r : ℤ} {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1)
    (hv : 0 ≤ v) :
    net β u v r - u*a - v*b ≤ 2*r - r*a - max 0 (r-(β-8))*b := by
  unfold net
  rcases show a = 0 ∨ a = 1 by omega with h | h <;>
    rcases show b = 0 ∨ b = 1 by omega with j | j <;>
      simp only [h, j, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one] <;> omega

private theorem Trace.sum_net (h4 : G.CliqueFree 4)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (tr : Trace C q β G P l) (card : (univ \ P).card + l = k)
    (start : I P) (force : Forced C q β G k m I) (u : ℤ) (hv : 0 ≤ v) :
    ∃ a b : ℕ, a ≤ l ∧ b ≤ l ∧
      q+l+11*a ≤ (liveSet G P).card ∧ q+l+(q-1)*b ≤ (liveSet G P).card ∧
      β + 8*(l:ℤ) + (∑ i ∈ range l, net β u v (m ((univ \ P).card + i))) -
        u*a - v*b ≤ energy G P := by
  induction tr with
  | stop lo en => exact ⟨0,0,by decide,by decide,by simpa,by simpa,by simpa⟩
  | @step P l x hx least next ih =>
    obtain ⟨high,post⟩ := force P l x (.step hx least next) card start hx least
    obtain ⟨a,b,ha,hb,ca,cb,pay⟩ := excess_step h4 sz fl hx high
    obtain ⟨A,B,hA,hB,cA,cB,tail⟩ := ih (by rw [erase_card hx.mem]; omega) post
    refine ⟨a+A,b+B,by omega,by omega,by omega,?_,?_⟩
    · rw [Nat.mul_add]
      omega
    · have price := net_price (β := β) (u := u) (r := m (univ \ P).card) ha hb hv
      rw [erase_card hx.mem] at tail
      rw [sum_range_succ']
      simp only [Nat.add_zero]
      simp only [Nat.add_assoc, Nat.add_comm 1] at tail
      push_cast
      linarith only [price,pay,tail]

/-- Suffix version. The initial invariant for this segment is supplied
explicitly. The counter bounds may use all available slack in the suffix. -/
theorem Trace.variable_cost_suffix (hq : 2 ≤ q) (h4 : G.CliqueFree 4)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (tr : Trace C q β G P l) (card : (univ \ P).card + l = k)
    (erased : univ \ P ⊆ liveSet G univ)
    (start : I P) (force : Forced C q β G k m I) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    variableCost q β (supportSize G - (univ \ P).card) l
      (fun i => m ((univ \ P).card+i)) u v ≤ energy G P - β - 8*(l:ℤ) := by
  obtain ⟨a,b,la,lb,ca,cb,total⟩ := tr.sum_net h4 sz fl card start force u hv
  have inc : liveSet G P ⊆ liveSet G univ \ (univ \ P) := by
    intro y hy
    exact mem_sdiff.mpr ⟨liveSet_subset (subset_univ _) hy,
      fun mem => (mem_sdiff.mp mem).2 (mem_filter.mp hy).1⟩
  have size := card_le_card inc
  rw [card_sdiff_of_subset erased,root_live] at size
  change (liveSet G P).card ≤ supportSize G - (univ \ P).card at size
  let gap := supportSize G - (univ \ P).card - (l+q)
  have ha : (a:ℤ) ≤ (min l (gap/11) : ℕ) := by unfold gap; omega
  have hb : (b:ℤ) ≤ (min l (gap/(q-1)) : ℕ) := by
    apply Int.ofNat_le.mpr
    exact le_min lb ((Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [Nat.mul_comm]
      unfold gap
      omega))
  unfold net at total
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum] at total
  unfold variableCost
  dsimp only
  linarith only [total, mul_le_mul_of_nonneg_left ha hu, mul_le_mul_of_nonneg_left hb hv]

/-- Sum the forced excess bounds of all nonterminal choices on a single
trace. Prices u and v can be chosen after the excess schedule is fixed. -/
theorem Trace.variable_cost (hq : 2 ≤ q) (h4 : G.CliqueFree 4)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (tr : Trace C q β G univ k)
    (rootI : I univ) (force : Forced C q β G k m I) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    variableCost q β (supportSize G) k m u v ≤ exc (J G) - β - 8*(k:ℤ) := by
  simpa [energy_root] using tr.variable_cost_suffix hq h4 sz fl (by simp) (by simp)
    rootI force hu hv

#print axioms Trace.variable_cost_suffix
#print axioms Trace.variable_cost
end
end Erdos151.Adaptive
