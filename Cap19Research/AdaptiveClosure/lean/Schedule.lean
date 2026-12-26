import Untouched
import VariableCost

/-!
Signed and time-dependent thresholds. A bound on the energy still needed
by the suffix can be fed back into the next round of threshold tests.
Each round uses only earlier proven bounds. No fixed point is assumed.
-/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
open private erase_card high_mem from Prefix19
noncomputable section

variable {n C q k : ℕ} {β : ℤ} {G : SimpleGraph (Fin n)} {m f R : ℕ → ℤ}

/-- A bound on every remaining nonempty trace, justified by an invariant
that is preserved when taking the selected minimiser. -/
def Forecast (C q : ℕ) (β : ℤ) (G : SimpleGraph (Fin n)) (k : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ I : Finset (Fin n) → Prop, I univ ∧
    ∀ (P : Finset (Fin n)) (l : ℕ) (x : Fin n), Trace C q β G P (l+1) →
      (univ \ P).card + (l+1) = k → I P → Live G P x →
      (∀ y ∈ liveSet G P, adaptiveScore C G P x ≤ adaptiveScore C G P y) →
      f (univ \ P).card ≤ energy G P - β - 8*((l+1:ℕ):ℤ) ∧ I (P.erase x)

theorem forecast_zero (C q k : ℕ) (hb : 8 ≤ β) (h4 : G.CliqueFree 4)
    (fl : ∀ Q, Witness G Q → β ≤ exc Q) :
    Forecast C q β G k (fun _ => 0) := by
  refine ⟨fun _ => True,trivial,?_⟩
  intro P l x tr _ _ _ _
  have := (tr.floors h4 hb fl).2
  exact ⟨by dsimp; omega,trivial⟩

/-- A threshold at index i can follow from the trivial degree floor,
a witness row at the first step, or a signed weighted price. -/
def Trigger (C : ℕ) (G : SimpleGraph (Fin n)) (σ : ℤ) (f : ℕ → ℤ) (i : ℕ) (r : ℤ) : Prop :=
  r ≤ -2*((C:ℤ)-8) ∨
  (i = 0 ∧ (highRows C G r).Nonempty) ∨
  ∃ z : ℤ, σ - f i + (8+z)*i < touchPrice C G r z true

/-- The selected vertex comes from an initially eligible row. Its current
bare degree is bounded by the initial one. This improves m even when the
threshold on negative adaptiveScore has become nonpositive. -/
def RowFloor (C : ℕ) (G : SimpleGraph (Fin n)) (r m : ℤ) : Prop :=
  m ≤ 0 ∨ m ≤ r ∨
  ∀ y ∈ highRows C G r, 3*m ≤ r + 2*((C:ℤ)-8-into (bare G) univ y) + 2

def Schedule (C q : ℕ) (β : ℤ) (G : SimpleGraph (Fin n)) (k : ℕ) (m : ℕ → ℤ) : Prop :=
  ∃ I, I univ ∧ Forced C q β G k m I

private theorem trigger_high {P : Finset (Fin n)} {x : Fin n} {r σ : ℤ}
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (hx : Live G P x)
    (least : ∀ y ∈ liveSet G P, adaptiveScore C G P x ≤ adaptiveScore C G P y)
    (erased : univ \ P ⊆ highRows C G r)
    (test : Trigger C G σ f (univ \ P).card r)
    (upper : energy G univ - energy G P ≤ σ - f (univ \ P).card + 8*((univ \ P).card:ℤ)) :
    adaptiveScore C G P x ≤ -r := by
  rcases test with trivialBound | ⟨zero,y,hy⟩ | ⟨z,strict⟩
  · have nonneg := into_nonneg (bare G) P x
    have en := (deficit_bounds h4 cap (mem_filter.mpr ⟨hx.mem,hx⟩ : x ∈ liveSet G P)).1
    unfold adaptiveScore gapAt shortfall deficit
    omega
  · have full : P = univ := by
      apply eq_univ_of_forall
      intro v
      by_contra miss
      have : v ∈ univ \ P := mem_sdiff.mpr ⟨mem_univ _,miss⟩
      exact (card_ne_zero_of_mem this) zero
    subst P
    exact (least y (mem_filter.mp hy).1).trans (mem_filter.mp hy).2
  by_contra! missed
  have low (y) (hy : y ∈ liveSet G P) := lt_of_lt_of_le missed (least y hy)
  have est := weighted_touch_bound (z := z) h4 cap (filter_subset ..)
    (fun _ h => (mem_filter.mp h).2) erased low
  simp only [touchPrice,highRows,if_true] at strict
  linarith only [strict,est,upper]

/-- Keep the score bound itself, before converting it to selected excess. -/
def ScoreInvariant (C q : ℕ) (β : ℤ) (G : SimpleGraph (Fin n)) (k : ℕ)
    (R : ℕ → ℤ) (I : Finset (Fin n) → Prop) : Prop :=
  ∀ (P : Finset (Fin n)) (l : ℕ) (x : Fin n), Trace C q β G P (l+1) →
    (univ \ P).card + (l+1) = k → I P → Live G P x →
    (∀ y ∈ liveSet G P, adaptiveScore C G P x ≤ adaptiveScore C G P y) →
      adaptiveScore C G P x ≤ -R (univ \ P).card ∧ I (P.erase x)

def Scored (C q : ℕ) (β : ℤ) (G : SimpleGraph (Fin n)) (k : ℕ) (R : ℕ → ℤ) : Prop :=
  ∃ I, I univ ∧ ScoreInvariant C q β G k R I

/-- A sufficient criterion for a whole schedule. Index i starts at zero.
The thresholds need only be nonincreasing on the k relevant steps. -/
theorem Forecast.scored (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (prior : Forecast C q β G k f)
    (down : ∀ i j, i ≤ j → j < k → R j ≤ R i)
    (test : ∀ i, i < k → Trigger C G (exc (J G) - β - 8*(k:ℤ)) f i (R i)) :
    Scored C q β G k R := by
  obtain ⟨I,root,prior⟩ := prior
  let A (P : Finset (Fin n)) := ∀ j, (univ \ P).card ≤ j → j < k →
    univ \ P ⊆ highRows C G (R j)
  refine ⟨fun P => I P ∧ A P,⟨root,by unfold A; simp⟩,?_⟩
  intro P l x tr card st hx least
  obtain ⟨remain,post⟩ := prior P l x tr card st.1 hx least
  have lt : (univ \ P).card < k := by omega
  have hit := trigger_high h4 cap hx least (st.2 _ le_rfl lt) (test _ lt)
    (by rw [energy_root]; omega)
  refine ⟨hit,post,?_⟩
  intro j le hj y hy
  rw [erase_card hx.mem] at le
  have inc : (univ \ P).card ≤ j := by omega
  by_cases eq : y = x
  · subst y
    exact high_mem hx (hit.trans (neg_le_neg (down _ _ inc hj)))
  exact st.2 j inc hj (mem_sdiff.mpr ⟨mem_univ _,fun h =>
    (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨eq,h⟩)⟩)

theorem Scored.schedule (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (scored : Scored C q β G k R)
    (floor : ∀ i, i < k → RowFloor C G (R i) (m i)) :
    Schedule C q β G k m := by
  obtain ⟨I,root,ok⟩ := scored
  refine ⟨I,root,?_⟩
  intro P l x tr card st hx least
  obtain ⟨hit,post⟩ := ok P l x tr card st hx least
  have lt : (univ \ P).card < k := by omega
  constructor
  · obtain ⟨ep,lim⟩ := deficit_bounds h4 cap (mem_filter.mpr ⟨hx.mem,hx⟩ : x ∈ liveSet G P)
    have old := high_mem hx hit
    unfold adaptiveScore gapAt shortfall at hit
    rcases floor _ lt with h | h | h
    · omega
    · omega
    · have := h x old
      have := into_mono (bare G) (subset_univ P) x
      unfold deficit at hit
      omega
  · exact post

/-- Every certified schedule implies a family of linear energy prices. -/
theorem Schedule.cost (hq : 2 ≤ q) (h4 : G.CliqueFree 4)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (tr : Trace C q β G univ k) (sch : Schedule C q β G k m)
    {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    variableCost q β (supportSize G) k m u v ≤ exc (J G) - β - 8*(k:ℤ) := by
  obtain ⟨I,root,force⟩ := sch
  exact tr.variable_cost hq h4 sz fl root force hu hv

/-- Reprice each suffix independently to obtain a new valid forecast. -/
theorem Schedule.forecast (hq : 2 ≤ q) (h4 : G.CliqueFree 4)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (sch : Schedule C q β G k m)
    (bounds : ∀ i, i < k → ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧
      f i ≤ variableCost q β (supportSize G - i) (k-i) (fun j => m (i+j)) u v) :
    Forecast C q β G k f := by
  obtain ⟨I,root,force⟩ := sch
  refine ⟨fun P => I P ∧ univ \ P ⊆ liveSet G univ,⟨root,by simp⟩,?_⟩
  intro P l x tr card st hx least
  obtain ⟨u,v,hu,hv,bound⟩ := bounds (univ \ P).card (by omega)
  rw [show k - (univ \ P).card = l+1 by omega] at bound
  refine ⟨bound.trans (tr.variable_cost_suffix hq h4 sz fl card st.2 st.1 force hu hv),
    (force P l x tr card st.1 hx least).2,?_⟩
  intro y hy
  by_cases eq : y = x
  · subst y
    exact liveSet_subset (subset_univ P) (mem_filter.mpr ⟨hx.mem,hx⟩)
  exact st.2 (mem_sdiff.mpr ⟨mem_univ _,fun h =>
    (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨eq,h⟩)⟩)

#print axioms Forecast.scored
#print axioms Scored.schedule
#print axioms Schedule.cost
#print axioms Schedule.forecast
end
end Erdos151.Adaptive
