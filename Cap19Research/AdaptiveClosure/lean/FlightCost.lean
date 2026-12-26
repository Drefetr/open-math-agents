import RouteBase
import JointLoss

/-!
Reprice every suffix on the same route, keeping the final remainder F
in the invariant. Since energy drops are even, a split charge and a
whole-witness charge can each be rounded up to the next even integer.
The parity switch can be selected independently for every suffix.
-/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
open private erase_card from Prefix19
noncomputable section

variable {n C q k l : ℕ} {β u v p : ℤ} {G : SimpleGraph (Fin n)}
  {F P : Finset (Fin n)} {m f : ℕ → ℤ} {I : Finset (Fin n) → Prop}
  {parity : Bool}

/-- Optional correction for rounding a charge up to an even number. -/
def parityExtra (parity : Bool) (e : ℤ) : ℤ := if parity then e%2 else 0

/-- Price independent bounds on the numbers of large and whole losses.
At selected excess m, a large loss saves at most m minus its parity bit
unless a witness is lost entirely. The second discount covers that case. -/
def flightCost (q : ℕ) (β : ℤ) (s k : ℕ) (m : ℕ → ℤ) (u v : ℤ) (parity : Bool) : ℤ :=
  let gap := s - (k+q)
  2 * (∑ i ∈ range k, m i) -
    (u * (min k (gap/11) : ℕ) +
      ∑ i ∈ range k, max 0 (m i - parityExtra parity (m i) - u)) -
    (v * (min k (gap/(q-1)) : ℕ) +
      ∑ i ∈ range k, max 0 (m i + parityExtra parity (m i) - (β + parityExtra parity β - 8) - v))

theorem flightCost_false (q : ℕ) (β : ℤ) (s k : ℕ) (m : ℕ → ℤ) (u v : ℤ) :
    flightCost q β s k m u v false = variableCost q β s k m u v := by
  simp [flightCost, variableCost, parityExtra]

private def flightNet (β u v r : ℤ) (parity : Bool) : ℤ :=
  2*r - max 0 (r - parityExtra parity r - u) -
    max 0 (r + parityExtra parity r - (β + parityExtra parity β - 8) - v)

private theorem flight_price {r i j : ℤ} {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1)
    (hv : 0 ≤ v)
    (pay : 2*j + 8 + 2*r - r*a - max 0 (r-(β-8))*b ≤ 2*i) :
    2*j + 8 + flightNet β u v r parity - u*a - v*b ≤ 2*i := by
  unfold flightNet parityExtra
  rcases show a = 0 ∨ a = 1 by omega with h | h <;>
    rcases show b = 0 ∨ b = 1 by omega with g | g <;>
      cases parity <;> simp only [h,g,Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,
        Bool.false_eq_true,if_false,if_true] at pay ⊢ <;> omega

private def FlightDemand (C q : ℕ) (β : ℤ) (G : SimpleGraph (Fin n))
    (F : Finset (Fin n)) (k : ℕ) (m : ℕ → ℤ) (I : Finset (Fin n) → Prop) : Prop :=
  ∀ P l x p, Route C q β G F (P.erase x) l p → (univ \ P).card + (l+1) = k →
    I P → Live G P x →
    (∀ y ∈ liveSet G P, adaptiveScore C G P x ≤ adaptiveScore C G P y) →
    m (univ \ P).card ≤ extraAt G P x ∧ I (P.erase x)

private theorem Route.flight_net (h4 : G.CliqueFree 4)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (route : Route C q β G F P l p) (card : (univ \ P).card + l = k)
    (start : I P) (force : FlightDemand C q β G F k m I)
    (u : ℤ) (hv : 0 ≤ v) (parity : Bool) :
    ∃ a b : ℕ, a ≤ l ∧ b ≤ l ∧
      q+l+11*a ≤ (liveSet G P).card ∧ q+l+(q-1)*b ≤ (liveSet G P).card ∧
      β + 8*(l:ℤ) +
        (∑ i ∈ range l, flightNet β u v (m ((univ \ P).card + i)) parity) -
        u*a - v*b ≤ energy G P := by
  induction route with
  | stop _ lo en _ => exact ⟨0,0,by decide,by decide,by simpa,by simpa,by simpa⟩
  | @step F P l x p hx least next ih =>
    obtain ⟨high,post⟩ := force P l x p next card start hx least
    obtain ⟨a,b,ha,hb,ca,cb,pay⟩ := excess_step h4 sz fl hx high
    obtain ⟨A,B,hA,hB,cA,cB,tail⟩ := ih (by rw [erase_card hx.mem]; omega) post force
    refine ⟨a+A,b+B,by omega,by omega,by omega,?_,?_⟩
    · rw [Nat.mul_add]
      omega
    · obtain ⟨i,hi⟩ := energy_even G P
      obtain ⟨j,hj⟩ := energy_even G (P.erase x)
      rw [hi,hj] at pay
      have price := flight_price (parity := parity) (u := u) ha hb hv pay
      rw [erase_card hx.mem] at tail
      rw [sum_range_succ']
      simp only [Nat.add_zero]
      simp only [Nat.add_assoc, Nat.add_comm 1] at tail
      push_cast
      linarith only [price,hi,hj,tail]

private theorem Route.flight_suffix (hq : 2 ≤ q) (h4 : G.CliqueFree 4)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (route : Route C q β G F P l p) (card : (univ \ P).card + l = k)
    (erased : univ \ P ⊆ liveSet G univ)
    (start : I P) (force : FlightDemand C q β G F k m I)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (parity : Bool) :
    flightCost q β (supportSize G - (univ \ P).card) l
      (fun i => m ((univ \ P).card+i)) u v parity ≤ energy G P - β - 8*(l:ℤ) := by
  obtain ⟨a,b,la,lb,ca,cb,total⟩ := route.flight_net h4 sz fl card start force u hv parity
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
  unfold flightNet at total
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum] at total
  unfold flightCost
  dsimp only
  linarith only [total, mul_le_mul_of_nonneg_left ha hu, mul_le_mul_of_nonneg_left hb hv]

/-- Price the complete route, using a schedule that may depend on its
terminal remainder. The case of zero nonterminal steps is included. -/
theorem Along.cost (hq : 2 ≤ q) (h4 : G.CliqueFree 4)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (route : Route C q β G F univ k p)
    (sch : Along C q β G F k (fun P x => m (univ \ P).card ≤ extraAt G P x))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (parity : Bool) :
    flightCost q β (supportSize G) k m u v parity ≤ exc (J G) - β - 8*(k:ℤ) := by
  obtain ⟨I,root,force⟩ := sch
  simpa [energy_root] using route.flight_suffix (m := m) hq h4 sz fl
    (by simp) (by simp) root force hu hv parity

/-- Each suffix may independently choose its two prices and whether to
use parity. This converts a proved schedule into the next forecast. -/
theorem Along.forecast (hq : 2 ≤ q) (h4 : G.CliqueFree 4)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (sch : Along C q β G F k (fun P x => m (univ \ P).card ≤ extraAt G P x))
    (bounds : ∀ i, i < k → ∃ (u v : ℤ) (parity : Bool), 0 ≤ u ∧ 0 ≤ v ∧
      f i ≤ flightCost q β (supportSize G - i) (k-i) (fun j => m (i+j)) u v parity) :
    Along C q β G F k (fun P _ =>
      f (univ \ P).card ≤ energy G P - β - 8*((k - (univ \ P).card : ℕ):ℤ)) := by
  obtain ⟨I,root,force⟩ := sch
  refine ⟨fun P => I P ∧ univ \ P ⊆ liveSet G univ,⟨root,by simp⟩,?_⟩
  intro P l x p next card st hx least
  obtain ⟨u,v,parity,hu,hv,bound⟩ := bounds (univ \ P).card (by omega)
  dsimp only
  rw [show k - (univ \ P).card = l+1 by omega] at bound ⊢
  have route := Route.step hx least next
  refine ⟨bound.trans (route.flight_suffix (m := m) hq h4 sz fl card st.2 st.1
    force hu hv parity), (force P l x p next card st.1 hx least).2,?_⟩
  intro y hy
  by_cases eq : y = x
  · subst y
    exact liveSet_subset (subset_univ P) (mem_filter.mpr ⟨hx.mem,hx⟩)
  exact st.2 (mem_sdiff.mpr ⟨mem_univ _,fun h =>
    (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨eq,h⟩)⟩)

#print axioms flightCost_false
#print axioms Along.cost
#print axioms Along.forecast
end
end Erdos151.Adaptive
