import RouteBase
import BudgetTouch
import Capacity
import ReserveSurvivors
import FlightCost

/-! Combine time-dependent and terminal-dependent bounds on the same route.
No data from a different choice of minimisers are used. -/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
open private high_mem erase_card from Prefix19
noncomputable section

variable {n C q k : ℕ} {β U d : ℤ} {G : SimpleGraph (Fin n)}
  {F : Finset (Fin n)} {R m f : ℕ → ℤ}

/-- The same untagged comparison must pay for every prefix. -/
structure Pool (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) (k : ℕ) (U : ℤ) : Prop where
  active : univ \ F ⊆ liveSet G univ
  size : (univ \ F).card = k+1
  load : ∑ x ∈ univ \ F, inactiveAt G x ≤ U

def RouteScore (C q : ℕ) (β : ℤ) (G : SimpleGraph (Fin n)) (F : Finset (Fin n))
    (k : ℕ) (R : ℕ → ℤ) :=
  Along C q β G F k (fun P x => adaptiveScore C G P x ≤ -R (univ \ P).card)

def RouteForecast (C q : ℕ) (β : ℤ) (G : SimpleGraph (Fin n)) (F : Finset (Fin n))
    (k : ℕ) (f : ℕ → ℤ) :=
  Along C q β G F k (fun P _ =>
    f (univ \ P).card ≤ energy G P - β - 8*((k - (univ \ P).card : ℕ):ℤ))

theorem RouteForecast.zero (C k : ℕ) (F : Finset (Fin n)) (q : ℕ) (hb : 8 ≤ β)
    (h4 : G.CliqueFree 4) (fl : ∀ Q, Witness G Q → β ≤ exc Q) :
    RouteForecast C q β G F k (fun _ => 0) := by
  refine ⟨fun _ => True,trivial,?_⟩
  intro P l x p next card _ hx least
  have := ((Route.step hx least next).paid.trace.floors h4 hb fl).2
  exact ⟨by dsimp; omega,trivial⟩

/-- Every threshold may use a different test. For the budget price the
earlier selections must have started in the same high set. -/
theorem RouteForecast.score (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (hb : 8 ≤ β) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (pool : Pool G F k U)
    (prior : RouteForecast C q β G F k f)
    (down : ∀ i j, i ≤ j → j < k → R j ≤ R i)
    (test : ∀ i, i < k →
      BudgetTrigger C G (liveSet G univ) U (k+1) (exc (J G)-β-8*(k:ℤ)) f i (R i) ∨
      CapacityCut C q β G k i (R i) ∨
      ∃ d, ReservedCut G q k (inactiveAt G) U d ∧ R i ≤ 2*(d-(C:ℤ)+8)) :
    RouteScore C q β G F k R := by
  obtain ⟨I,root,prior⟩ := prior
  let A (P : Finset (Fin n)) := ∀ j, (univ \ P).card ≤ j → j < k →
    univ \ P ⊆ highRows C G (R j)
  refine ⟨fun P => I P ∧ A P,⟨root,by unfold A; simp⟩,?_⟩
  intro P l x p next card st hx least
  have r := Route.step hx least next
  obtain ⟨remain,post⟩ := prior P l x p next card st.1 hx least
  have lt : (univ \ P).card < k := by omega
  have hit : adaptiveScore C G P x ≤ -R (univ \ P).card := by
    rcases test _ lt with touch | capacity | ⟨d,price,small⟩
    · exact BudgetTrigger.high h4 cap hx least (st.2 _ le_rfl lt)
        r.erased pool.active pool.size pool.load touch (by rw [energy_root]; omega)
    · exact capacity.score h4 hb fl r.paid.trace card (r.erased.trans pool.active) least
    · exact (price.score pool.active pool.size pool.load r.survive
        (r.outside pool.active) h4 least).trans (neg_le_neg small)
  refine ⟨hit,post,?_⟩
  intro j le hj y hy
  rw [erase_card hx.mem] at le
  have inc : (univ \ P).card ≤ j := by omega
  by_cases eq : y = x
  · subst y
    exact high_mem hx (hit.trans (neg_le_neg (down _ _ inc hj)))
  exact st.2 j inc hj (mem_sdiff.mpr ⟨mem_univ _,fun h =>
    (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨eq,h⟩)⟩)

theorem RouteScore.excess (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (scores : RouteScore C q β G F k R)
    (floor : ∀ i, i < k → RowFloor C G (R i) (m i)) :
    Along C q β G F k (fun P x => m (univ \ P).card ≤ extraAt G P x) := by
  obtain ⟨I,root,price⟩ := scores
  refine ⟨I,root,?_⟩
  intro P l x p next card st hx least
  obtain ⟨hit,post⟩ := price P l x p next card st hx least
  refine ⟨?_,post⟩
  have old := high_mem hx hit
  obtain ⟨ep,lim⟩ := deficit_bounds h4 cap (mem_filter.mpr ⟨hx.mem,hx⟩ : x ∈ liveSet G P)
  unfold adaptiveScore gapAt shortfall at hit
  rcases floor (univ \ P).card (by omega) with h | h | h
  · omega
  · omega
  · have := h x old
    have := into_mono (bare G) (subset_univ P) x
    unfold deficit at hit
    omega

#print axioms RouteForecast.zero
#print axioms RouteForecast.score
#print axioms RouteScore.excess
end
end Erdos151.Adaptive
