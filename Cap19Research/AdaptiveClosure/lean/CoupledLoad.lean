import RouteMean
import BareLoad
import CompareInfra

/-!
Two potentials for a route. The marked degree into the remaining part
of the initial active set controls the current live marked degree, even
when some vertices are still present but no longer live.
-/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
open private erase_card from Prefix19
noncomputable section

variable {n C q k l : ℕ} {β p d : ℤ} {G : SimpleGraph (Fin n)}
  {F P : Finset (Fin n)} {x : Fin n} {R m : ℕ → ℤ} {I : Finset (Fin n) → Prop}

def excessPotential (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) : ℤ :=
  2*loadOn G P (P ∩ activeSet G) - residual G P - 2*mass (bare G) (P ∩ activeSet G)

theorem excessPotential_drop (hx : Live G P x) :
    excessPotential G P - excessPotential G (P.erase x) =
      2*into (markedGraph G) (P ∩ activeSet G) x := by
  have live : x ∈ liveSet G P := mem_filter.mpr ⟨hx.mem,hx⟩
  have mem := live_in_active live
  have erase (H : SimpleGraph (Fin n)) :
      into H ((P ∩ activeSet G).erase x) x = into H (P ∩ activeSet G) x := by
    simpa [into,incidence] using sum_erase_add (P ∩ activeSet G) (incidence H x) mem
  have drop := (pay_step hx).2.2
  have := mass_erase (bare G) mem
  unfold excessPotential
  rw [show P.erase x ∩ activeSet G = (P ∩ activeSet G).erase x by ext; simp,
    load_erase G inter_subset_left mem]
  unfold weighted
  rw [erase,erase]
  unfold payAt creditAt at drop
  omega

theorem excessPotential_step (hx : Live G P x) :
    16 + 2*extraAt G P x + excessPotential G (P.erase x) ≤ excessPotential G P := by
  have := into_mono (markedGraph G) (live_in_active (G := G) (P := P)) x
  have := excessPotential_drop hx
  unfold extraAt
  omega

variable {cost : ℕ → ℤ} {phi : Finset (Fin n) → ℤ}

/-- Sum a lower bound for each potential drop, allowing a different
charge at the stopping step. The terminal set stays fixed throughout. -/
private theorem Route.drop_suffix (route : Route C q β G F P l p)
    (card : (univ \ P).card + l = k) (start : I P)
    (force : ∀ P l x p, Route C q β G F (P.erase x) l p → (univ \ P).card + (l+1) = k →
      I P → Live G P x →
      (∀ y ∈ liveSet G P, adaptiveScore C G P x ≤ adaptiveScore C G P y) →
      cost (univ \ P).card + phi (P.erase x) ≤ phi P ∧ I (P.erase x))
    (last : ∀ P x, F = P.erase x → Live G P x → q ≤ (liveSet G P).card →
      β ≤ energy G P → StopRule C β G P x → d + phi (P.erase x) ≤ phi P) :
    (∑ i ∈ range l, cost ((univ \ P).card + i)) + d + phi F ≤ phi P := by
  induction route with
  | @stop P x hx lo en rule => simpa using last P x rfl hx lo en rule
  | @step F P l x p hx least next ih =>
    obtain ⟨drop,post⟩ := force P l x p next card start hx least
    have tail := ih (by rw [erase_card hx.mem]; omega) post force last
    rw [erase_card hx.mem] at tail
    rw [sum_range_succ']
    simp only [Nat.add_zero]
    simp only [Nat.add_assoc, Nat.add_comm 1] at tail
    omega

theorem Along.drop_sum
    (price : Along C q β G F k
      (fun P x => cost (univ \ P).card + phi (P.erase x) ≤ phi P))
    (route : Route C q β G F univ k p)
    (last : ∀ P x, F = P.erase x → Live G P x → q ≤ (liveSet G P).card →
      β ≤ energy G P → StopRule C β G P x → d + phi (P.erase x) ≤ phi P) :
    (∑ i ∈ range k, cost i) + d + phi F ≤ phi univ := by
  obtain ⟨I,root,force⟩ := price
  simpa using route.drop_suffix (cost := cost) (by simp) root force last

/-- Terminal payment plus four times the selected excess covers the bare
degree of any live vertex. This also holds for the second stopping rule
without spending any terminal energy surplus. -/
theorem StopRule.coupled_peak (rule : StopRule C β G P x)
    (h4 : G.CliqueFree 4) (hx : Live G P x)
    (peak : ∃ y ∈ liveSet G P, d ≤ into (bare G) P y) :
    16 + 4*d ≤ payAt G P x + 4*extraAt G P x := by
  obtain ⟨y,hy,hb⟩ := peak
  have wy := live_weight_nonneg h4 hy
  have wx := live_weight_nonneg h4 (mem_filter.mpr ⟨hx.mem,hx⟩ : x ∈ liveSet G P)
  unfold payAt extraAt
  rcases rule with first | ⟨_,second⟩
  · have := first y hy
    unfold payAt at this
    omega
  · have := second y hy
    unfold adaptiveScore gapAt shortfall deficit extraAt at this
    omega

/-- A signed score bound at every nonterminal step and a bare peak at
the terminal step constrain the host and terminal loads simultaneously. -/
theorem Route.coupled_load_peak (h4 : G.CliqueFree 4)
    (high : Along C q β G F k (fun P x => adaptiveScore C G P x ≤ -R (univ \ P).card))
    (route : Route C q β G F univ k p)
    (peak : ∀ P x, F = P.erase x → Live G P x → q ≤ (liveSet G P).card →
      ∃ y ∈ liveSet G P, d ≤ into (bare G) P y) :
    (4*(C:ℤ)+16)*k + 48 + 4*d + 2*(∑ i ∈ range k, R i) +
      4*(mass (bare G) (activeSet G) - mass (bare G) (F ∩ activeSet G)) ≤
      4*loadOn G univ (activeSet G) - 4*loadOn G F (F ∩ activeSet G) -
        graphWidth G + residual G F := by
  let cost := fun i => 4*(C:ℤ)+16 + 2*R i
  have price : Along C q β G F k (fun P x =>
      cost (univ \ P).card + meanPotential G (P.erase x) ≤ meanPotential G P) := by
    obtain ⟨I,root,force⟩ := high
    refine ⟨I,root,?_⟩
    intro P l x p next len st hx least
    obtain ⟨hit,post⟩ := force P l x p next len st hx least
    have := meanPotential_score C hx
    exact ⟨by unfold cost; omega,post⟩
  have bill := Along.drop_sum (cost := cost) (phi := meanPotential G)
    (d := 48+4*d) price route (by
      intro P x eq hx lo _ rule
      have := rule.coupled_peak h4 hx (peak P x eq hx lo)
      have := meanPotential_step hx
      omega)
  unfold cost meanPotential at bill
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    univ_inter, residual_root_eq_graphWidth, card_range, mul_comm (k:ℤ)] at bill
  omega

theorem Route.coupled_load (h4 : G.CliqueFree 4)
    (high : Along C q β G F k (fun P x => adaptiveScore C G P x ≤ -R (univ \ P).card))
    (route : Route C q β G F univ k p) :
    (4*(C:ℤ)+16)*k + 48 + 2*(∑ i ∈ range k, R i) +
      4*(mass (bare G) (activeSet G) - mass (bare G) (F ∩ activeSet G)) ≤
      4*loadOn G univ (activeSet G) - 4*loadOn G F (F ∩ activeSet G) -
        graphWidth G + residual G F := by
  simpa using route.coupled_load_peak (d := 0) h4 high (by
    intro P x _ hx _
    exact ⟨x, mem_filter.mpr ⟨hx.mem,hx⟩, into_nonneg _ _ _⟩)

/-- Price selected excess directly. On a walk retaining all initially
inactive vertices, the right-hand side is width drop minus twice the
inactive load removed. -/
theorem Route.coupled_excess (h4 : G.CliqueFree 4)
    (high : Along C q β G F k (fun P x => m (univ \ P).card ≤ extraAt G P x))
    (route : Route C q β G F univ k p) :
    16*((k:ℤ)+1) + 2*(∑ i ∈ range k, m i) +
      2*(mass (bare G) (activeSet G) - mass (bare G) (F ∩ activeSet G)) ≤
      2*loadOn G univ (activeSet G) - 2*loadOn G F (F ∩ activeSet G) -
        graphWidth G + residual G F := by
  let cost := fun i => 16 + 2*m i
  have price : Along C q β G F k (fun P x =>
      cost (univ \ P).card + excessPotential G (P.erase x) ≤ excessPotential G P) := by
    obtain ⟨I,root,force⟩ := high
    refine ⟨I,root,?_⟩
    intro P l x p next len st hx least
    obtain ⟨hit,post⟩ := force P l x p next len st hx least
    have := excessPotential_step hx
    exact ⟨by unfold cost; omega,post⟩
  have bill := Along.drop_sum (cost := cost) (phi := excessPotential G)
    (d := 16) price route (by
      intro P x _ hx _ _ _
      have live : x ∈ liveSet G P := mem_filter.mpr ⟨hx.mem,hx⟩
      have := live_weight_nonneg h4 live
      have h := excessPotential_step hx
      unfold extraAt at h
      omega)
  unfold cost excessPotential at bill
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    univ_inter, residual_root_eq_graphWidth, card_range] at bill
  omega

#print axioms excessPotential_drop
#print axioms Along.drop_sum
#print axioms Route.coupled_load_peak
#print axioms Route.coupled_load
#print axioms Route.coupled_excess

end
end Erdos151.Adaptive
