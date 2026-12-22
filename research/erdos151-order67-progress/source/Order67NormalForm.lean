import Order67LinkTrimming

/-!
# The bare-maximal, triangle-minimal normal form

`Order67LinkTrimming.exists_bare_maximal_counterexample` selects a counterexample
retaining every bare edge of a starting graph, maximizing bare pairs and then
minimizing triangles.  This module records the extra consequences of that
selection which the thirteen-high frontier uses:

* diameter at most two;
* purity at bare degree nine (the `k = 14` small-link threshold);
* the absence of an admissible partial edge colouring;
* a common bare low neighbour for two nonadjacent pure highs without a common
  high neighbour.

The final wrapper turns these facts into a strengthened high-count reduction.
-/

namespace Erdos151.Order67

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- A graph has diameter at most two when every nonadjacent distinct pair has a
common neighbour. -/
def DiameterTwo (G : SimpleGraph (Fin n)) : Prop :=
  ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ w, G.Adj a w ∧ G.Adj b w

/-- A vertex is pure when every incident edge is ambient-bare. -/
def PureAt (G : SimpleGraph (Fin n)) (u : Fin n) : Prop :=
  ∀ v, G.Adj u v → Bare G u v

/-- No safe fourteen-set forces every ambient degree to be at most thirteen:
the neighbourhood of a vertex is itself a safe set. -/
theorem degree_le_thirteen_of_no_safe_fourteen {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) (hNoSafe : ¬ ∃ S, 14 ≤ S.card ∧ Safe G S) (v : Fin n) :
    G.degree v ≤ 13 := by
  by_contra! hLarge
  refine hNoSafe ⟨G.neighborFinset v, ?_,
    Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v⟩
  rw [G.card_neighborFinset_eq_degree]
  omega

/-- The full normal form at the safe-fourteen threshold. -/
theorem exists_bare_maximal_counterexample_normal_form (hG : G.CliqueFree 4)
    (hNoSafe : ¬ ∃ S, 14 ≤ S.card ∧ Safe G S) :
    ∃ F : SimpleGraph (Fin n), F.CliqueFree 4 ∧
      (¬ ∃ S, 14 ≤ S.card ∧ Safe F S) ∧
      (∀ v, F.degree v ≤ 13) ∧
      (∀ a b, Bare G a b → Bare F a b) ∧
      highCount G ≤ highCount F ∧
      DiameterTwo F ∧
      (∀ u, 9 ≤ bareDegree F u → PureAt F u) ∧
      (∀ sign : Fin n → Fin n → Option Bool, (∀ a b, sign a b = sign b a) →
        (∀ a b, Bare F a b → sign a b ≠ some false) →
        (∀ a b c, F.Adj a b → F.Adj a c → F.Adj b c →
          (triangleHasColor sign false a b c ↔ triangleHasColor sign true a b c)) →
        ¬ ∃ a b c, F.Adj a b ∧ F.Adj a c ∧ F.Adj b c ∧ sign a b = some false) := by
  classical
  obtain ⟨F, hF, hNoF, hInc, hDiam, hOpt⟩ :=
    exists_bare_maximal_counterexample (k := 14) hG hNoSafe
  have hOptimal : ∀ J : SimpleGraph (Fin n), J.CliqueFree 4 →
      (¬ ∃ S, 14 ≤ S.card ∧ Safe J S) → (∀ a b, Bare F a b → Bare J a b) →
      (F.cliqueFinset 3).card ≤ (J.cliqueFinset 3).card :=
    fun J hJ hNoJ hFJ => (hOpt J hJ hNoJ hFJ).2
  have hDegree (u : Fin n) (hu : 9 ≤ bareDegree F u) : F.degree u ≤ bareDegree F u + 4 := by
    have := degree_le_thirteen_of_no_safe_fourteen hF hNoF u
    omega
  refine ⟨F, hF, hNoF, degree_le_thirteen_of_no_safe_fourteen hF hNoF, hInc,
    highCount_le_of_bare_inclusion hInc, hDiam, ?_, ?_⟩
  · intro u hu
    exact bare_of_bare_maximal_small_link hF hOptimal hNoF (hDegree u hu)
  · intro sign hSymm hBare hMixed
    exact no_partial_edge_coloring_of_bare_maximal hF hOptimal hNoF sign hSymm hBare hMixed

/-- Two nonadjacent pure highs with no common high neighbour share a common
bare-low neighbour. -/
theorem common_bare_low_of_nonadjacent_pure_highs {G : SimpleGraph (Fin n)}
    (hDiam : DiameterTwo G) (hPure : ∀ u, 9 ≤ bareDegree G u → PureAt G u)
    {u v : Fin n} (hu : 9 ≤ bareDegree G u) (hv : 9 ≤ bareDegree G v)
    (hne : u ≠ v) (hnonadj : ¬ G.Adj u v)
    (hNoCommonHigh : ¬ ∃ w, 6 ≤ bareDegree G w ∧ G.Adj u w ∧ G.Adj v w) :
    ∃ w, G.Adj u w ∧ G.Adj v w ∧ Bare G u w ∧ Bare G v w ∧ bareDegree G w ≤ 5 := by
  obtain ⟨w, huw, hvw⟩ := hDiam u v hne hnonadj
  have hwLow : bareDegree G w ≤ 5 := by
    by_contra! hLarge
    exact hNoCommonHigh ⟨w, by omega, huw, hvw⟩
  exact ⟨w, huw, hvw, hPure u hu w huw, hPure v hv w hvw, hwLow⟩

open Classical in
/-- A high-count reduction in which the high obligation receives the full normal
form data.  The `low` obligation is unchanged; the `high` obligation only has to
handle counterexamples already in normal form. -/
theorem transversal_le_53_of_normal_form_high_cases
    (cutoff : ℕ)
    (low : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → highCount G ≤ cutoff →
      ∃ S, 14 ≤ S.card ∧ Safe G S)
    (high : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
      (¬ ∃ S, 14 ≤ S.card ∧ Safe G S) → cutoff + 1 ≤ highCount G →
      (∀ v, G.degree v ≤ 13) → DiameterTwo G →
      (∀ u, 9 ≤ bareDegree G u → PureAt G u) →
      (∀ sign : Fin 67 → Fin 67 → Option Bool, (∀ a b, sign a b = sign b a) →
        (∀ a b, Bare G a b → sign a b ≠ some false) →
        (∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
          (triangleHasColor sign false a b c ↔ triangleHasColor sign true a b c)) →
        ¬ ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ sign a b = some false) →
      ∃ S, 14 ≤ S.card ∧ Safe G S)
    (G : SimpleGraph (Fin 67)) (hG : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ 53 := by
  refine transversal_le_53_of_high_count_cases cutoff low ?_ G hG
  intro F hF hHigh hDegree
  by_cases hSafe : ∃ S, 14 ≤ S.card ∧ Safe F S
  · exact hSafe
  obtain ⟨N, hNF, hNoN, hDegreeN, hInc, hCount, hDiam, hPure, hNoColor⟩ :=
    exists_bare_maximal_counterexample_normal_form hF hSafe
  have hHighN : cutoff + 1 ≤ highCount N := hHigh.trans hCount
  exact False.elim (hNoN (high N hNF hNoN hHighN hDegreeN hDiam hPure hNoColor))

/-- Specialisation of the normal-form reduction to the `highCount ≤ 12` cutoff. -/
theorem transversal_le_53_of_normal_form_at_most_twelve
    (low : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 → highCount G ≤ 12 →
      ∃ S, 14 ≤ S.card ∧ Safe G S)
    (high : ∀ G : SimpleGraph (Fin 67), G.CliqueFree 4 →
      (¬ ∃ S, 14 ≤ S.card ∧ Safe G S) → 13 ≤ highCount G →
      (∀ v, G.degree v ≤ 13) → DiameterTwo G →
      (∀ u, 9 ≤ bareDegree G u → PureAt G u) →
      (∀ sign : Fin 67 → Fin 67 → Option Bool, (∀ a b, sign a b = sign b a) →
        (∀ a b, Bare G a b → sign a b ≠ some false) →
        (∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
          (triangleHasColor sign false a b c ↔ triangleHasColor sign true a b c)) →
        ¬ ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ sign a b = some false) →
      ∃ S, 14 ≤ S.card ∧ Safe G S)
    (G : SimpleGraph (Fin 67)) (hG : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ 53 :=
  transversal_le_53_of_normal_form_high_cases 12 low high G hG

end Erdos151.Order67
