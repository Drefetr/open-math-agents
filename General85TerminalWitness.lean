import GeneralLower

/-! The low-energy 27-vertex live remainder is rigid. -/

namespace Erdos151.GeneralLower.PaidDeletion

open Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical

/-- The terminal-base obstruction is an induced marked witness on the
live set. An extra live vertex or an extra marked edge already gives
one of the two stronger base budgets. -/
theorem terminal_base_rigidity {n : Nat} {G : SimpleGraph (Fin n)}
    {P : Finset (Fin n)} {x : Fin n} (facts : Facts G (defaultParams n))
    (hx : Live G P x) :
    28 ≤ (liveSet G P).card ∨ 20 ≤ energy G P ∨
      (let Q := restrict (markedGraph G) (liveSet G P)
       Witness G Q ∧ order Q = 27 ∧ exc Q = 18 ∧
         ∀ R, Witness G R → (∀ y ∈ R.support, y ∈ P) → R = Q) := by
  by_cases hc : 28 ≤ (liveSet G P).card
  · exact Or.inl hc
  by_cases he : 20 ≤ energy G P
  · exact Or.inr (Or.inl he)
  let Q := restrict (markedGraph G) (liveSet G P)
  have qorder : order Q = (liveSet G P).card := by
    exact support_card_live
  have qenergy : exc Q = energy G P := rfl
  have isolate (R : SimpleGraph (Fin n)) (w : Witness G R)
      (inside : ∀ y ∈ R.support, y ∈ P) :
      R = Q ∧ order R = 27 ∧ exc R = 18 := by
    have sub : R ≤ Q := by
      intro u v e
      exact ⟨w.1 e, Finset.mem_filter.mpr ⟨inside _ ⟨v,e⟩, R,w,inside,⟨v,e⟩⟩,
        Finset.mem_filter.mpr ⟨inside _ ⟨u,e.symm⟩, R,w,inside,⟨u,e.symm⟩⟩⟩
    have count : order R ≤ (liveSet G P).card := by
      unfold order gcount graphSupport
      apply Finset.card_le_card
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have h : y ∈ R.support := hy
      exact Finset.mem_filter.mpr ⟨inside y h, R,w,inside,h⟩
    have lo : 27 ≤ order R := facts.floor R w
    have rorder : order R = 27 := by omega
    have lower : 18 ≤ exc R := facts.individual R w
    have upper := energy_contains facts.free w inside
    have evenR := even_exc R
    have evenQ := even_exc Q
    have rexc : exc R = 18 := by omega
    have eqexc : exc R = exc Q := by omega
    have eqord : order R = order Q := by omega
    have eqedges : R.edgeFinset.card = Q.edgeFinset.card := by
      unfold exc at eqexc
      rw [eqord, twice_eq_edges, twice_eq_edges] at eqexc
      unfold GeneralAllowance.graphEdgeCount at eqexc
      omega
    refine ⟨le_antisymm sub ?_, rorder, rexc⟩
    apply SimpleGraph.edgeFinset_subset_edgeFinset.mp
    rw [Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono sub) (by omega : _ ≤ _)]
  obtain ⟨R,w,inside,_⟩ := hx
  obtain ⟨eq,ord,excess⟩ := isolate R w inside
  right
  right
  change Witness G Q ∧ order Q = 27 ∧ exc Q = 18 ∧ _
  exact ⟨eq ▸ w, eq ▸ ord, eq ▸ excess, fun S ws hs => (isolate S ws hs).1⟩


/-- The stronger terminal denominator or charge can come from the
whole live graph, even if a particular witness has the old floors. -/
theorem terminal_base_slack {n : Nat} {G : SimpleGraph (Fin n)}
    {P : Finset (Fin n)} {x : Fin n} (facts : Facts G (defaultParams n))
    (hx : Live G P x)
    (least : ∀ y ∈ liveSet G P, slackAt G P x ≤ slackAt G P y) :
    (28 ≤ (liveSet G P).card ∧
      slackAt G P x ≤ (liveDebt G P - 18) / 28) ∨
    (20 ≤ energy G P ∧ slackAt G P x ≤ (liveDebt G P - 20) / 27) ∨
    (let Q := restrict (markedGraph G) (liveSet G P)
     Witness G Q ∧ order Q = 27 ∧ exc Q = 18) := by
  let s := slackAt G P x
  have s0 : 0 ≤ s := slack_nonneg facts.free facts.safeCap x
  have avg : ((liveSet G P).card : Int)*s ≤ liveDebt G P-energy G P := by
    have sum : (∑ _ ∈ liveSet G P, s) ≤
        ∑ y ∈ liveSet G P, slackAt G P y :=
      Finset.sum_le_sum fun y hy => least y hy
    simpa [slack_sum, nsmul_eq_mul] using sum
  have rigid := terminal_base_rigidity facts hx
  obtain ⟨R,w,inside,_⟩ := hx
  have size : order R ≤ (liveSet G P).card := by
    unfold order gcount graphSupport
    apply Finset.card_le_card
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have h : y ∈ R.support := hy
    exact Finset.mem_filter.mpr ⟨inside y h,R,w,inside,h⟩
  have card27 : 27 ≤ (liveSet G P).card := (facts.floor R w).trans size
  have e18 : 18 ≤ energy G P := (facts.individual R w).trans (energy_contains facts.free w inside)
  have pick (m b : Int) (pos : 0 < m) (card : m ≤ (liveSet G P).card)
      (lower : b ≤ energy G P) : s ≤ (liveDebt G P-b)/m := by
    apply (Int.le_ediv_iff_mul_le pos).mpr
    rw [Int.mul_comm]
    have scaled := Int.mul_le_mul_of_nonneg_right card s0
    omega
  rcases rigid with h | h | ⟨wq,oq,eq,_⟩
  · exact Or.inl ⟨h, pick 28 18 (by decide) (by exact_mod_cast h) e18⟩
  · exact Or.inr (Or.inl ⟨h, pick 27 20 (by decide) (by exact_mod_cast card27) h⟩)
  · exact Or.inr (Or.inr ⟨wq,oq,eq⟩)

end Erdos151.GeneralLower.PaidDeletion
