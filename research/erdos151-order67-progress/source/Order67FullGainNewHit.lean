import Order67OrdinaryEnlargement

/-! Full-gain ordinary chains retain their history of lost-low contacts. -/
namespace Erdos151.Order67
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

open Classical in
theorem ordinary_enlargement_full_high_gain_new_has_lost_low
    {I J H : Finset V} {m : ℕ}
    (h : OrdinaryEnlargementChain G I J m)
    (hGain : (J ∩ H).card = (I ∩ H).card + 2 * m) :
    ∀ x ∈ J \ I, ∃ a ∈ I \ J, a ∉ H ∧ G.Adj x a := by
  induction h with
  | refl I => simp
  | @step I T J m step rest ih =>
    have hChain := (OrdinaryEnlargementChain.step step rest).toEnlargementChain
    have hKeep := (enlargement_chain_of_full_high_gain (H := H) hChain hGain).1
    have hNoLost : ((I ∩ H) \ J).card = 0 := by
      rw [sdiff_eq_empty_iff_subset.mpr hKeep,card_empty]
    obtain ⟨hLost,hNew,hNewFinal,hLostFinal,hTail⟩ :=
      enlargement_step_of_saturated_high_gain (H := H) step.size step.lost rest.toEnlargementChain (by omega)
    have hKeepT : T ∩ H ⊆ J := by
      intro a ha
      by_cases haI : a ∈ I
      · exact hKeep (mem_inter.mpr ⟨haI,(mem_inter.mp ha).2⟩)
      · exact (mem_sdiff.mp (mem_inter.mp (hNewFinal (mem_sdiff.mpr ⟨(mem_inter.mp ha).1,haI⟩))).1).1
    have hNoLostT : ((T ∩ H) \ J).card = 0 := by
      rw [sdiff_eq_empty_iff_subset.mpr hKeepT,card_empty]
    have hTailGain : (J ∩ H).card = (T ∩ H).card + 2 * m := by omega
    intro x hx
    obtain ⟨hxJ,hxI⟩ := mem_sdiff.mp hx
    by_cases hxT : x ∈ T
    · have hxNew : x ∈ T \ I := mem_sdiff.mpr ⟨hxT,hxI⟩
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (I \ T).card by omega)
      have haFinal := hLostFinal ha
      have haLow : a ∉ H := fun haH => (mem_sdiff.mp haFinal).2 (hKeep (mem_inter.mpr ⟨(mem_sdiff.mp haFinal).1,haH⟩))
      exact ⟨a,haFinal,haLow,step.replacement_adj a ha x hxNew⟩
    · obtain ⟨a,ha,haLow,hxa⟩ := ih hTailGain x (mem_sdiff.mpr ⟨hxJ,hxT⟩)
      obtain ⟨haT,haJ⟩ := mem_sdiff.mp ha
      have haI : a ∈ I := by
        by_contra hn
        have hh := hNewFinal (mem_sdiff.mpr ⟨haT,hn⟩)
        exact haJ (mem_sdiff.mp (mem_inter.mp hh).1).1
      exact ⟨a,mem_sdiff.mpr ⟨haI,haJ⟩,haLow,hxa⟩

#print axioms ordinary_enlargement_full_high_gain_new_has_lost_low
end Erdos151.Order67
