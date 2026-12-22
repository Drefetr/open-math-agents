import Order67Generalisation10ScalarSemantics

/-! The finite scalar step yields the graph order and edge bounds at safe cap thirteen. -/
namespace Erdos151.Order67.Scalar

theorem scalar_through_thirteen {P : Nat → Nat → Nat → Prop}
    (base : Covers (P 0) [0])
    (step : ∀ s prev, Covers (P s) prev → RowInputs (P (s+1)) (s+1) prev) :
    (∀ {n E}, P 13 n E → n≤79) ∧ (∀ {E}, P 13 67 E → 300≤E) := by
  have h1 : Covers (P 1) floors1 := rank_covers (step 0 [0] base) rank_1_verified
  have h2 : Covers (P 2) floors2 := rank_covers (step 1 floors1 h1) rank_2_verified
  have h3 : Covers (P 3) floors3 := rank_covers (step 2 floors2 h2) rank_3_verified
  have h4 : Covers (P 4) floors4 := rank_covers (step 3 floors3 h3) rank_4_verified
  have h5 : Covers (P 5) floors5 := rank_covers (step 4 floors4 h4) rank_5_verified
  have h6 : Covers (P 6) floors6 := rank_covers (step 5 floors5 h5) rank_6_verified
  have h7 : Covers (P 7) floors7 := rank_covers (step 6 floors6 h6) rank_7_verified
  have h8 : Covers (P 8) floors8 := rank_covers (step 7 floors7 h7) rank_8_verified
  have h9 : Covers (P 9) floors9 := rank_covers (step 8 floors8 h8) rank_9_verified
  have h10 : Covers (P 10) floors10 := rank_covers (step 9 floors9 h9) rank_10_verified
  have h11 : Covers (P 11) floors11 := rank_covers (step 10 floors10 h10) rank_11_verified
  have h12 : Covers (P 12) floors12 := rank_covers (step 11 floors11 h11) rank_12_verified
  have h13 : Covers (P 13) floors13 := rank_covers (step 12 floors12 h12) rank_13_verified
  constructor
  · intro n E hp
    obtain ⟨f,hf,_⟩ := h13 hp
    have hlen := final_lookup.2.2
    apply Classical.byContradiction
    intro h
    have hnone := List.getElem?_eq_none (show floors13.length≤n by omega)
    rw [hnone] at hf
    contradiction
  · intro E hp
    obtain ⟨f,hf,hle⟩ := h13 hp
    rw [final_lookup.1] at hf
    exact Option.some.inj hf ▸ hle

#print axioms scalar_through_thirteen
end Erdos151.Order67.Scalar
