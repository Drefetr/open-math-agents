import Order67ThirteenHighTwelveTwoCoreRowCoverage

/-! A finite catalogue of two-core row multiplicities, before grade reductions. -/
namespace Erdos151.Order67.MaximumCutTerra

def TwoCoreCodeValid (d e b c : Nat) : Prop :=
  d ≤ 1 ∧ e ≤ 2 ∧ e+b+c ≤ 11 ∧ (d = 0 ∨ e = 0) ∧
  4 ≤ b+c ∧ e + (2-(e+b)) + (2-(e+c)) ≤ 2 ∧
  (5 ≤ d+e+b ∨ 5 ≤ d+e+c)

instance (d e b c : Nat) : Decidable (TwoCoreCodeValid d e b c) := by
  unfold TwoCoreCodeValid
  infer_instance

def twoCoreCodes : List (Nat × Nat × Nat × Nat) :=
  (List.range 2).flatMap fun d =>
    (List.range 3).flatMap fun e =>
      (List.range 12).flatMap fun b =>
        ((List.range 12).filter fun c => decide (TwoCoreCodeValid d e b c)).map fun c => (d,e,b,c)

theorem two_core_code_mem_of_valid (d e b c : Nat)
    (h : TwoCoreCodeValid d e b c) : (d,e,b,c) ∈ twoCoreCodes := by
  have hd : d < 2 := by rcases h with ⟨hd,rest⟩; omega
  have he : e < 3 := by rcases h with ⟨_,he,rest⟩; omega
  have hb : b < 12 := by rcases h with ⟨_,_,hb,rest⟩; omega
  have hc : c < 12 := by rcases h with ⟨_,_,hc,rest⟩; omega
  simp [twoCoreCodes, hd, he, hb, hc, h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem two_core_codes_cardinality : twoCoreCodes.length = 209 := by
  decide

#print axioms two_core_code_mem_of_valid
#print axioms two_core_codes_cardinality
end Erdos151.Order67.MaximumCutTerra
