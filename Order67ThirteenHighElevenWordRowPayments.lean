import Order67ThirteenHighElevenSparseRowCost

/-! Sparse list costs interpreted on the omitted labels of a checked probe. -/
namespace Erdos151.Order67.RankElevenLowWord
open Finset

def outsideLabels (s i : ℕ) : Finset ℕ :=
  (range 13).filter (fun j => j ≠ i ∧ s.testBit j = false)

def distinctCosts (c : Certificate) : Prop :=
  ∀ i < 13, ∀ p ∈ c.rows i, (p.costs.map Prod.fst).Nodup

theorem word_row_payments {c : Certificate} {i s n : ℕ} (hi : i < 13)
    (hNine : c.nines.testBit i = true) (hWeights : weightsOK c = true)
    (hDistinct : distinctCosts c) (hCovered : rowsCover c s = true)
    (hInd : RankTwelveWord.independent c.graph s = true)
    (hn : n = 9 ∨ n = 10 ∨ n = 11) (hRow : rowAllowed c s i n = true) :
    ∃ (p : RowCost), p ∈ c.rows i ∧ p.support = s ∧ p.order = n ∧
      let k := p.costs.foldl (fun t v => max t v.2) 0
      let U := outsideLabels s i
      (∀ j, sparseCost p.costs j ≤ k) ∧
      c.credit i ≤ (Int.ofNat (p.beta * retainedCount c s i n)) -
        (∑ j ∈ U, sparseCost p.costs j * (2-contacts c s j) : ℕ) -
        (k * (4*RankTwelveWord.pop13 s-allowance c s i n) : ℕ) ∧
      ∀ m : ℕ, m.testBit i = true → s &&& m = 0 →
        p.beta ≤ pay c i m + ∑ j ∈ U, sparseCost p.costs j * (if m.testBit j then 1 else 0) := by
  obtain ⟨p,hp,hS,hN⟩ := covered_row hCovered hInd hi hNine hn hRow
  refine ⟨p,hp,hS,hN,?_⟩
  intro k U
  have hv := covered_cost_valid hWeights hi hNine hp
  simp only [costValid,hS,hN,Bool.and_eq_true,decide_eq_true_eq] at hv
  have hEntries : p.costs.all (fun jv => decide (jv.1 < 13 ∧ jv.1 ≠ i) && !s.testBit jv.1) = true := hv.1.2
  have hm (jv : ℕ × ℕ) (hj : jv ∈ p.costs) : jv.1 ∈ U := by
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hEntries jv hj)
    exact mem_filter.mpr ⟨mem_range.mpr (of_decide_eq_true h₁).1,(of_decide_eq_true h₁).2,by simpa using h₂⟩
  refine ⟨sparseCost_bound (hDistinct i hi p hp),?_,?_⟩
  · rw [sparseCost_dot U p.costs _ hm]
    exact hv.1.1
  · intro m hbit hDis
    have h := row_payment hp hbit (hS.symm ▸ hDis)
    rw [sparseCost_dot U p.costs _ hm]
    simpa only [mul_ite,mul_one,mul_zero] using h

#print axioms word_row_payments
end Erdos151.Order67.RankElevenLowWord
