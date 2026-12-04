import Order67ElevenAnchorReplayLocal

/-! Decidable finite-coordinate version of one local witness test. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

/-- Numeric witness tests for every residual selection. All quantified coordinates range over finite numeric types. -/
def ElevenReplayNumericLocal {z n : Nat} (rows : Fin z → Nat)
    (anchor : Fin 11 → Nat) (k : Fin 11) (privateMask : Fin n → Nat) : Prop :=
  ∀ d : Fin (2 ^ z),
    let D := maskFinset (n := z) d.val
    (∀ i ∈ D, ∀ j ∈ D, ∀ l ∈ D, ¬
      ((rows i).testBit j.val = true ∧ (rows i).testBit l.val = true ∧
       (rows j).testBit l.val = true)) →
    (∀ i ∈ D, ∀ j ∈ D, (rows i).testBit j.val = true →
      (∃ r : Fin z, (rows r).testBit i.val = true ∧ (rows r).testBit j.val = true) ∨
      (∃ b : Fin 11, (anchor b).testBit i.val = true ∧ (anchor b).testBit j.val = true) ∨
      (∃ t : Fin n, (privateMask t).testBit i.val = true ∧ (privateMask t).testBit j.val = true)) →
    (∀ b : Fin 11, b ≠ k → ∀ i ∈ D, ∀ j ∈ D, (rows i).testBit j.val = true → ¬
      ((anchor b).testBit i.val = true ∧ (anchor b).testBit j.val = true)) →
    D.card + ((univ : Finset (Fin n)).filter fun t =>
      ∀ i ∈ D, (privateMask t).testBit i.val = false).card ≤ 3

open Classical in
/-- A physical local condition implies the finite bit-test version whenever
the supplied residual rows encode the labeled graph. -/
theorem eleven_replay_local_implies_numeric
    {z n : Nat} (B : SimpleGraph (Fin z)) (rows : Fin z → Nat)
    (anchor : Fin 11 → Nat) (k : Fin 11) (privateMask : Fin n → Nat)
    (hRows : ∀ i j, (rows i).testBit j.val = true ↔ B.Adj i j)
    (hLocal : ElevenReplayLocalCondition B anchor k privateMask) :
    ElevenReplayNumericLocal rows anchor k privateMask := by
  intro d
  dsimp only
  intro hTri hWitness hBlocked
  let D : Finset (Fin z) := maskFinset d.val
  apply hLocal D
  · intro S hS hCl
    obtain ⟨i,j,l,hij,hil,hjl,rfl⟩ := is3Clique_iff.mp hCl
    have hi : i ∈ D := hS (by simp)
    have hj : j ∈ D := hS (by simp)
    have hl : l ∈ D := hS (by simp)
    exact hTri i hi j hj l hl
      ⟨(hRows i j).mpr hij, (hRows i l).mpr hil, (hRows j l).mpr hjl⟩
  · intro i hi j hj hij
    rcases hWitness i hi j hj ((hRows i j).mpr hij) with h | h | h
    · obtain ⟨r, hri, hrj⟩ := h
      exact Or.inl ⟨r, (eleven_residual_row_bit B r i).mpr ((hRows r i).mp hri),
        (eleven_residual_row_bit B r j).mpr ((hRows r j).mp hrj)⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro b hbk i hi j hj hij
    exact hBlocked b hbk i hi j hj ((hRows i j).mpr hij)

end Erdos151.Order67
