import Order67ThirteenHighElevenLowWordChecker

/-! Read constructive row witnesses and per-root payment bounds from a checked certificate. -/
namespace Erdos151.Order67.RankElevenLowWord
open RankTwelveWord

theorem covered_row {c : Certificate} {s i n : ℕ}
    (hc : rowsCover c s = true) (hInd : independent c.graph s = true)
    (hi : i < 13) (hNine : c.nines.testBit i = true)
    (hn : n = 9 ∨ n = 10 ∨ n = 11) (hAllowed : rowAllowed c s i n = true) :
    ∃ p ∈ c.rows i, p.support = s ∧ p.order = n := by
  by_contra hNone
  have hFail : (c.rows i).any (fun p => p.support == s && p.order == n) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨p,hp,he⟩ := List.any_eq_true.mp h
    exact hNone ⟨p,hp,by simpa using he⟩
  have hnMem : n ∈ ([9,10,11] : List ℕ) := by rcases hn with rfl|rfl|rfl <;> decide
  have hWitness := anyBelow_of_mem (p := fun j => c.nines.testBit j && [9,10,11].any
    (fun t => rowAllowed c s j t && !(c.rows j).any (fun p => p.support == s && p.order == t)))
    hi (Bool.and_eq_true_iff.mpr ⟨hNine,List.any_eq_true.mpr ⟨n,hnMem,by simp [hAllowed,hFail]⟩⟩)
  unfold rowsCover at hc
  rw [hInd,hWitness] at hc
  contradiction

theorem covered_cost_valid {c : Certificate} {i : ℕ} {p : RowCost}
    (hOK : weightsOK c = true) (hi : i < 13) (hNine : c.nines.testBit i = true)
    (hp : p ∈ c.rows i) : costValid c i p = true := by
  have h := List.all_eq_true.mp hOK i (List.mem_range.mpr hi)
  simp only [hNine,Bool.not_true,Bool.false_or] at h
  exact List.all_eq_true.mp h p hp

private theorem fold_le {α : Type} (f : ℕ → α → ℕ) (hg : ∀ k y, k ≤ f k y)
    (l : List α) (k : ℕ) : k ≤ l.foldl f k := by
  induction l generalizing k with
  | nil => exact Nat.le_refl _
  | cons x l ih => exact (hg k x).trans (ih (f k x))

private theorem fold_hit {α : Type} (f : ℕ → α → ℕ) (hg : ∀ k y, k ≤ f k y)
    {l : List α} {x : α} (hx : x ∈ l) (k a : ℕ) (h : ∀ t, a ≤ f t x) :
    a ≤ l.foldl f k := by
  induction l generalizing k with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with rfl | hl
    · exact (h k).trans (fold_le f hg l (f k x))
    · exact ih hl (f k y)

theorem row_payment {c : Certificate} {i m : ℕ} {p : RowCost} (hp : p ∈ c.rows i)
    (hi : m.testBit i = true) (hDis : p.support &&& m = 0) :
    p.beta ≤ pay c i m + (p.costs.map (fun t => if m.testBit t.1 then t.2 else 0)).sum := by
  let step (k : ℕ) (q : RowCost) := if q.support &&& m = 0 then
    max k (q.beta - (q.costs.map (fun t => if m.testBit t.1 then t.2 else 0)).sum) else k
  have hg (k : ℕ) (q : RowCost) : k ≤ step k q := by
    unfold step
    split
    · exact le_max_left _ _
    · exact Nat.le_refl _
  have hh := fold_hit step hg hp 0
    (p.beta - (p.costs.map (fun t => if m.testBit t.1 then t.2 else 0)).sum)
    (by intro k; unfold step; rw [if_pos hDis]; exact le_max_right _ _)
  unfold pay
  simp only [hi,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  change p.beta ≤ (c.rows i).foldl step 0 + _
  omega

#print axioms covered_row
#print axioms covered_cost_valid
#print axioms row_payment
end Erdos151.Order67.RankElevenLowWord
