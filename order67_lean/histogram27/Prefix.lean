import order67_lean.histogram27.Valid
import order67_lean.histogram27.Cuts
import order67_lean.histogram27.Weaken

/-! Prefix tests with exact multiplicities. Choosing the requested counts
in increasing order realizes the minimum cost. The complementary bound
controls the cost of any Ramsey subset of a selected population. -/

namespace Erdos151.Order67.Weighted27
open Reduction Exterior41

variable {k : V → Nat} {P A : Set67} {s w : Nat}

theorem size_eq (sm : ∀ x, P x → k x ≤ 3) : (hist k P).size = count P := by
  have h := dot_total sm ⟨1,1,1,1⟩
  have g (x : V) : (Row.mk 1 1 1 1).get (k x) = 1 := by simp [Row.get]
  simp only [Row.dot,Nat.mul_one,g,Int.natCast_one,indicator] at h
  exact Int.ofNat_inj.mp h

theorem cost_eq (sm : ∀ x, P x → k x ≤ 3) : ((hist k P).cost : Int) = cost k P := by
  have eq : (hist k P).cost = (hist k P).dot ⟨0,1,2,3⟩ := by
    simp only [Row.cost,Row.dot]
    omega
  rw [eq,dot_total sm]
  apply total_congr
  intro x
  by_cases hx : P x
  · have := sm x hx
    have cases : k x = 0 ∨ k x = 1 ∨ k x = 2 ∨ k x = 3 := by omega
    rcases cases with e|e|e|e <;> simp [keep,Row.get,e]
  · simp [keep,hx]

theorem greedy (p : Row) (n : Nat) (h : n ≤ p.size) :
    ∃ q : Row, q.fits p ∧ q.size = n ∧ q.cost = p.cheap n := by
  refine ⟨⟨n - (n-p.a), (n-p.a) - (n-p.a-p.b), (n-p.a-p.b) - (n-p.a-p.b-p.c),
    n-p.a-p.b-p.c⟩, ?_⟩
  simp only [Row.size,Row.cost,Row.fits,Row.cheap] at *
  omega

theorem expensive (sm : ∀ x, P x → k x ≤ 3) (sub : ∀ x, A x → P x) :
    cost k A + ((hist k P).cheap (count P - count A) : Int) ≤ (hist k P).cost := by
  have small : ∀ x, A x → k x ≤ 3 := fun x hx => sm x (sub x hx)
  have le (i : Nat) : count (bin k A i) ≤ count (bin k P i) :=
    count_mono fun x h => ⟨sub x h.1,h.2⟩
  have fits : (hist k A).fits (hist k P) := ⟨le 0,le 1,le 2,le 3⟩
  rw [← cost_eq small, ← size_eq sm, ← size_eq small]
  simp only [Row.cheap,Row.size,Row.fits,Row.cost] at *
  omega

theorem allowed (sm : ∀ x, P x → k x ≤ 3)
    (good : ∀ A : Set67, (∀ x, A x → P x) → Floors (s + count A) (w + cost k A)) :
    Allowed s w (hist k P) := by
  have avail (n : Nat) (h : n ≤ (hist k P).size) :
      Floors (s + n) (w + ((hist k P).cheap n : Int)) := by
    obtain ⟨q,fit,qn,qc⟩ := greedy _ n h
    obtain ⟨T,sub,small,e⟩ := select_fits fit
    have f := good T sub
    rw [← size_eq small,← cost_eq small,e,qn,qc] at f
    exact f
  refine ⟨by rw [size_eq sm]; exact (good _ (fun _ h => h)).1, ?_, ?_⟩
  · intro a b
    have := (avail (5-s) (by omega)).2.1 (by omega)
    omega
  · intro a b
    have := (avail (6-s) (by omega)).2.2 (by omega)
    omega

end Erdos151.Order67.Weighted27
