import order67_lean.threshold.Attainment

/-! A kernel-checked independence bound for graphs given by forbidden
positive differences. Every candidate set is represented by a natural mask. -/
namespace Erdos151.Order67.Master
open Finset

def lowBit (p : Nat) := p ^^^ (p &&& (p-1))
def removeBits (p d : Nat) := p ^^^ (p &&& d)

theorem low_spec (p i : Nat) :
    (lowBit p).testBit i = true ↔ p.testBit i = true ∧ (p-1).testBit i = false := by
  rw [lowBit,Nat.testBit_xor,Nat.testBit_and]
  cases p.testBit i <;> cases (p-1).testBit i <;> decide

theorem low_power {p : Nat} (pos : p ≠ 0) : ∃ i : Nat, lowBit p = 2^i := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases even : p % 2 = 0
    · obtain ⟨i,h⟩ := ih (p/2) (by omega) (by omega)
      refine ⟨i+1,Nat.eq_of_testBit_eq ?_⟩
      intro j
      cases j with
      | zero => simp [lowBit,even]
      | succ j =>
        have e : (p-1)/2 = p/2-1 := by omega
        have a := congrArg (fun m : Nat => m.testBit j) h
        simp only [lowBit,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow] at a
        rw [lowBit,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow]
        simpa only [Nat.testBit_succ,e,Nat.succ.injEq] using a
    · refine ⟨0,Nat.eq_of_testBit_eq ?_⟩
      intro j
      cases j with
      | zero =>
        have a : p%2 = 1 := by omega
        have b : (p-1)%2 = 0 := by omega
        simp [lowBit,a,b]
      | succ j =>
        have e : (p-1)/2 = p/2 := by omega
        rw [lowBit,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow]
        simp only [Nat.testBit_succ,e]
        cases (p/2).testBit j <;> simp

theorem low_eq {p i : Nat} (h : (lowBit p).testBit i = true) : lowBit p = 2^i := by
  have pos : p ≠ 0 := by
    intro hp
    simpa [hp] using (low_spec p i).mp h |>.1
  obtain ⟨j,a⟩ := low_power pos
  rw [a,Nat.testBit_two_pow,decide_eq_true_eq] at h
  exact h ▸ a

def FitsMask (s : Finset Nat) (p : Nat) := ∀ i ∈ s, p.testBit i = true
def Separated (d : Nat) (s : Finset Nat) :=
  ∀ i ∈ s, ∀ j ∈ s, (d * 2^i).testBit j = false

variable {s : Finset Nat} {p d k : Nat}

theorem drop_safe (a : FitsMask s p) (b : ∀ i ∈ s, d.testBit i = false) :
    FitsMask s (removeBits p d) := by
  intro i h
  rw [removeBits,Nat.testBit_xor,Nat.testBit_and,a i h,b i h]
  rfl

theorem empty_mask (a : FitsMask s 0) : s.card ≤ k := by
  have e : s = ∅ := eq_empty_iff_forall_notMem.mpr fun i h => by simpa using a i h
  simp [e]

/-- Pair the first remaining vertex with one of its neighbours when possible.
Each such pair or singleton costs at most one independent vertex. -/
def pairCover (d : Nat) : Nat → Nat → Bool
  | 0, p => p == 0
  | k+1, p =>
    if p == 0 then true else
    let x := lowBit p
    let y := lowBit (p &&& (d*x))
    pairCover d k (removeBits p (x ||| y))

theorem pair_sound (h : pairCover d k p = true) (a : FitsMask s p)
    (b : Separated d s) : s.card ≤ k := by
  induction k generalizing p s with
  | zero =>
    simp only [pairCover,beq_iff_eq] at h
    exact empty_mask (h ▸ a)
  | succ k ih =>
    by_cases z : p = 0
    · exact empty_mask (z ▸ a)
    simp only [pairCover,beq_iff_eq,if_neg z] at h
    let x := lowBit p
    let y := lowBit (p &&& (d*x))
    have one : ∀ i ∈ s, (x ||| y).testBit i = true → ∀ j ∈ s,
        (x ||| y).testBit j = true → i = j := by
      have apart : ∀ u ∈ s, x.testBit u = true → ∀ v ∈ s, y.testBit v = true → False := by
        intro u hu ux v hv vy
        have hit := (low_spec _ _).mp vy |>.1
        change (p &&& (d*x)).testBit v = true at hit
        rw [Nat.testBit_and,show x = 2^u from low_eq ux,b u hu v hv] at hit
        simp at hit
      have same : ∀ q u v : Nat, (lowBit q).testBit u = true →
          (lowBit q).testBit v = true → u = v := by
        intro q u v hu hv
        simpa only [low_eq hu,Nat.testBit_two_pow,decide_eq_true_eq] using hv
      intro i hi ei j hj ej
      simp only [Nat.testBit_or,Bool.or_eq_true] at ei ej
      rcases ei with u|u <;> rcases ej with v|v
      · exact same _ _ _ u v
      · exact (apart i hi u j hj v).elim
      · exact (apart j hj v i hi u).elim
      · exact same _ _ _ u v
    by_cases hit : ∃ i ∈ s, (x ||| y).testBit i = true
    · obtain ⟨i,hi,e⟩ := hit
      have le : (s.erase i).card ≤ k := by
        apply ih h
        · apply drop_safe (p := p) (fun j hj => a j (mem_erase.mp hj).2)
          intro j hj
          obtain ⟨ne,mem⟩ := mem_erase.mp hj
          exact Bool.eq_false_iff.mpr fun m => ne (one j mem m i hi e)
        exact fun u hu v hv => b u (mem_erase.mp hu).2 v (mem_erase.mp hv).2
      have := card_erase_add_one hi
      omega
    have off : ∀ i ∈ s, (x ||| y).testBit i = false :=
      fun i hi => Bool.eq_false_iff.mpr fun e => hit ⟨i,hi,e⟩
    exact Nat.le_succ_of_le (ih h (drop_safe a off) b)

/-- On a failed cover, branch on omitting or selecting the first vertex.
At zero fuel a successful cover is still mandatory. -/
def maskSearch (d : Nat) : Nat → Nat → Nat → Bool
  | 0, k, p => pairCover d k p
  | n+1, k, p =>
    if pairCover d k p then true else
    let x := lowBit p
    (k != 0) && maskSearch d n k (removeBits p x) &&
      maskSearch d n (k-1) (removeBits p (x ||| d*x))

theorem search_sound {n : Nat} (h : maskSearch d n k p = true)
    (a : FitsMask s p) (b : Separated d s) : s.card ≤ k := by
  induction n generalizing p k s with
  | zero => exact pair_sound h a b
  | succ n ih =>
    by_cases cover : pairCover d k p = true
    · exact pair_sound cover a b
    simp only [maskSearch,if_neg cover,Bool.and_eq_true,bne_iff_ne] at h
    obtain ⟨⟨pos,no⟩,yes⟩ := h
    by_cases hit : ∃ i ∈ s, (lowBit p).testBit i = true
    · obtain ⟨i,hi,e⟩ := hit
      have le : (s.erase i).card ≤ k-1 := by
        apply ih yes
        · apply drop_safe (p := p) (fun j hj => a j (mem_erase.mp hj).2)
          intro j hj
          obtain ⟨ne,mem⟩ := mem_erase.mp hj
          simp [low_eq e,Nat.testBit_or,Ne.symm ne,b i hi j mem]
        exact fun u hu v hv => b u (mem_erase.mp hu).2 v (mem_erase.mp hv).2
      have := card_erase_add_one hi
      omega
    exact ih no (drop_safe a (fun i hi => Bool.eq_false_iff.mpr fun e => hit ⟨i,hi,e⟩)) b

end Erdos151.Order67.Master
