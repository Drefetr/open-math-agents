import order67_lean.failure65.Boundary
import order67_lean.failure65.Transport
import order67_lean.failure65.Enumerate

/-! Transport the degree charges of the orientation census into the
actual graph. Extra charges count distinct positions, never incidences
or neighbours outside the chosen set. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41

noncomputable def lamps (K : Host) (f : Fin 11 → V) (i : Fin 11) : Bool :=
  decide (degree K (f i) = 8)

def width (c : Nat) (i : Fin 11) : Nat := pop (row c i)

variable {K : Host} {X : Set67} {c : Nat} {f : Fin 11 → V}

theorem lamp_iff (K : Host) (f : Fin 11 → V) (i : Fin 11) :
    lamps K f i = true ↔ degree K (f i) = 8 := by
  simp [lamps]

private theorem sum_le (a b d : Fin 11 → Nat) (h : ∀ i, a i + b i ≤ d i)
    (l : List (Fin 11)) :
    (((l.map a).sum + (l.map b).sum : Nat) : Int) ≤ (l.map fun i => (d i : Int)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    have := h i
    omega

private theorem unit_sum : ∀ i : Fin 11,
    ((List.finRange 11).map fun j => if j = i then 1 else 0).sum = (1 : Nat) := by decide

/-- A light row has at most six neighbours in W. For a nonlight row
of width at most seven, reaching degree ten instead of nine requires
at least one extra contact. The inequality holds for any subset of
these rows, with the same labelling throughout. -/
theorem charge_bound (m : Critical K X) (s : Closed K X)
    (inj : ∀ i j, f i = f j → i = j)
    (ran : ∀ v, free K X v ↔ ∃ i, f i = v)
    (link : ∀ i j, K.adj (f i) (f j) ↔ arc c i j) :
    (∀ i, lamps K f i = true → width c i ≤ 6) ∧
    ∀ extra : Fin 11 → Nat, (∀ i, extra i ≤ 1) →
      (∀ i, 0 < extra i → lamps K f i = false ∧ width c i ≤ 7 ∧ 10 ≤ degree K (f i)) →
      ((bill (width c) (lamps K f) + ((List.finRange 11).map extra).sum : Nat) : Int) ≤
        mass K (free K X) X := by
  have hv (i) : free K X (f i) := (ran _).mpr ⟨i,rfl⟩
  have eq (i) : into K X (f i) + width c i = degree K (f i) := by
    rw [width,← (transport inj ran link).2.1,split_degree]
  constructor
  · intro i hi
    have := (lamp_iff K f i).mp hi
    have := eq i
    have := s.contacts (hv i)
    omega
  intro extra le paid
  unfold mass
  rw [eleven_total inj ran]
  apply sum_le _ extra (fun i => into K X (f i))
  intro i
  have := m.eight (hv i)
  have := eq i
  have := s.contacts (hv i)
  have := le i
  have high := paid i
  simp only [charge]
  by_cases light : lamps K f i = true
  · rw [if_pos light]
    have zero : extra i = 0 := by
      by_cases pos : 0 < extra i
      · exact Bool.noConfusion (light.symm.trans (high pos).1)
      omega
    omega
  · have ne := mt (lamp_iff K f i).mpr light
    rw [if_neg light]
    by_cases pos : 0 < extra i
    · have := (high pos).2
      omega
    omega

theorem charge_base (m : Critical K X) (s : Closed K X)
    (inj : ∀ i j, f i = f j → i = j)
    (ran : ∀ v, free K X v ↔ ∃ i, f i = v)
    (link : ∀ i j, K.adj (f i) (f j) ↔ arc c i j) :
    (bill (width c) (lamps K f) : Int) ≤ mass K (free K X) X := by
  have bound := (charge_bound m s inj ran link).2 (fun _ => 0) (fun _ => by decide)
    (fun _ pos => (Nat.lt_irrefl 0 pos).elim)
  exact Int.le_trans (Int.ofNat_le.mpr (Nat.le_add_right _ _)) bound

/-- At equality a single extra contact is impossible, so every nonlight
position of width at most seven has degree exactly nine. -/
theorem charge_exact (m : Critical K X) (s : Closed K X)
    (inj : ∀ i j, f i = f j → i = j)
    (ran : ∀ v, free K X v ↔ ∃ i, f i = v)
    (link : ∀ i j, K.adj (f i) (f j) ↔ arc c i j)
    (tight : mass K (free K X) X ≤ (bill (width c) (lamps K f) : Int))
    (i : Fin 11) (heavy : lamps K f i = false) (small : width c i ≤ 7) :
    degree K (f i) = 9 := by
  by_cases high : 10 ≤ degree K (f i)
  · have paid := (charge_bound m s inj ran link).2 (fun j => if j = i then 1 else 0)
      (fun _ => by split <;> decide) (by
        intro j pos
        by_cases h : j = i
        · subst j; exact ⟨heavy,small,high⟩
        · simp [h] at pos)
    rw [unit_sum] at paid
    omega
  have ne : degree K (f i) ≠ 8 := fun eq =>
    Bool.noConfusion (heavy.symm.trans ((lamp_iff K f i).mpr eq))
  have := m.eight ((ran _).mpr ⟨i,rfl⟩)
  omega

end Erdos151.Order67.Failure
