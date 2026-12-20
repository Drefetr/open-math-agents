import Init

/-! Concrete RUP proofs. A clause is encoded by the bit positions of its
signed literals. Every step references only previously proved clauses. -/
namespace Erdos151.Order67.Master.Priv
def flip (i : Nat) := i ^^^ 256
def mask : List Nat → Nat
  | [] => 0
  | i::is => (1 <<< i) ||| mask is

def Holds (p : Nat → Prop) (m : Nat) : Prop := ∃ i, m.testBit i = true ∧ p i
def Proper (p : Nat → Prop) : Prop := ∀ i, p i → ¬ p (flip i)
def contained (a b : Nat) : Bool := (a &&& b) == a

theorem bit (i j : Nat) : ((1 : Nat) <<< i).testBit j = true ↔ i = j := by
  simp [Nat.one_shiftLeft,Nat.testBit_two_pow]

theorem occurs {L : List Nat} {i : Nat} : (mask L).testBit i = true ↔ i ∈ L := by
  induction L with
  | nil => simp [mask]
  | cons a L ih =>
    simp only [mask,Nat.testBit_or,Bool.or_eq_true,bit,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem subset {a b i : Nat} (h : contained a b = true) (k : a.testBit i = true) :
    b.testBit i = true := by
  have e := congrArg (fun m : Nat => m.testBit i) (eq_of_beq h)
  simpa [k] using e

/-- A word addresses a clause by its quotient by 512 and gives the
propagated literal by its residue. The last step must be a conflict. -/
def trace (f : Nat → Nat) (n : Nat) : Nat → List Nat → Bool
  | _, [] => false
  | a, w::t =>
    let j := w >>> 9
    let i := w &&& 511
    decide (j < n) &&
      (if t.isEmpty then contained (f j) a else
       contained (f j) (a ||| (1 <<< i)) && trace f n (a ||| (1 <<< flip i)) t)

theorem trace_sound {p : Nat → Prop} (proper : Proper p) {f : Nat → Nat} {n : Nat}
    (earlier : ∀ j, j < n → Holds p (f j))
    {L : List Nat} {a : Nat} (ok : trace f n a L = true) : Holds p a := by
  induction L generalizing a with
  | nil => simp [trace] at ok
  | cons w t ih =>
    rw [trace] at ok
    obtain ⟨j,h⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨k,hk,pk⟩ := earlier _ (of_decide_eq_true j)
    split at h
    · exact ⟨k,subset h hk,pk⟩
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    have b := subset u hk
    rw [Nat.testBit_or,Bool.or_eq_true,bit] at b
    rcases b with s|rfl
    · exact ⟨k,s,pk⟩
    obtain ⟨r,hr,pr⟩ := ih v
    rw [Nat.testBit_or,Bool.or_eq_true,bit] at hr
    rcases hr with s|rfl
    · exact ⟨r,s,pr⟩
    exact (proper _ pk pr).elim

theorem derived {p : Nat → Prop} (proper : Proper p)
    {f : Nat → Nat} {steps : Nat → List Nat} {lo n : Nat}
    (seed : ∀ i, i < lo → Holds p (f i))
    (checks : ∀ i, lo ≤ i → i ≤ n → trace f i (f i) (steps i) = true)
    (empty : f n = 0) : False := by
  have go (i : Nat) (hi : i ≤ n) : Holds p (f i) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases v : i < lo
      · exact seed i v
      exact trace_sound proper (fun j hj => ih j hj (by omega)) (checks i (by omega) hi)
  obtain ⟨j,h,_⟩ := go n (Nat.le_refl n)
  simp [empty] at h

def interval (p : Nat → Bool) (a b : Nat) := (List.range' a (b-a)).all p

theorem intervals {p : Nat → Bool} {a b c : Nat}
    (x : interval p a b = true) (y : interval p b c = true) :
    interval p a c = true := by
  apply List.all_eq_true.mpr
  intro i h
  have := List.mem_range'_1.mp h
  by_cases l : i < b
  · exact List.all_eq_true.mp x i (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp y i (List.mem_range'_1.mpr (by omega))

end Erdos151.Order67.Master.Priv
