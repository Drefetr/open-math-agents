import Init

namespace Erdos151.RamseyRelative.Round100

/-- The first vertex of each group is free. The body has no token. -/
def check (edge : Nat → Nat → Bool) (group : Nat → Nat) :
    Nat → List Nat → List Nat → Nat → Bool
  | _, [], _, _ => true
  | 0, _ :: _, _, _ => false
  | n+1, x :: xs, tokens, b =>
    let ys := xs.filter (fun y => !edge x y)
    check edge group n xs tokens b &&
      if group x ∈ tokens then
        check edge group n ys (tokens.filter (· != group x)) b
      else b != 0 && check edge group n ys tokens (b-1)

variable {e : Nat → Nat → Bool} {g : Nat → Nat} {S : Nat → Bool}

def Independent (edge : Nat → Nat → Bool) (sel : Nat → Bool) : Prop :=
  ∀ x y, sel x → sel y → edge x y = false

private theorem same {x : Nat} (ind : Independent e S) (h : S x) (xs : List Nat) :
    (xs.filter (fun y => !e x y)).filter S = xs.filter S := by
  rw [List.filter_filter]
  have eq : (fun y => S y && !e x y) = S := by
    funext y
    by_cases k : S y
    · simp [k, ind _ _ h k]
    · simp [k]
  rw [eq]

/-- Each selected group that still has a token must be allowed in K. -/
theorem sound (ind : Independent e S) {fuel : Nat} {xs tokens K : List Nat} {b : Nat}
    (done : check e g fuel xs tokens b)
    (support : ∀ y ∈ xs, S y → g y ∈ tokens → g y ∈ K) :
    (xs.filter S).length ≤ b + K.length := by
  induction fuel generalizing xs tokens K b with
  | zero =>
    cases xs <;> simp [check] at *
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [check, Bool.and_eq_true] at done
      have rest : ∀ y ∈ xs, S y → g y ∈ tokens → g y ∈ K :=
        fun y hy => support y (List.mem_cons_of_mem _ hy)
      by_cases sx : S x
      · simp only [List.filter_cons, sx, ↓reduceIte, List.length_cons]
        have take := done.2
        split at take
        next h =>
          have hx := support x (by simp) sx h
          have v := ih (K := K.erase (g x)) take (by
            intro y hy sy ty
            obtain ⟨t,ne⟩ := List.mem_filter.mp ty
            rw [List.mem_erase_of_ne (bne_iff_ne.mp ne)]
            exact rest y (List.mem_filter.mp hy).1 sy t)
          rw [same ind sx, List.length_erase_of_mem hx] at v
          have pos : 0 < K.length := List.length_pos_of_mem hx
          omega
        next =>
          obtain ⟨pos,go⟩ := Bool.and_eq_true_iff.mp take
          have v := ih (K := K) go (fun y hy => rest y (List.mem_filter.mp hy).1)
          rw [same ind sx] at v
          simp at pos
          omega
      · simpa [List.filter_cons, sx] using ih done.1 rest

/-- Row masks on vertices 0 through 24. -/
def row : Nat → Nat
  | 0 => 10105096
  | 1 => 2660900
  | 2 => 4416578
  | 3 => 19202657
  | 4 => 6973568
  | 5 => 12592138
  | 6 => 9994252
  | 7 => 17896976
  | 8 => 4474369
  | 9 => 8528266
  | 10 => 2654628
  | 11 => 18153490
  | 12 => 4472963
  | 13 => 262709
  | 14 => 26218772
  | 15 => 4588610
  | 16 => 8915084
  | 17 => 16810517
  | 18 => 8435976
  | 19 => 16843859
  | 20 => 4212929
  | 21 => 1050
  | 22 => 1085748
  | 23 => 344673
  | 24 => 673928
  | _ => 0

def edge (i j : Nat) := (row i).testBit j

def group (i : Nat) := (i-1)/4

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem shape : ∀ i j : Fin 25,
    edge i i = false ∧ edge i j = edge j i ∧
    (edge i j = true →
      (group i = 0 ∨ group i ≠ group j) ∧ (∀ k : Fin 25, edge i k = true → edge j k = false)) := by
  decide +kernel

private theorem bound : check edge group 25 (List.range 25) [1,2,3,4,5] 3 := by
  decide +kernel

theorem profile (K : List Nat) (ind : Independent edge S)
    (allowed : ∀ i < 25, S i → group i ≠ 0 → group i ∈ K) :
    ((List.range 25).filter S).length ≤ 3 + K.length := by
  apply sound ind bound
  intro y hy sy ty
  apply allowed y (List.mem_range.mp hy) sy
  intro h
  simp [h] at ty

/-- The requested four-group instance, with no restriction on K. -/
theorem four (K : List Nat) (ind : Independent edge S)
    (allowed : ∀ i < 21, S i → group i ≠ 0 → group i ∈ K) :
    ((List.range 21).filter S).length ≤ 3 + K.length := by
  have b : check edge group 21 (List.range 21) [1,2,3,4] 3 := by
    decide +kernel
  apply sound ind b
  intro y hy sy ty
  apply allowed y (List.mem_range.mp hy) sy
  intro h
  simp [h] at ty

/-- Colors 0,1,2 are copied onto the three new sites. Color 3 is unused. -/
def color (i : Nat) := if i < 5 then i/2 else (i-2)%4

theorem colors : ∀ i j : Fin 25,
    edge i j = true → color i = color j → color i = 3 := by
  decide +kernel

def live (c : Fin 4) := (List.range 25).filter (fun i => color i == 3 || color i == c.val)

/-- A double misses one color c < 3. Use c = 3 for a triple. -/
theorem restricted (c : Fin 4) (K : List Nat) (ind : Independent edge S)
    (allowed : ∀ i ∈ live c, S i → group i ≠ 0 → group i ∈ K) :
    ((live c).filter S).length ≤ (if c.val = 3 then 1 else 2) + K.length := by
  have b : ∀ d : Fin 4, check edge group 25 (live d) [1,2,3,4,5]
      (if d.val = 3 then 1 else 2) = true := by decide +kernel
  apply sound ind (b c)
  intro y hy sy ty
  apply allowed y hy sy
  intro h
  simp [h] at ty

#print axioms shape
#print axioms four
#print axioms profile
#print axioms colors
#print axioms restricted

end Erdos151.RamseyRelative.Round100
