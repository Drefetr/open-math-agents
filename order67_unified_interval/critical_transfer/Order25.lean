import Std

/-! The graph-to-catalogue proof and the finite replay are separate inputs. -/
namespace Order67.Order25

variable {V S I : Type}

/-- A direct cut or an implication from already lost positions. -/
inductive Lost (seed : V → Prop) (rule : (V → Prop) → V → Prop) : V → Prop where
  | cut (x) (h : seed x) : Lost seed rule x
  | force (P : V → Prop) (x) (h : rule P x)
      (premises : ∀ y, P y → Lost seed rule y) : Lost seed rule x

theorem lost_sound {seed omitted : V → Prop} {rule : (V → Prop) → V → Prop}
    (start : ∀ x, seed x → omitted x)
    (closed : ∀ P x, rule P x → (∀ y, P y → omitted y) → omitted x)
    {x : V} (hx : Lost seed rule x) : omitted x := by
  induction hx with
  | cut x h => exact start x h
  | force P x h _ ih => exact closed P x h ih

/-- The same reverse closure is counted against two distinct failure sets. -/
theorem two_caps {seed : V → Prop} {rule : (V → Prop) → V → Prop}
    (size : (V → Prop) → Nat)
    (mono : ∀ A B : V → Prop, (∀ y, A y → B y) → size A ≤ size B)
    (A B : V → Prop) (a b : Nat) (smallA : size A ≤ a) (smallB : size B ≤ b)
    (direct : ∀ x, seed x → A x ∧ B x)
    (step : ∀ P x, rule P x → (∀ y, P y → A y ∧ B y) → A x ∧ B x) :
    size (Lost seed rule) ≤ min a b := by
  have h : ∀ x, Lost seed rule x → A x ∧ B x :=
    fun _ hx => lost_sound (omitted := fun y => A y ∧ B y) direct step hx
  exact Nat.le_min.mpr
    ⟨Nat.le_trans (mono _ A (fun x hx => (h x hx).1)) smallA,
     Nat.le_trans (mono _ B (fun x hx => (h x hx).2)) smallB⟩

def pass (req : S → I → Prop) (ok : S → I → S → Prop)
    (D : S → Prop) (x : S) : Prop :=
  D x ∧ ∀ j, req x j → ∃ y, D y ∧ ok x j y

def rounds (req : S → I → Prop) (ok : S → I → S → Prop)
    (D : S → Prop) : Nat → S → Prop
  | 0 => D
  | k+1 => pass req ok (rounds req ok D k)

theorem realised_survives {req : S → I → Prop} {ok : S → I → S → Prop}
    {D : S → Prop} (label : V → S) (local_ok : ∀ v, D (label v))
    (reverse : ∀ v j, req (label v) j → ∃ w, ok (label v) j (label w))
    (k : Nat) (v : V) : rounds req ok D k (label v) := by
  induction k generalizing v with
  | zero => exact local_ok v
  | succ k ih =>
    refine ⟨ih v, ?_⟩
    intro j hj
    obtain ⟨w, hw⟩ := reverse v j hj
    exact ⟨label w, ih w, hw⟩

theorem order_floor {req : S → I → Prop} {ok : S → I → S → Prop}
    {D : S → Prop} (q : Nat) (prior : 24 ≤ q)
    (witness : q = 24 → ∃ label : Fin 24 → S,
      (∀ v, D (label v)) ∧
      (∀ v j, req (label v) j → ∃ w, ok (label v) j (label w)))
    (replay : ∀ x, ¬ rounds req ok D 9 x) : 25 ≤ q := by
  by_cases h : q = 24
  · obtain ⟨label, hL, hR⟩ := witness h
    exact False.elim (replay _ (realised_survives label hL hR 9 0))
  · omega

theorem endpoint (H a q : Nat) (floorQ : 25 ≤ q) (core : q ≤ a)
    (low : a+H ≤ 67) : 25 ≤ a ∧ H ≤ 42 := by omega

theorem remainder_good (H removed remaining : Nat) (good : Prop)
    (size : H + removed + remaining = 67) (del : 43 ≤ H + removed)
    (extract : ¬ good → 25 ≤ remaining) : good := by
  apply Classical.byContradiction
  intro h
  have := extract h
  omega

theorem exterior_good (H q outside added : Nat) (good : Prop)
    (size : H+q+outside=67) (room : added+43 ≤ H+q)
    (extract : ¬ good → 25 ≤ outside+added) : good := by
  apply Classical.byContradiction
  intro h
  have := extract h
  omega

#print axioms two_caps
#print axioms order_floor
#print axioms endpoint
#print axioms remainder_good
#print axioms exterior_good
end Order67.Order25
