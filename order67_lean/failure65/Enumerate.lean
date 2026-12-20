import order67_lean.failure65.Transport

/-! Check the affordable light masks of an eleven-set. A position with
internal degree at least seven is forced heavy. At every other position
the heavy choice costs one extra contact. -/

namespace Erdos151.Order67.Failure

def charge (d : Nat) (l : Bool) : Nat :=
  if l then 8 - d else max 2 (9 - d)

def bill (d : Fin 11 → Nat) (p : Fin 11 → Bool) : Nat :=
  ((List.finRange 11).map (fun i => charge (d i) (p i))).sum

private def fixedCost (d : Fin 11 → Nat) (l : List (Fin 11)) : Nat :=
  (l.map (fun i => max 2 (8 - d i))).sum

private def slots (d : Fin 11 → Nat) (l : List (Fin 11)) : List Nat :=
  (l.filter fun i => decide (d i ≤ 6)).map fun i => 2 ^ i.val

private def visit (check : Nat → Nat → Bool) : List Nat → Nat → Nat → Bool
  | [], m, r => check m r
  | b :: bs, m, r =>
    visit check bs (m ||| b) r && (r == 0 || visit check bs m (r - 1))

/-- The callback receives the light mask and the remaining contact budget.
All positions pay their minimum cost before starting the recursion. -/
def explore (degree : Fin 11 → Nat) (check : Nat → Nat → Bool) (limit : Nat) : Bool :=
  let l := List.finRange 11
  let base := fixedCost degree l
  if base ≤ limit then visit check (slots degree l) 0 (limit - base) else true

variable {d : Fin 11 → Nat} {p : Fin 11 → Bool} {check : Nat → Nat → Bool}

private def subtotal (d : Fin 11 → Nat) (p : Fin 11 → Bool) (l : List (Fin 11)) : Nat :=
  (l.map (fun i => charge (d i) (p i))).sum

private def submask (p : Fin 11 → Bool) (l : List (Fin 11)) : Nat :=
  l.foldr (fun i n => if p i then 2 ^ i.val ||| n else n) 0

private theorem floor_le (ok : ∀ i, p i = true → d i ≤ 6) (l : List (Fin 11)) :
    fixedCost d l ≤ subtotal d p l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons i l ih =>
    simp only [fixedCost,subtotal,List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ ih
    cases h : p i
    · simp only [charge,Bool.false_eq_true,if_false]
      omega
    · have := ok i h
      simp only [charge,if_true]
      omega

private theorem visit_sound (ok : ∀ i, p i = true → d i ≤ 6)
    (l : List (Fin 11)) (m r : Nat) (pass : visit check (slots d l) m r = true)
    (cap : subtotal d p l ≤ fixedCost d l + r) :
    check (m ||| submask p l) (fixedCost d l + r - subtotal d p l) = true := by
  induction l generalizing m r with
  | nil => simpa [submask,subtotal,fixedCost,slots,visit] using pass
  | cons i l ih =>
    rw [show fixedCost d (i :: l) = max 2 (8 - d i) + fixedCost d l by rfl,
      show subtotal d p (i :: l) = charge (d i) (p i) + subtotal d p l by rfl] at cap ⊢
    rw [show submask p (i :: l) =
        (if p i then 2 ^ i.val ||| submask p l else submask p l) by rfl]
    by_cases h : d i ≤ 6
    · rw [show slots d (i :: l) = 2 ^ i.val :: slots d l by simp [slots,h],
        visit,Bool.and_eq_true] at pass
      cases e : p i
      · simp only [e,charge,Bool.false_eq_true,if_false] at cap ⊢
        have := floor_le ok l
        have pos : r ≠ 0 := by omega
        have next : visit check (slots d l) m (r - 1) = true := by
          simpa [pos] using pass.2
        have hh := ih m (r - 1) next (by omega)
        rw [show max 2 (8 - d i) + fixedCost d l + r -
          (max 2 (9 - d i) + subtotal d p l) = fixedCost d l + (r - 1) - subtotal d p l
          by omega]
        exact hh
      · simp only [e,charge,if_true] at cap ⊢
        rw [← Nat.or_assoc,show max 2 (8 - d i) + fixedCost d l + r -
          (8 - d i + subtotal d p l) = fixedCost d l + r - subtotal d p l by omega]
        exact ih _ _ pass.1 (by omega)
    · have no : p i ≠ true := fun hi => h (ok i hi)
      rw [show slots d (i :: l) = slots d l by simp [slots,h]] at pass
      simp only [charge,no,Bool.false_eq_true,if_false] at cap ⊢
      rw [show max 2 (8 - d i) + fixedCost d l + r -
          (max 2 (9 - d i) + subtotal d p l) = fixedCost d l + r - subtotal d p l
          by omega]
      exact ih _ _ pass (by omega)

theorem explore_sound {limit : Nat} (pass : explore d check limit = true)
    (p : Fin 11 → Bool) (ok : ∀ i, p i = true → d i ≤ 6) (cap : bill d p ≤ limit) :
    check (mask p) (limit - bill d p) = true := by
  let l := List.finRange 11
  have le : fixedCost d l ≤ limit := Nat.le_trans (floor_le ok l) cap
  change subtotal d p l ≤ limit at cap
  unfold explore at pass
  rw [if_pos le] at pass
  have h := visit_sound ok l 0 (limit - fixedCost d l) pass (by omega)
  rw [Nat.zero_or,Nat.add_sub_of_le le] at h
  exact h

-- With only one eligible position, the branch costing one extra contact
-- first becomes reachable at 23. A callback rejecting it then fails.
example : explore (fun i => if i.val = 3 then 6 else 7)
    (fun l r => l == 8 && r == 0) 22 = true := by decide +kernel

example : explore (fun i => if i.val = 3 then 6 else 7)
    (fun l _ => l == 8) 23 = false := by decide +kernel

example : explore (fun _ => 6) (fun _ _ => false) 21 = true := by decide +kernel

end Erdos151.Order67.Failure
