import order67_lean.failure65.Codes
import order67_lean.failure65.Budget

/-! Transport between an induced eleven-set and its binary adjacency
code. All mask counts use the eleven low bits only. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41

def arc (c : Nat) (i j : Fin 11) : Prop :=
  i ≠ j ∧ c.testBit (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val) = true

instance (c : Nat) (i j : Fin 11) : Decidable (arc c i j) := by
  unfold arc
  infer_instance

def mask (p : Fin 11 → Bool) : Nat :=
  (List.finRange 11).foldr (fun i n => if p i then 2^i.val ||| n else n) 0

def row (c : Nat) (i : Fin 11) : Nat := mask fun j => decide (arc c i j)

theorem mask_bit (p : Fin 11 → Bool) (j : Fin 11) :
    (mask p).testBit j.val = true ↔ p j = true := by
  suffices ∀ l : List (Fin 11),
      (l.foldr (fun i n => if p i then 2^i.val ||| n else n) (0 : Nat)).testBit j.val = true ↔
        j ∈ l ∧ p j = true by simpa [mask] using this (List.finRange 11)
  intro l
  induction l with
  | nil => simp [Nat.zero_testBit]
  | cons i l ih =>
    by_cases e : i = j
    · subst i
      cases h : p j <;> simp [h,Nat.testBit_or,ih]
    · have ne : i.val ≠ j.val := fun h => e (Fin.ext h)
      cases h : p i <;> simp [h,Nat.testBit_or,ih,ne,Ne.symm e]

theorem row_bit (c : Nat) (i j : Fin 11) :
    (row c i).testBit j.val = true ↔ arc c i j := by
  rw [row,mask_bit,decide_eq_true_eq]

/-- Count in fields of successive widths two, four, eight and sixteen. -/
def pop (m : Nat) : Nat :=
  let x := m % 2048
  let y := x - ((x >>> 1) &&& 0x555)
  let z := (y &&& 0x333) + ((y >>> 2) &&& 0x333)
  let w := (z + (z >>> 4)) &&& 0xf0f
  (w + (w >>> 8)) &&& 0x1f

def baseEdges (c : Nat) : Nat :=
  ((List.finRange 11).map (fun i => pop (row c i))).sum / 2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem pop_low : ∀ m ∈ List.range 2048,
    pop m = ((List.finRange 11).filter fun j => m.testBit j.val).length := by
  decide +kernel

theorem pop_count (m : Nat) : pop m = count (fun j : Fin 11 => m.testBit j.val = true) := by
  have eq := pop_low (m % 2048) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [show pop (m % 2048) = pop m by simp [pop]] at eq
  rw [eq,count]
  apply congrArg List.length
  apply List.filter_congr
  intro j _
  change (m % 2^11).testBit j.val = _
  rw [Nat.testBit_mod_two_pow]
  simp [j.isLt]

open scoped Classical
variable {K : Host} {W : Set67} {c : Nat} {f : Fin 11 → V}

private theorem sum_perm {l r : List Int} (p : l.Perm r) : l.sum = r.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp only [List.sum_cons]; omega
  | trans _ _ ih ig => exact ih.trans ig

/-- Sum over the eleven positions, each contributing exactly once. -/
theorem eleven_total (inj : ∀ i j, f i = f j → i = j)
    (ran : ∀ v, W v ↔ ∃ i, f i = v) (g : V → Int) :
    total (fun v => keep (W v) (g v)) = ((List.finRange 11).map fun i => g (f i)).sum := by
  have perm : ((List.finRange 67).filter fun v => decide (W v)).Perm
      ((List.finRange 11).map f) := by
    have nd : ((List.finRange 11).map f).Nodup :=
      List.Pairwise.map f (fun i j ne e => ne (inj i j e)) (List.nodup_finRange 11)
    apply (List.perm_ext_iff_of_nodup (List.Nodup.sublist List.filter_sublist
      (List.nodup_finRange 67)) nd).mpr
    intro v
    simp [ran]
  have eq := sum_perm (perm.map g)
  rw [List.map_map] at eq
  refine Eq.trans ?_ eq
  unfold Exterior41.total
  induction List.finRange 67 with
  | nil => rfl
  | cons v l ih =>
    by_cases h : W v <;> simp [h,keep] at ih ⊢ <;> exact ih

theorem eleven_count (inj : ∀ i j, f i = f j → i = j)
    (ran : ∀ v, W v ↔ ∃ i, f i = v) (P : Set67) :
    count (fun v => W v ∧ P v) = count (fun i => P (f i)) := by
  have h := eleven_total inj ran (fun v => keep (P v) 1)
  have ind (v) : keep (W v) (keep (P v) 1) = keep (W v ∧ P v) 1 := by
    by_cases a : W v <;> simp [a,keep]
  rw [total_congr ind,indicator] at h
  apply Int.ofNat_inj.mp
  rw [h]
  unfold count
  induction List.finRange 11 with
  | nil => rfl
  | cons i l ih =>
    by_cases e : P (f i) <;> simp [keep,e] at ih ⊢ <;> omega

/-- In particular the base edge count is that of the induced W graph,
even if W is a padded set and the code includes isolates. -/
theorem transport (inj : ∀ i j, f i = f j → i = j)
    (ran : ∀ v, W v ↔ ∃ i, f i = v)
    (link : ∀ i j, K.adj (f i) (f j) ↔ arc c i j) :
    (∀ P : Set67, count (fun v => W v ∧ P v) = count (fun i => P (f i))) ∧
    (∀ i, into K W (f i) = pop (row c i)) ∧
    edges (cut K W) = (baseEdges c : Int) := by
  have deg (i) : into K W (f i) = pop (row c i) := by
    unfold into
    rw [eleven_count inj ran,pop_count]
    exact congrArg count (funext fun j => propext ((link i j).trans (row_bit c i j).symm))
  refine ⟨eleven_count inj ran,deg,?_⟩
  have eq := internal_mass K W
  unfold mass at eq
  rw [eleven_total inj ran] at eq
  have sums (l : List (Fin 11)) :
      (l.map fun i => (into K W (f i) : Int)).sum =
        ((l.map fun i => pop (row c i)).sum : Nat) := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [deg] at ih ⊢; exact ih
  rw [sums] at eq
  unfold baseEdges
  omega

end Erdos151.Order67.Failure
