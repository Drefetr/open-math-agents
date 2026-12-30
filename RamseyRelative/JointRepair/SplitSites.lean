import Cycle

/-!
A split row for the alternating six-cycle. Tags 1 to 5 are A, B, H, Q
and P. Sites with tag 0 have no contacts. The selection bound is proved
by the same deletion recursion as in Fifteen.lean, with a new table.
-/

namespace Erdos151.Mixed
open Erdos151.Return78

open Erdos151.SixCycle (Site)

private def row : Nat → Nat
  | 0 => 10770
  | 1 => 17697
  | 2 => 6472
  | 3 => 26244
  | 4 => 16833
  | 5 => 706
  | 6 => 9268
  | 7 => 6200
  | 8 => 8214
  | 9 => 4137
  | 10 => 4170
  | 11 => 16517
  | 12 => 1668
  | 13 => 329
  | 14 => 2074
  | _ => 0

private def edge (i j : Site) : Bool := (row i.val).testBit j.val

def tag (i : Site) : Nat :=
  if (192 : Nat).testBit i.val then 1
  else if (52 : Nat).testBit i.val then 2
  else if (3840 : Nat).testBit i.val then 3
  else if (28672 : Nat).testBit i.val then 4
  else if (9 : Nat).testBit i.val then 5
  else 0

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

private theorem shape : ∀ i j : Site,
    edge i i = false ∧ edge i j = edge j i ∧
    (edge i j = true →
      (tag i = tag j → tag i = 0) ∧ (∀ k : Site, edge i k = true → edge j k = false)) := by
  decide +kernel

def net : Graph Site where
  adj i j := edge i j = true
  symm := by
    intro i j h
    exact (shape i j).2.1.symm.trans h
  loopless := by
    intro i h
    exact Bool.false_ne_true ((shape i i).1.symm.trans h)

theorem tri : ∀ a b c, ¬ Triangle net a b c := by
  rintro a b c ⟨ab, ac, bc⟩
  exact Bool.false_ne_true (((shape a b).2.2 ab).2 c ac |>.symm.trans bc)

theorem sep (i j : Site) : net.adj i j → tag i = tag j → tag i = 0 := by
  intro ij
  exact ((shape i j).2.2 ij).1

structure Valid (b : List Site) : Prop where
  nd : b.Nodup
  ind : ∀ s t, s ∈ b → t ∈ b → ¬ net.adj s t

def Avoid (b : List Site) (g : Nat) := ∀ i ∈ b, tag i ≠ g

/-- Branch on taking the first site. At zero fuel the number of remaining
    candidates is always an upper bound. -/
private def bound : Nat → List Site → Nat
  | 0, xs => xs.length
  | _+1, [] => 0
  | n+1, x :: xs => max (bound n xs) (bound n (xs.filter (fun y => !edge x y)) + 1)

private theorem sound {b : List Site} (h : Valid b) (n : Nat) (xs : List Site)
    (sub : b ⊆ xs) : b.length ≤ bound n xs := by
  induction n generalizing b xs with
  | zero => exact h.nd.length_le_of_subset sub
  | succ n ih =>
    cases xs with
    | nil => exact h.nd.length_le_of_subset sub
    | cons x xs =>
      rw [bound]
      by_cases hx : x ∈ b
      · have ok : Valid (b.erase x) :=
          ⟨h.nd.erase x, fun s t hs ht =>
            h.ind s t (List.mem_of_mem_erase hs) (List.mem_of_mem_erase ht)⟩
        have lt : b.erase x ⊆ xs.filter (fun y => !edge x y) := by
          intro y hy
          have ys := List.mem_of_mem_erase hy
          apply List.mem_filter.mpr
          constructor
          · exact (List.mem_cons.mp (sub ys)).resolve_left
              (fun e => h.nd.not_mem_erase (e ▸ hy))
          · have ne : edge x y = false := (Bool.not_eq_true _).mp (h.ind x y hx ys)
            simp [ne]
        have k := ih ok _ lt
        rw [List.length_erase_of_mem hx] at k
        apply Nat.le_trans _ (Nat.le_max_right _ _)
        omega
      · refine Nat.le_trans (ih h xs ?_) (Nat.le_max_left _ _)
        intro y hy
        exact (List.mem_cons.mp (sub hy)).resolve_left (fun e => hx (e ▸ hy))

private def domain (ban : List Nat) : List Site :=
  (List.finRange 15).filter (fun i => !(tag i ∈ ban))

private theorem restricted {b : List Site} (h : Valid b) (ban : List Nat)
    (avoid : ∀ g ∈ ban, Avoid b g) : b.length ≤ bound 15 (domain ban) := by
  apply sound h
  intro i hi
  apply List.mem_filter.mpr
  have k : tag i ∉ ban := fun e => avoid _ e i hi rfl
  exact ⟨List.mem_finRange i, by simp [k]⟩

theorem Valid.all {b : List Site} (h : Valid b) : b.length ≤ 6 :=
  Nat.le_trans (restricted h [] (by simp)) (by decide +kernel)

theorem Valid.a {b : List Site} (h : Valid b) (ha : Avoid b 1) : b.length ≤ 5 :=
  Nat.le_trans (restricted h [1] (by simpa using ha)) (by decide +kernel)

theorem Valid.b {b : List Site} (h : Valid b) (hb : Avoid b 2) : b.length ≤ 5 :=
  Nat.le_trans (restricted h [2] (by simpa using hb)) (by decide +kernel)

theorem Valid.ab {b : List Site} (h : Valid b) (ha : Avoid b 1) (hb : Avoid b 2) :
    b.length ≤ 4 :=
  Nat.le_trans (restricted h [1, 2] (by simp [ha, hb])) (by decide +kernel)

theorem Valid.h {b : List Site} (h : Valid b) (hh : Avoid b 3) : b.length ≤ 4 :=
  Nat.le_trans (restricted h [3] (by simpa using hh)) (by decide +kernel)

theorem Valid.t {b : List Site} (h : Valid b) (ht : Avoid b 4) : b.length ≤ 4 :=
  Nat.le_trans (restricted h [4] (by simpa using ht)) (by decide +kernel)

theorem Valid.ht {b : List Site} (h : Valid b) (hh : Avoid b 3) (ht : Avoid b 4) :
    b.length ≤ 3 :=
  Nat.le_trans (restricted h [3, 4] (by simp [hh, ht])) (by decide +kernel)

theorem Valid.abh {b : List Site} (h : Valid b) (ha : Avoid b 1) (hb : Avoid b 2)
    (hh : Avoid b 3) : b.length ≤ 3 :=
  Nat.le_trans (restricted h [1, 2, 3] (by simp [ha, hb, hh])) (by decide +kernel)

theorem Valid.bhp {b : List Site} (h : Valid b) (hb : Avoid b 2) (hh : Avoid b 3)
    (hp : Avoid b 5) : b.length ≤ 3 :=
  Nat.le_trans (restricted h [2, 3, 5] (by simp [hb, hh, hp])) (by decide +kernel)


/-- Every independent four-set missing the B and H sites uses 6
and meets both pairs of sites used for the auxiliary contacts. -/
theorem Valid.forced {b : List Site} (h : Valid b) (hb : Avoid b 2)
    (hh : Avoid b 3) (four : 4 ≤ b.length) :
    6 ∈ b ∧ (0 ∈ b ∨ 3 ∈ b) ∧ (12 ∈ b ∨ 14 ∈ b) := by
  have hit : ∀ (ban : List Site),
      bound 15 ((domain [2, 3]).filter (fun i => !(i ∈ ban))) ≤ 3 →
      ∃ i ∈ b, i ∈ ban := by
    intro ban k
    apply Classical.byContradiction
    intro no
    have sub : b ⊆ (domain [2, 3]).filter (fun i => !(i ∈ ban)) := by
      intro i hi
      have noTag : tag i ∉ [2, 3] := by simp [hb i hi, hh i hi]
      have ok : i ∉ ban := fun h => no ⟨i,hi,h⟩
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr
        ⟨List.mem_finRange i, by simp [noTag]⟩, by simp [ok]⟩
    have small := Nat.le_trans (sound h 15 _ sub) k
    omega
  have a := hit [6] (by decide +kernel)
  have c := hit [0,3] (by decide +kernel)
  have q := hit [12,14] (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at a c q
  grind

#print axioms tri
#print axioms Valid.bhp
end Erdos151.Mixed
