import order67_lean.failure65.Transport

/-! Transport the finite census from labelled Boolean adjacency matrices.
A position without a head points to itself. The red graph is reconstructed
from the heads, independently of the search that proposed them. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41

namespace Orient
abbrev I := Fin 11
abbrev Matrix := I → I → Bool

def SimpleFour (a : Matrix) : Prop :=
  (∀ i, a i i = false) ∧ (∀ i j, a i j = a j i) ∧
  ∀ u i j k, a u i → a u j → a u k → a i j → a j k → a k i → False

def blue (p : I → I) (i j : I) : Bool := decide (p i ≠ j ∧ p j ≠ i)

set_option synthInstance.maxSize 256 in
/-- A blue edge ij with two heads already has the three edges
ij, i(p i), j(p j). A cross adjacency completes a triangle. -/
def accepts (a : Matrix) (p : I → I) : Bool := decide (
  (∀ i, p i ≠ i → a i (p i)) ∧
  (∀ i j k, a i j → a j k → a k i →
    ¬ (blue p i j = blue p j k ∧ blue p j k = blue p k i)) ∧
  ∀ i j, a i j → blue p i j → p i ≠ i → p j ≠ j → a i (p j) ∨ a j (p i))

open scoped Classical

theorem enumerate (W : Set67) (size : count W = 11) :
    ∃ f : I → V, (∀ i j, f i = f j → i = j) ∧ (∀ v, W v ↔ ∃ i, f i = v) := by
  let L := (List.finRange 67).filter (fun v => decide (W v))
  have len : L.length = 11 := size
  have nd : L.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange _)
  have mem (v) : v ∈ L ↔ W v := by simp [L]
  let f (i : I) := L.get (Fin.cast len.symm i)
  refine ⟨f,?_,?_⟩
  · intro i j eq
    apply Fin.ext
    apply Classical.byContradiction
    intro ne
    have pair := List.pairwise_iff_getElem.mp nd
    rcases Nat.lt_or_gt_of_ne ne with h|h
    · exact pair _ _ (Fin.cast len.symm i).isLt (Fin.cast len.symm j).isLt h eq
    · exact pair _ _ (Fin.cast len.symm j).isLt (Fin.cast len.symm i).isLt h eq.symm
  · intro v
    rw [← mem]
    constructor
    · intro hv
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
      exact ⟨Fin.cast len i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact L.get_mem _

variable {K : Host} {W : Set67} {a : Matrix} {f : I → V}

theorem simple_four (h4 : K4Free K) (adj : ∀ i j, K.adj (f i) (f j) ↔ a i j) :
    SimpleFour a := by
  refine ⟨?_,?_,?_⟩
  · intro i
    exact Bool.eq_false_iff.mpr fun h => K.loopless _ ((adj i i).mpr h)
  · intro i j
    exact Bool.eq_iff_iff.mpr ⟨fun h => (adj j i).mp (K.symm ((adj i j).mpr h)),
      fun h => (adj i j).mp (K.symm ((adj j i).mpr h))⟩
  · intro u i j k ui uj uk ij jk ki
    exact h4 (f u) (f i) (f j) (f k) ((adj u i).mpr ui) ((adj u j).mpr uj) ((adj u k).mpr uk)
      ⟨(adj i j).mpr ij,(adj j k).mpr jk,(adj k i).mpr ki⟩

set_option synthInstance.maxSize 256 in
theorem accept_sound (inj : ∀ i j, f i = f j → i = j)
    (mem : ∀ v, W v ↔ ∃ i, f i = v) (adj : ∀ i j, K.adj (f i) (f j) ↔ a i j)
    (p : I → I) (ok : accepts a p) : HasHeads K W := by
  unfold accepts at ok
  obtain ⟨valid,good,conflict⟩ := of_decide_eq_true ok
  let q := fun v => if h : W v then f (p ((mem v).mp h).choose) else v
  have wi (i) : W (f i) := (mem _).mpr ⟨i,rfl⟩
  have back (i) : q (f i) = f (p i) := by
    simp only [q,dif_pos (wi i)]
    rw [inj _ i ((mem (f i)).mp (wi i)).choose_spec]
  have paint (i j) : headPaint q (f i) (f j) = blue p i j := by
    have pair (x y) : f x = f y ↔ x = y := ⟨inj x y,congrArg f⟩
    simp only [headPaint,blue,back,ne_eq,pair]
  refine ⟨q,?_,⟨?_,?_⟩,?_⟩
  · intro v wv
    obtain ⟨i,rfl⟩ := (mem v).mp wv
    rw [back]
    exact fun ne => ⟨wi _,(adj i _).mpr (valid i (fun h => ne (congrArg f h)))⟩
  · intro i j
    simp [headPaint,Bool.and_comm]
  · rintro x y z ⟨xy,wx,wy⟩ ⟨yz,_,wz⟩ ⟨zx,_,_⟩
    obtain ⟨i,rfl⟩ := (mem x).mp wx
    obtain ⟨j,rfl⟩ := (mem y).mp wy
    obtain ⟨k,rfl⟩ := (mem z).mp wz
    simp only [paint]
    exact good i j k ((adj i j).mp xy) ((adj j k).mp yz) ((adj k i).mp zx)
  · intro x y wx wy
    obtain ⟨i,rfl⟩ := (mem x).mp wx
    obtain ⟨j,rfl⟩ := (mem y).mp wy
    rw [paint,back,back]
    intro ij h hi hj tf
    have ni : p i ≠ i := fun e => hi (congrArg f e)
    have nj : p j ≠ j := fun e => hj (congrArg f e)
    rcases conflict i j ((adj i j).mp ij) h ni nj with u|u
    · exact tf _ _ _ (.inl rfl) (.inr (.inl rfl)) (.inr (.inr (.inr rfl)))
        ⟨ij,(adj j _).mpr (valid j nj),K.symm ((adj i _).mpr u)⟩
    · exact tf _ _ _ (.inl rfl) (.inr (.inl rfl)) (.inr (.inr (.inl rfl)))
        ⟨ij,(adj j _).mpr u,K.symm ((adj i _).mpr (valid i ni))⟩

/-- The all-blue mutation fails on the triangle. -/
private def triangle : Matrix := fun i j => decide (i.val < 3 ∧ j.val < 3 ∧ i ≠ j)

example : accepts triangle (fun i => if i = 0 then 1 else i) = true := by decide +kernel
example : accepts triangle (fun i => i) = false := by decide +kernel

/-- A triangle-free path can still have a four-position conflict.
Pointing both internal vertices outward fails the third test. -/
private def path : Matrix := fun i j => decide (i.val < 4 ∧ j.val < 4 ∧
  (i.val + 1 = j.val ∨ j.val + 1 = i.val))

example : accepts path (fun i => if i = 1 then 0 else if i = 2 then 3 else i) = false := by
  decide +kernel

end Orient

/-- Remaining finite obligation on 11 × 11 Boolean matrices. Every
rejection must come with a relabelling of a listed code. Search order and
timeout behaviour make no difference to the sufficient alternative. -/
def PositionCensus : Prop :=
  ∀ a : Orient.Matrix, Orient.SimpleFour a →
    (∃ p, Orient.accepts a p) ∨
    ∃ code ∈ exceptions, ∃ g : Fin 11 → Fin 11, (∀ i j, g i = g j → i = j) ∧
      (∀ i, ∃ j, g j = i) ∧ ∀ i j, a (g i) (g j) ↔ arc code i j

theorem orientation_sound (verified : PositionCensus) : HeadCensus := by
  classical
  intro K W h4 n bad
  obtain ⟨f,inj,mem⟩ := Orient.enumerate W n
  let a : Orient.Matrix := fun i j => decide (K.adj (f i) (f j))
  have adj : ∀ i j, K.adj (f i) (f j) ↔ a i j := fun i j => by simp [a]
  rcases verified a (Orient.simple_four h4 adj) with ⟨p,ok⟩|⟨code,listed,g,one,onto,bits⟩
  · exact (bad (Orient.accept_sound inj mem adj p ok)).elim
  refine ⟨code,listed,fun i => f (g i),fun i j h => one i j (inj _ _ h),?_,
    fun i j => (adj _ _).trans (bits i j)⟩
  intro v
  rw [mem v]
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,h⟩ := onto i
    exact ⟨j,congrArg f h⟩
  · exact fun ⟨i,h⟩ => ⟨g i,h⟩

end Erdos151.Order67.Failure
