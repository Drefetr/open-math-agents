import Prescription.Matrix
import order67_lean.failure65.Jay
import order67_lean.failure65.Triple

/-!
An upper matrix covers every labelled graph using only its allowed
edges. When the matrix omits a required edge, a smaller matrix may
be reached by any permutation verified by the bitwise inclusion test.
-/
namespace Erdos151.Prescription

open Order67 Order67.Reduction Order67.Exterior41 Order67.Failure
open scoped Classical

structure Frame (W : Set67) where
  f : Pos → V
  inj : ∀ i j, f i = f j → i = j
  mem : ∀ x, W x ↔ ∃ i, f i = x

variable {W : Set67} {K : Host} {p q u t b : Nat}

def Fits (K : Host) (f : Frame W) (u : Nat) : Prop :=
  ∀ i j, K.adj (f.f i) (f.f j) → cell u i j

def Classified (K : Host) (W : Set67) : Prop :=
  HasHeads K W ∨ (∃ A B C z, TripleBase K W A B C z) ∨
    ∃ A B C x y z, Jay K W A B C x y z

def Covered (u : Nat) : Prop :=
  ∀ {K : Host} {W : Set67}, K4Free K → ∀ f : Frame W, Fits K f u → Classified K W

def Frame.relabel (f : Frame W) (h : inverse p q) : Frame W where
  f i := f.f (atPos q i)
  inj i j e := by
    have eq := congrArg (atPos p) (f.inj _ _ e)
    rwa [inverse_left h,inverse_left h] at eq
  mem x := by
    rw [f.mem]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨atPos p i,congrArg _ (inverse_right h _)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,rfl⟩

theorem Covered.preimage (ok : Covered t) (moves : sends u t p q) : Covered u := by
  intro K W h4 f fits
  have inv := (Bool.and_eq_true_iff.mp moves).1
  apply ok h4 (f.relabel inv)
  intro i j e
  have a := sends_cell moves (fits (atPos q i) (atPos q j) e)
  rwa [inverse_left inv,inverse_left inv] at a

def without (u b : Nat) : Nat := u ^^^ (u &&& b)

theorem without_cell {i j : Pos} (on : cell u i j) (off : ¬cell b i j) :
    cell (without u b) i j := by
  have neg : cell b i j = false := Bool.eq_false_iff.mpr off
  simp only [without,cell,Nat.testBit_xor,Nat.testBit_and] at *
  rw [on,neg]
  rfl

def blocked (K : Host) (f : Frame W) (b : Nat) : Prop :=
  ∀ i j, K.adj (f.f i) (f.f j) → ¬ cell b i j

def pair (i j : Pos) : Nat :=
  (1 <<< (10*i.val + j.val)) ||| (1 <<< (10*j.val + i.val))

private theorem single {i j x y : Pos} (h : cell (1 <<< (10*i.val+j.val)) x y) :
    x = i ∧ y = j := by
  rw [cell,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

theorem block_pair {i j : Pos} {f : Frame W} (miss : ¬ K.adj (f.f i) (f.f j)) :
    blocked K f (pair i j) := by
  intro x y e a
  rw [cell,pair,Nat.testBit_or,Bool.or_eq_true] at a
  rcases a with h|h
  · obtain ⟨rfl,rfl⟩ := single (i := i) (j := j) (x := x) (y := y) h
    exact miss e
  · obtain ⟨rfl,rfl⟩ := single (i := j) (j := i) (x := x) (y := y) h
    exact miss (K.symm e)

theorem blocked.union {f : Frame W} (h : blocked K f u) (k : blocked K f t) :
    blocked K f (u ||| t) := by
  intro i j a e
  rw [cell,Nat.testBit_or,Bool.or_eq_true] at e
  exact e.elim (h i j a) (k i j a)

/-- The low two words give inverse vertex maps. The next sixteen
bits address a previously covered matrix. -/
def arrow (bank : Nat → Nat) (k u b a : Nat) : Bool :=
  let to := (a >>> 80) &&& 65535
  decide (to < k) && sends (without u b) (bank to) (a >>> 40) a

def Before (bank : Nat → Nat) (k : Nat) : Prop := ∀ j < k, Covered (bank j)

variable {bank : Nat → Nat} {k : Nat}

theorem follow {f : Frame W} {a : Nat} (earlier : Before bank k) (h4 : K4Free K)
    (fits : Fits K f u) (step : arrow bank k u b a) (off : blocked K f b) :
    Classified K W := by
  unfold arrow at step
  obtain ⟨le,move⟩ := Bool.and_eq_true_iff.mp step
  exact (Covered.preimage (earlier _ (of_decide_eq_true le)) move) h4 f
    (fun i j e => without_cell (fits i j e) (off i j e))

/-- A clique on four positions has a missing pair. Each branch
discards both orientations and moves to an earlier matrix. -/
def four (bank : Nat → Nat) (k u a : Nat) : Bool :=
  let x := atPos a 0
  let i := atPos a 1
  let j := atPos a 2
  let z := atPos a 3
  arrow bank k u (pair x i) (a >>> 16) &&
  arrow bank k u (pair x j) (a >>> 112) &&
  arrow bank k u (pair x z) (a >>> 208) &&
  arrow bank k u (pair i j) (a >>> 304) &&
  arrow bank k u (pair i z) (a >>> 400) &&
  arrow bank k u (pair j z) (a >>> 496)

theorem four_sound {a : Nat} (earlier : Before bank k) (h : four bank k u a) : Covered u := by
  intro K W h4 f fits
  apply Classical.byContradiction
  intro bad
  have must {b : Nat} {x y : Pos} (c : arrow bank k u (pair x y) b) :
      K.adj (f.f x) (f.f y) :=
    Classical.byContradiction fun e => bad (follow earlier h4 fits c (block_pair e))
  simp only [four,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨xi,xj⟩,xz⟩,ij⟩,iz⟩,jz⟩ := h
  exact h4 _ _ _ _ (must xi) (must xj) (must xz) ⟨must ij,must jz,K.symm (must iz)⟩

end Erdos151.Prescription
