import Prescription.Shapes

/-!
Local certificates form a sequence ordered by dependency. Every
reference goes to a strictly smaller index. A verified block extends
coverage by exactly its length.
-/
namespace Erdos151.Prescription

open Order67 Order67.Reduction Order67.Exterior41 Order67.Failure
open scoped Classical

def node (bank : Nat → Nat) (k w : Nat) : Bool :=
  let u := bank k
  let payload := w >>> 2
  if w &&& 3 == 0 then four bank k u payload
  else if w &&& 3 == 1 then headCheck bank k u payload
  else shape bank k u payload (w &&& 3 == 3)

def check (bank : Nat → Nat) : Nat → List Nat → Bool
  | _,[] => true
  | k,r::rs => node bank k r && check bank (k+1) rs

variable {bank : Nat → Nat} {k w : Nat}

theorem node_sound (earlier : Before bank k) (h : node bank k w) : Covered (bank k) := by
  unfold node at h
  dsimp only at h
  split at h
  · exact four_sound earlier h
  split at h
  · exact head_sound earlier h
  · exact shape_sound earlier h

theorem check_sound (rs : List Nat) (h : check bank k rs)
    (earlier : Before bank k) : Before bank (k+rs.length) := by
  induction rs generalizing k with
  | nil => exact earlier
  | cons a l ih =>
    obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp h
    rw [List.length_cons,show k+(l.length+1) = (k+1)+l.length by omega]
    apply ih tail
    intro i lt
    by_cases hi : i < k
    · exact earlier i hi
    · rw [show i = k by omega]
      exact node_sound earlier ok

theorem step {s : Nat} (rs : List Nat) (len : k+rs.length = s) (h : check bank k rs) :
    Before bank k → Before bank s := by
  rw [← len]
  exact check_sound rs h

def complete : Nat := 633515663914742881158342637566

theorem classify (ok : Covered complete) {K : Host} {W : Set67} (h4 : K4Free K)
    (f : Frame W) : Classified K W := by
  have tab : ∀ i j : Pos, i ≠ j → cell complete i j := by decide +kernel
  exact ok h4 f fun i j e => tab i j fun eq => K.loopless _ (eq ▸ e)

end Erdos151.Prescription
