import Order67G11DynamicBoxes

/-! A guide identifies boxes to subdivide immediately. This saves having
to evaluate the full game on large, loose intervals. Every terminal box
is still checked by reduction. Correctness is independent of the guide. -/
namespace Erdos151.Order67.G11Core.Dynamic

inductive Guide where
  | stop
  | cut (left right : Guide)

def guided : Nat → Box → Guide → Bool
  | 0, _, _ => false
  | _+1, b, .stop => passes b
  | n+1, b, .cut l r =>
    guided n (splitBox b).1 l && guided n (splitBox b).2 r

/-- Join two separately checked subtrees. The equality checks that the
literal child boxes in the generated proofs are exactly the prescribed split. -/
theorem guided_cut {n : Nat} {b left right : Box} {l r : Guide}
    (hl : guided n left l = true) (hr : guided n right r = true)
    (boxes : splitBox b = (left, right)) :
    guided (n+1) b (.cut l r) = true := by
  rw [guided, boxes]
  exact Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

theorem checked_of_guided {n : Nat} {b : Box} {p : Guide}
    (ok : guided n b p = true) : check n b = true := by
  induction n generalizing b p with
  | zero => simp [guided] at ok
  | succ n ih =>
    rw [check]
    cases p with
    | stop =>
      change passes b = true at ok
      rw [if_pos ok]
    | cut l r =>
      rw [guided] at ok
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
      split
      · rfl
      · exact Bool.and_eq_true_iff.mpr ⟨ih left,ih right⟩

#print axioms guided_cut
#print axioms checked_of_guided
end Erdos151.Order67.G11Core.Dynamic
