import Init

/-! Scalar consequences of the contact, density and construction lemmas.
All graph and Ramsey inputs to these implications remain explicit. -/
namespace Erdos151.RamseyRelative.Separator105

theorem rank_twelve (N q E : Nat) (pos : 0 < q)
    (density : 760*q ≤ 1524*E)
    (rows : 8*N*q + 35*E ≤ 512*q) : N ≤ 61 := by
  apply Classical.byContradiction
  intro h
  have low : 496*q ≤ 8*N*q := Nat.mul_le_mul_right _ (by omega)
  omega

def floorN (l : Nat) : Nat :=
  if l = 15 then 97 else
  if l < 20 then 5*l+23 else
  if l < 36 then 5*l+29 else
  if l < 48 then 5*l+36 else 6*l

/-- The strict contact inequality with subtractions moved to the other side. -/
def wins (l n s o : Nat) : Prop :=
  (s+1+o)*(3*l) + s*(s+1) + o*(2*s+l) + l*l + 2 <
    (s+1+o)*(n+1) + o + 3*l

instance (l n s o : Nat) : Decidable (wins l n s o) := by
  unfold wins
  infer_instance

private theorem finite_margin : ∀ l : Fin 48, 15 ≤ l.val →
    wins l.val (floorN l.val) ((l.val-10)/2) ((l.val-10)%2) := by
  decide +kernel

private theorem large_margin (s o : Nat) (lo : 19 ≤ s) (par : o ≤ 1) :
    wins (2*s+10+o) (6*(2*s+10+o)) s o := by
  have sq : 19*19 ≤ s*s := Nat.mul_le_mul lo lo
  have id : (s+1+o)*(6*(2*s+10+o)+1) + o + 3*(2*s+10+o) + 41 =
      (s+1+o)*(3*(2*s+10+o)) + s*(s+1) + o*(2*s+(2*s+10+o)) +
      (2*s+10+o)*(2*s+10+o) + 2 + s*s + 2*s + s*o + 9*o := by
    have alt : o = 0 ∨ o = 1 := by omega
    rcases alt with rfl | rfl <;> grind
  unfold wins
  omega

theorem exposure_margin (l n s o : Nat) (lo : 15 ≤ l) (size : floorN l ≤ n)
    (split : l = 2*s+10+o) (par : o ≤ 1) : wins l n s o := by
  have atFloor : wins l (floorN l) s o := by
    by_cases small : l < 48
    · have step := finite_margin ⟨l,small⟩ lo
      change wins l (floorN l) ((l-10)/2) ((l-10)%2) at step
      rwa [show (l-10)/2 = s by omega, show (l-10)%2 = o by omega] at step
    · have eq : floorN l = 6*l := by
        unfold floorN
        repeat' first | split | omega
      rw [eq,split]
      exact large_margin s o (by omega) par
  have mon : (s+1+o)*(floorN l+1) ≤ (s+1+o)*(n+1) := Nat.mul_le_mul_left (s+1+o) (Nat.succ_le_succ size)
  unfold wins at *
  omega

/-- The two original orders, three removed edge pairs and nine refills. -/
theorem strict_gain (l n t s o : Nat) (lo : 15 ≤ l)
    (split : l = 2*s+10+o) (par : o ≤ 1) (lower : floorN l + 74 ≤ t)
    (build : wins l n s o → n + 60 + 6*3 + 9 ≤ t + 4*3) :
    n + 75 ≤ t := by
  apply Classical.byContradiction
  intro h
  have := build (exposure_margin l n s o lo (by omega) split par)
  omega

theorem cut (small big whole : Nat) (ceiling : small ≤ 61)
    (gain : big + 75 ≤ whole) (equality : whole = small + big + 13) :
    False := by omega

/-- A fixed erasure witness, with losses before and after dropping its label. -/
theorem erasure (a b a' b' k : Nat)
    (cap : k+1 ≤ a+b) (lift : a+b ≤ k+1)
    (drop : k ≤ a'+b') (contact : a'+1 ≤ a) (other : b' ≤ b) :
    a+b = k+1 ∧ a'+b' = k ∧ a = a'+1 ∧ b = b' := by omega

end Erdos151.RamseyRelative.Separator105

open Erdos151.RamseyRelative.Separator105
#print axioms rank_twelve
#print axioms exposure_margin
#print axioms strict_gain
#print axioms cut
#print axioms erasure
