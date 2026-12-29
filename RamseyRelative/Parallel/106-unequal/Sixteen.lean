import Init

/-! The counting and comparison steps for the path extension.  The graph
and finite hypotheses in the bridge are explicit inputs. -/
namespace Erdos151.Round106.Path

/-- Two complementary choices of zero-contact rows with the same anchors. -/
theorem zero_rows (s b : Nat) (a c : Fin 4 → Nat)
    (ind : ∀ u : Fin 4 → Bool,
       let take := fun i => if u i then a i else c i
       s + take 0 + take 1 + take 2 + take 3 ≤ b) :
    2*s + (a 0+c 0) + (a 1+c 1) + (a 2+c 2) + (a 3+c 3) ≤ 2*b := by
  have h := ind (fun _ => true)
  have g := ind (fun _ => false)
  simp only [if_true, Bool.false_eq_true, if_false] at h g
  omega

/-- The incidences into one maximum anchor set bound the whole order.
Here r counts residual points outside the anchors, p the positive private
points, z the zero private points. -/
theorem path_bound {n b s r p z : Int}
    (hs : 8 ≤ s) (cap : s+4 ≤ b)
    (res : (s = 8 ∧ r ≤ 16) ∨ r ≤ s)
    (privateCount : 2*(n-s-r) ≤ 8*b+p+z)
    (zero : z + 2*s ≤ 2*b)
    (budget : (s-5)*p + (s-4)*r ≤ b*s) :
    3*n ≤ 19*b + 16 := by
  have pay : 2*n - 10*b - 2*r ≤ p := by omega
  have paid := Int.mul_le_mul_of_nonneg_left pay (show 0 ≤ s-5 by omega)
  have aux : 3*(s-6)*r + 3*b*s ≤ (s-5)*(8*b+32) := by
    rcases res with ⟨e,h⟩ | h
    · subst s
      omega
    · have hr := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ s-6 by omega)
      have hb := Int.mul_nonneg (show 0 ≤ s-8 by omega) (show 0 ≤ b-s-4 by omega)
      have ht := Int.mul_nonneg (show 0 ≤ s-8 by omega) (show 0 ≤ s by omega)
      grind
  apply Classical.byContradiction
  intro fail
  have := Int.mul_pos (show 0 < s-5 by omega) (show 0 < 3*n-19*b-16 by omega)
  grind

/-- A failed gain forces both a four-edge exposure and an order too
large for the three missing path patterns. -/
theorem gain (M : Nat → Nat) (four : Nat → Prop)
    (near : ∀ b, 12 ≤ b → b < 18 → M b + 77 ≤ M (b+12))
    (supply : ∀ b, 18 ≤ b → M (b+12) ≤ M b + 76 →
      four b ∧ 19*b+16 < 3*M b)
    (miss : ∀ b : Nat, 18 ≤ b → four b → M (b+12) ≤ M b + 76 →
      ∃ s r p z : Int,
        8 ≤ s ∧ s+4 ≤ b ∧ ((s = 8 ∧ r ≤ 16) ∨ r ≤ s) ∧
        2*((M b : Int)-s-r) ≤ 8*(b : Int)+p+z ∧ z+2*s ≤ 2*(b : Int) ∧
        (s-5)*p+(s-4)*r ≤ (b : Int)*s) :
    ∀ b, 12 ≤ b → M b + 77 ≤ M (b+12) := by
  intro b hb
  by_cases small : b < 18
  · exact near b hb small
  apply Classical.byContradiction
  intro fail
  obtain ⟨h, gt⟩ := supply b (by omega) (by omega)
  obtain ⟨s,r,p,z,hs,cap,res,count,zero,budget⟩ := miss b (by omega) h (by omega)
  have := path_bound hs cap res count zero budget
  omega

/-- The deficient side at equality cannot absorb a single blocked label. -/
theorem sixteen {a d t n total : Nat}
    (host : a + d + t = total + 1)
    (gain77 : n + 77 ≤ total)
    (left : a ≤ 62) (right : d ≤ n)
    (blocked : 0 < t → a + 1 ≤ 62 ∨ d + 1 ≤ n) : 17 ≤ t := by
  have := blocked (by omega)
  omega

#print axioms zero_rows
#print axioms path_bound
#print axioms gain
#print axioms sixteen
end Erdos151.Round106.Path
