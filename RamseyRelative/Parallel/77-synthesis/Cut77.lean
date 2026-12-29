import Audit68
import Audit69
import Balanced

/-! Order calculations for the separator argument in Bridge.md. The ambient
rank, neighbourhood and simultaneous return arguments are paper lemmas.
All inequalities here use the internally defined Ramsey maximum. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration)

private theorem step77 (q : Nat) (hq : 3 ≤ q) : M q + 13 ≤ M (q+3) :=
  thirteen_gap hq

/-- The actual root test at every admissible deletion count. -/
theorem return_independent {α : Type} {d : Enumeration α} {G H : α → α → Prop}
    {D F X : α → Prop} {C : Nat}
    (g : Host G) (s : Side G H F) (cap : ∀ U, Safe G U → d.card U ≤ C)
    (roots : Independent G D) (part : ∀ z, F z ↔ ¬ D z) (cov : RootCover G H D F X)
    (room : d.card D + 3 ≤ C) (cost : d.card D + d.card X ≤ tripleBudget C (d.card D)) :
    Realized C (d.card allV) :=
  return_budget step77 g s cap roots part cov room cost

theorem merge_thirteen {p q : Nat} (hp : 1 ≤ p) (pq : p ≤ q) (hq : 3 ≤ q)
    (j : Nat) :
    M p + M q + p + 1 + 4*j + j/3 ≤ M (p+q+j) := by
  exact two_block_triples step77 hp pq hq j

/-- The small shore has budget a, the complementary budget is b.
The chosen vertex has a-σ neighbours on its shore, z in the separator,
and an independent set of f marked neighbours on its shore. The last
two hypotheses are needed only for slack one. -/
theorem cut_return {a b u v t σ z f : Nat}
    (ha : 2 ≤ a) (hb : 3 ≤ b) (ab : a ≤ b)
    (order : u + v + t = M (a+b) + 1)
    (small : u ≤ M a) (large : v ≤ M b) (row : z ≤ t)
    (ret : u + f + σ ≤ M (a-1) + a + 1)
    (degree : M (a+b) + f + σ ≤ M (a+b-1) + a + z)
    (full : σ = 0 → v + z ≤ M b)
    (one : σ = 1 → v + z ≤ M (b+1))
    (miss : σ = 1 → z < t → u + f + σ + v ≤ M (a-1) + a + M b) :
    M (a+b) + f + 2 ≤ M (a+b-1) + t := by
  have mid := two_block (p := a-1) (q := b) (by omega) (by omega) hb
  rw [show a-1+b = a+b-1 by omega] at mid
  by_cases h0 : σ = 0
  · have := full h0
    have := two_block (by omega : 1 ≤ a) ab hb
    omega
  by_cases h1 : σ = 1
  · have right := two_block (p := a-1) (q := b+1) (by omega) (by omega) (by omega)
    rw [show a-1+(b+1) = a+b by omega] at right
    have := one h1
    have := miss h1 (by omega)
    omega
  omega

/-- At equality for the two-shore cut, an induced bipartite row family
on the deficient side has size at most min(a,b)-2. The order bounds for
the two enlarged noncolourable domains are explicit inputs. -/
theorem tight_rows {a b y : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (tight : M (a+b) = M a + M b + min a b + 1)
    (left : M a + 3 ≤ M (a-1) + a)
    (right : M b + y + 2 ≤ M b + b)
    (small : M b + y ≤ M (b+1)) : y + 2 ≤ min a b := by
  by_cases h : a-1 ≤ b+1
  · have step := two_block (p := a-1) (q := b+1) (by omega) h (by omega)
    rw [show a-1+(b+1) = a+b by omega] at step
    omega
  have step := two_block (p := b+1) (q := a-1) (by omega) (by omega) (by omega)
  rw [show b+1+(a-1) = a+b by omega] at step
  omega

#check return_independent
#print axioms return_independent
#check merge_thirteen
#print axioms merge_thirteen
#check cut_return
#print axioms cut_return
#check tight_rows
#print axioms tight_rows
end Erdos151.RamseyRelative.Gap
