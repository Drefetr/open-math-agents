import Seed110
import Double110

/-! Discharge the forest interface at Gap.M and extract comparison bounds. -/
namespace Prepared110
open Erdos151.RamseyRelative.Gap
open Forest86

theorem rules : Rules M Prepared where
  bound := prepared_bound
  single := fun _ _ hp hq => prepared_single hp hq
  double := prepared_double
  promote := fun _ hp => prepared_promote hp

theorem iterate (t : Tree) (h : t.valid) :
    t.raw M + t.extra ≤ M t.cap ∧
    (t.tag = 1 → ∃ n, Prepared t.cap n ∧ t.raw M + t.extra ≤ n) :=
  Tree.iterate rules t h

theorem paired (t : Tree) (h : t.valid) (hp : t.pairs = t.leaves / 2) :
    t.raw M + (t.leaves / 2 - 1) ≤ M t.cap :=
  Tree.paired rules t h hp

variable {p q n : Nat}

/-- A full prepared first input can also use a promotion on just the right. -/
theorem one_promotion (h : Prepared p n) (hq : 3 ≤ q) (le : p ≤ q+1) :
    Prepared (p+q+1) (n+M q+p+6) := by
  have gain := prepared_double h (prepared_promote hq)
  rw [Nat.min_eq_left le, ← Nat.add_assoc, show n+(M q+4)+p+2 = n+M q+p+6 by omega] at gain
  exact gain

theorem two_promotions (hp : 3 ≤ p) (le : p ≤ q) :
    Prepared (p+q+2) (M p+M q+p+11) := by
  have gain := one_promotion (prepared_promote hp) (q := q) (by omega) (by omega)
  rwa [show p+1+q+1 = p+q+2 by omega,
    show M p+4+M q+(p+1)+6 = M p+M q+p+11 by omega] at gain

theorem coupled_gain (hp : 3 ≤ p) (le : p ≤ q) :
    M p + M q + p + 11 ≤ M (p+q+2) :=
  coupled rules p q hp le

theorem four_equal (hp : 3 ≤ p) : Prepared (4*p) (4*M p+4*p+4) := by
  have h := prepared_single_ordered (by omega : 1 ≤ p) (Nat.le_refl p) hp
  have gain := prepared_double h h
  rw [Nat.min_self, show p+p+(p+p) = 4*p by omega,
    show M p+M p+p+1+(M p+M p+p+1)+(p+p)+2 = 4*M p+4*p+4 by omega] at gain
  exact gain

/-- Either one of the balanced order ceilings of 94 §6 forces a strict
loss at p. No assumption about the host is needed for this implication. -/
theorem strict_prepared (h : Prepared p n)
    (tight : M (2*p) ≤ 2*M p+p+1 ∨ (3 ≤ p ∧ M (2*p+1) ≤ 2*M p+p+5)) :
    n+1 ≤ M p := by
  rcases tight with even|⟨hp, odd⟩
  · have g := prepared_bound (prepared_double h h)
    rw [Nat.min_self, show p+p = 2*p by omega] at g
    omega
  · have g := prepared_bound (one_promotion h hp (by omega))
    rw [show p+p+1 = 2*p+1 by omega] at g
    omega

theorem strict_split (hp : 1 ≤ p) (le : p ≤ q) (hq : 3 ≤ q)
    (tight : M (2*(p+q)) ≤ 2*M (p+q)+(p+q)+1) :
    M p+M q+p+2 ≤ M (p+q) :=
  strict_prepared (prepared_single_ordered hp le hq) (.inl tight)

theorem strict_tree (t : Tree) (h : t.valid) (node : t.tag = 1)
    (tight : M (2*t.cap) ≤ 2*M t.cap+t.cap+1 ∨ M (2*t.cap+1) ≤ 2*M t.cap+t.cap+5) :
    t.raw M + t.extra + 1 ≤ M t.cap := by
  obtain ⟨_, hn, le⟩ := (iterate t h).2 node
  exact Nat.le_trans (Nat.add_le_add_right le 1)
    (strict_prepared hn (tight.imp_right (fun h' => ⟨t.cap_ge h, h'⟩)))

/-- Numerics of the distinct-contact comparison of 94 §3. The untouched
order hypothesis is the comparison on the exterior of the chosen tops. -/
theorem contacts (t : Tree) (ht : t.valid) (h pieces x rest : Nat)
    (failure : M (t.cap+h) < pieces+x+rest) (small : rest ≤ M h) :
    t.raw M + t.extra + 1 + (if h = 0 then 0 else min t.cap h + 1) ≤ pieces+x := by
  have ht' := t.cap_ge ht
  have raw := (iterate t ht).1
  by_cases zero : h = 0
  · subst h
    rw [Nat.add_zero] at failure
    have hz := order_upper (maximum 0).1
    simp only [Nat.zero_mul] at hz
    simp only [↓reduceIte, Nat.add_zero]
    omega
  rw [if_neg zero]
  rcases Nat.le_total t.cap h with le|le
  · have g := two_block (by omega) le (by omega)
    omega
  · have g := two_block (by omega) le ht'
    rw [Nat.add_comm h t.cap] at g
    omega

/-- If the untouched order itself fits a prepared witness, an internal
tree can use one more double merge, including at unequal budgets. -/
theorem prepared_contacts (t : Tree) (ht : t.valid) (node : t.tag = 1)
    {h pieces x rest m : Nat} (failure : M (t.cap+h) < pieces+x+rest)
    (available : Prepared h m) (small : rest ≤ m) :
    t.raw M + t.extra + 1 + (min t.cap h + 2) ≤ pieces+x := by
  obtain ⟨_, hw, le⟩ := (iterate t ht).2 node
  have bound := prepared_bound (prepared_double hw available)
  omega

/-- Exact range in which some prepared witness exists, without any
claim that it attains the maximum order. -/
theorem prepared_iff (q : Nat) : (∃ n, Prepared q n) ↔ 4 ≤ q := by
  constructor
  · rintro ⟨_, h⟩
    exact prepared_min h
  · intro h
    have g := prepared_promote (p := q-1) (by omega)
    rw [show q-1+1=q by omega] at g
    exact ⟨_, g⟩

end Prepared110
