import Init

/-! Scalar bridge and local support lemma. The graph and finite input statements
are parameters of the bridge. No external implementation is invoked in Lean. -/
namespace Erdos151.Round106

/-- A cover minimal under inclusion gives each selected column a private
representative. These representatives form the other side of an induced
matching when both parts are independent. -/
theorem private_representatives {X Y : Type} (e : X → Y → Prop)
    (I : Y → Prop) (inside : X → Prop)
    (minimal : ∀ y, I y → ¬ ∀ x, inside x → (∃ z, I z ∧ e x z) →
                                  ∃ z, I z ∧ z ≠ y ∧ e x z) :
    ∀ y, I y → ∃ x, inside x ∧ e x y ∧ ∀ z, I z → e x z → z = y := by
  intro y hy
  apply Classical.byContradiction
  intro hn
  apply minimal y hy
  intro x hx covered
  apply Classical.byContradiction
  intro no
  have uniq : ∀ z, I z → e x z → z = y := by
    intro z hz h
    exact Classical.byContradiction (fun ne => no ⟨z, hz, ne, h⟩)
  obtain ⟨z, hz, h⟩ := covered
  have := uniq z hz h
  exact hn ⟨x, hx, this ▸ h, uniq⟩

/-- Two incomparable low supports in one private row are forbidden. -/
theorem nested {X : Type} (u v : X → Prop)
    (noPair : ¬ ∃ x y, u x ∧ ¬ v x ∧ v y ∧ ¬ u y) :
    (∀ x, u x → v x) ∨ (∀ y, v y → u y) := by
  by_cases h : ∀ x, u x → v x
  · exact .inl h
  right
  intro y hy
  apply Classical.byContradiction
  intro ny
  apply h
  intro x hx
  exact Classical.byContradiction (fun nx => noPair ⟨x, y, hx, nx, hy, ny⟩)

/-- The 31-rank propagation starts with exactly 31 consecutive inequalities. -/
theorem tail (M : Nat → Nat) (seed : 220 ≤ M 31)
    (start : ∀ b, 112 ≤ b → b < 143 → 8*b < M b + 12)
    (merge : ∀ b, 31 ≤ b → M b + M 31 + 32 ≤ M (b + 31)) :
    ∀ b, 112 ≤ b → 8*b < M b + 12 := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro hb
    by_cases lt : b < 143
    · exact start b hb lt
    have small := ih (b-31) (by omega) (by omega)
    have next := merge (b-31) (by omega)
    rw [show b-31+31 = b by omega] at next
    omega

/-- An upper bound on an order admitting no exposure. The residual parameters
are the size and independence number off three pairs. -/
theorem no_four_large {b n f s : Nat} (hb : 112 ≤ b)
    (size : n ≤ 6*b - 6 + f) (rank : s+3 ≤ b)
    (small : f ≤ 44 ∨ f ≤ 2*s) : n+12 ≤ 8*b := by
  omega

/-- In the finite interval the maximum order without the exposure is U b.
Only the order inequalities are needed on inputs without the exposure. -/
theorem gain (M U : Nat → Nat) (exposed : Nat → Prop)
    (near : ∀ b, 12 ≤ b → b < 19 → M b + 76 ≤ M (b+12))
    (middle : ∀ b, 19 ≤ b → b < 112 →
      U b < M b ∨ U b + 75 < M (b+12))
    (miss : ∀ b, 19 ≤ b → ¬ exposed b →
      (b < 112 → M b ≤ U b) ∧
      (112 ≤ b → M b ≤ 5*b ∨ ∃ f s,
       M b ≤ 6*b - 6 + f ∧ s+3 ≤ b ∧ (f ≤ 44 ∨ f ≤ 2*s)))
    (seed : 220 ≤ M 31)
    (start : ∀ b, 112 ≤ b → b < 143 → 8*b < M b + 12)
    (merge : ∀ b, 31 ≤ b → M b + M 31 + 32 ≤ M (b + 31))
    (trace : ∀ b, 19 ≤ b → exposed b → M b + 76 ≤ M (b+12)) :
    ∀ b, 12 ≤ b → M b + 76 ≤ M (b+12) := by
  intro b hb
  by_cases lo : b < 19
  · exact near b hb lo
  have h : 19 ≤ b := by omega
  by_cases ok : exposed b
  · exact trace b h ok
  obtain ⟨low, high⟩ := miss b h ok
  by_cases mid : b < 112
  · have := middle b h mid
    have := low mid
    omega
  have big : 112 ≤ b := by omega
  have gt := tail M seed start merge b big
  rcases high big with small | ⟨f,s,size,rank,small⟩
  · omega
  have := no_four_large big size rank small
  omega

theorem strict_cut {m n total : Nat} (small : m ≤ 62)
    (bound : n + 76 ≤ total) : m + n + 14 ≤ total := by omega

/-- Both ordinary excesses together have at most one unit. Both prepared
excesses vanish. Only the rank-24 prepared lower bound is needed to refute it. -/
theorem four_budget {x y u v m n total : Nat}
    (eq : total = n + 3*m + 52)
    (plain : x + y + 25 ≤ total) (prepared : u + v + 26 ≤ total)
    (pl : n + m + 13 ≤ u) (pr : m + m + 13 ≤ v) :
    x + y ≤ (n + m + 13) + (m + m + 13) + 1 ∧
    u = n + m + 13 ∧ v = m + m + 13 := by omega

theorem no_four_equality {u v m n total : Nat}
    (small : m ≤ 62) (left : n + m + 13 ≤ u) (right : 139 ≤ v)
    (merge : u + v + 26 ≤ total) : n + 3*m + 52 < total := by omega

#print axioms private_representatives
#print axioms nested
#print axioms tail
#print axioms no_four_large
#print axioms gain
#print axioms strict_cut
#print axioms four_budget
#print axioms no_four_equality
end Erdos151.Round106
