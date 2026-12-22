import order67_lean.integration.Room30

/-! Conditional cuts for the original lower bound. J includes every marked
edge inside the active support, even edges absent from all witnesses. -/
namespace Erdos151.Order67.Lower33
open Reduction Exterior41
variable {G Q : Host}

def J (G : Host) := inherited G (active G)
noncomputable def exc (Q : Host) : Int := twice Q - 8 * (order Q : Int)

theorem inside (w : Witness G Q) : Sub Q (J G) :=
  WitnessCore.sub_inherited_iff.mpr ⟨w.1, fun _ h => WitnessCore.support_sub_active w h⟩

theorem minJ (k : K4Free G) (v : V) (h : active G v) : 8 ≤ degree (J G) v := by
  obtain ⟨R,w,s⟩ := WitnessCore.active_iff.mp h
  exact Nat.le_trans (minimum k w v s) (degree_mono (inside w) v)

theorem orderJ (k : K4Free G) : order (J G) = supportSize G := by
  have eq : support (J G) = active G := by
    funext v
    apply propext
    refine ⟨fun ⟨_,e⟩ => e.2.1, fun h => ?_⟩
    apply WitnessCore.support_iff_degree_pos.mpr
    have := minJ k v h
    omega
  unfold order supportSize
  rw [eq]

theorem exc_le (k : K4Free G) (w : Witness G Q) : exc Q ≤ exc (J G) := by
  unfold exc
  rw [← sum_weight, ← sum_weight]
  apply Exterior41.total_le
  intro v
  have le := degree_mono (inside w) v
  by_cases s : support (J G) v
  · have d := minJ k v (by obtain ⟨_,e⟩ := s; exact e.2.1)
    by_cases t : support Q v
    · simp [weight,keep,s,t]; omega
    · simp [weight,keep,s,t,isolated t]; omega
  · have t : ¬ support Q v := fun ⟨u,e⟩ => s ⟨u,inside w e⟩
    simp [weight,keep,s,t,isolated t,isolated s]

def RankBound (G : Host) : Prop :=
  ∀ Q, Witness G Q → 26 ≤ order Q → order Q ≤ 31 → exc Q ≤ 18 →
    64 * (order Q : Int) ≤ 102 * exc Q

theorem atLeast18 (k : K4Free G) (bad : ¬ Colourable (marked G))
    (floor27 : WitnessCore.OrderFloor G 27) (rank : RankBound G)
    (density : (supportSize G : Int) < 2 * exc (J G)) : 18 ≤ exc (J G) := by
  obtain ⟨R,w⟩ := noncolourable_iff_witness.mp bad
  have lo : 27 ≤ order R := floor27 R w
  have hi : order R ≤ supportSize G := WitnessCore.order_le_supportSize w
  have le := exc_le k w
  have even : exc (J G) = 2 * edges (J G) - 8 * (order (J G) : Int) := by
    unfold exc
    rw [twice_edges]
  by_cases h : exc (J G) ≤ 16
  · have := rank R w (by omega) (by omega) (by omega)
    omega
  · omega

theorem skipMiddle (k : K4Free G) (bad : ¬ Colourable (marked G))
    (rank : RankBound G) (e : exc (J G) ≤ 18)
    (span : ∀ Q, Witness G Q → order Q = supportSize G) :
    supportSize G ≤ 28 ∨ 32 ≤ supportSize G := by
  obtain ⟨R,w⟩ := noncolourable_iff_witness.mp bad
  have eq := span R w
  have le := exc_le k w
  by_cases h : 29 ≤ supportSize G ∧ supportSize G ≤ 31
  · have := rank R w (by omega) (by omega) (by omega)
    omega
  · omega

#print axioms exc_le
#print axioms atLeast18
#print axioms skipMiddle

/-- Numeric domains of Cases.json entries 33–35 and 39–50, in that order.
All have level -1. This proves domain coverage only. -/
def retained (e t p : Nat) : Prop :=
  (e = 18 ∧ ((24 ≤ t ∧ t ≤ 28 ∧ 1 ≤ p ∧ p ≤ 9) ∨
    (24 ≤ t ∧ t ≤ 27 ∧ 10 ≤ p ∧ p ≤ 23) ∨ (t = 28 ∧ 10 ≤ p ∧ p ≤ 24) ∨
    (t = 32 ∧ 1 ≤ p ∧ p ≤ 9) ∨ (t = 32 ∧ 10 ≤ p ∧ p ≤ 28) ∨
    (t = 33 ∧ 1 ≤ p ∧ p ≤ 13) ∨ (t = 33 ∧ 14 ≤ p ∧ p ≤ 20) ∨
    (t = 33 ∧ 21 ≤ p ∧ p ≤ 29) ∨ (t = 34 ∧ 1 ≤ p ∧ p ≤ 13) ∨
    (t = 34 ∧ 14 ≤ p ∧ p ≤ 30) ∨ (t = 35 ∧ 1 ≤ p ∧ p ≤ 31))) ∨
  (e = 20 ∧ ((24 ≤ t ∧ t ≤ 28 ∧ 1 ≤ p ∧ p ≤ 24) ∨
    (29 ≤ t ∧ t ≤ 35 ∧ 1 ≤ p ∧ p ≤ 9) ∨
    (29 ≤ t ∧ t ≤ 31 ∧ 10 ≤ p ∧ p ≤ 27) ∨
    (32 ≤ t ∧ t ≤ 35 ∧ 10 ≤ p ∧ p ≤ 31)))

theorem cover {e t d p : Nat} (levels : e = 18 ∨ e = 20)
    (lo : 27 ≤ t) (hi : t ≤ 35) (skip : e = 18 → t ≤ 28 ∨ 32 ≤ t)
    (de : e ≤ d) (five : 1 ≤ p) (cost : d ≤ 5 * (t - p)) :
    retained e t p := by
  unfold retained
  rcases levels with rfl | rfl
  · left
    constructor
    · rfl
    rcases skip rfl with small | large
    · by_cases a : p ≤ 9
      · left; omega
      right
      by_cases b : t ≤ 27
      · left; omega
      right; left; omega
    right; right; right
    by_cases a : t = 32
    · by_cases b : p ≤ 9
      · left; omega
      right; left; omega
    right; right
    by_cases b : t = 33
    · by_cases c : p ≤ 13
      · left; omega
      right
      by_cases f : p ≤ 20
      · left; omega
      right; left; omega
    right; right; right
    by_cases c : t = 34
    · by_cases f : p ≤ 13
      · left; omega
      right; left; omega
    right; right; omega
  · right
    constructor
    · rfl
    by_cases a : t ≤ 28
    · left; omega
    right
    by_cases b : p ≤ 9
    · left; omega
    right
    by_cases c : t ≤ 31
    · left; omega
    right; omega

#print axioms cover
end Erdos151.Order67.Lower33
