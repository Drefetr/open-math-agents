import Init

/-! Linear consequences of the private table. B is P+r₅ and S bounds
the total private charge clipped at three per anchor. -/

namespace Erdos151.Order67.Exterior41

structure Table (d z : Nat) (B S : Int) : Prop where
  eight : d = 8 → z ≤ 17 ∧ (z = 17 → B ≤ 21)
  nine : d = 9 → z ≤ 13 ∧ (z = 13 → B ≤ 18) ∧ (z = 12 → B ≤ 26) ∧
    (z = 11 → B ≤ 30 ∧ B ≤ S+3)
  ten : d = 10 → z ≤ 8 ∧ (z = 8 → B ≤ 24) ∧ (z = 7 → B ≤ 30) ∧
    (z = 6 → B ≤ 33 ∧ B ≤ S+3) ∧ (z = 5 → B ≤ 35 ∧ B ≤ S+5)
  eleven : d = 11 → z ≤ 5 ∧ (z = 5 → B ≤ 22) ∧ (z = 4 → B ≤ 26)
  twelve : d = 12 → z ≤ 2
  thirteen : d = 13 → z = 0

/-- Degrees and neighbour multiplicities belong to the individual witness. -/
structure Caps (d : Nat) (s a b c : Int) : Prop where
  range : 8 ≤ d ∧ d ≤ 12
  eight : d = 8 → s ≤ 15
  nine : d = 9 → s ≤ 15 ∧ (s = 15 → b+c = 0)
  ten : d = 10 → s ≤ 13 ∧ (s = 13 → 0 < b+c → a+2*b+3*c ≤ 3)
  eleven : d = 11 → s ≤ 12 ∧ s+b+2*c ≤ 12
  twelve : d = 12 → s ≤ 4

theorem reject13 {B s : Int} (slots : B ≤ 13) (pos : 0 ≤ s) :
    ¬ max 41 (82-B) ≤ 65-s := by omega

/-- The coarse 40 at (8,16) suffices even without any slot refinements. -/
theorem eight16 : max (25 : Int) (2*25-40) = 25 := by decide

theorem caps_of_table {d z : Nat} {B S s a b c : Int}
    (lo : 8 ≤ d) (hi : d ≤ 13) (bn : 0 ≤ b) (cn : 0 ≤ c)
    (weights : 2*(b+2*c) ≤ s)
    (tab : Table d z B S)
    (slots : B ≤ (d : Int)*(14-d))
    (three : S ≤ 3*(d : Int)-b-2*c)
    (four : d = 10 → B ≤ 40-a-2*b-3*c)
    (eleven : d = 11 → B ≤ S)
    (common : d = 12 → z = 2 → B ≤ 22)
    (coverage : max (41-(z : Int)) (2*(41-(z : Int))-B) ≤ 5*(d : Int)-s) :
    Caps d s a b c := by
  have d12 : d ≤ 12 := by
    by_cases h : d = 13
    · have := tab.thirteen h
      subst d
      exact (reject13 (B := B) (s := s) (by omega) (by omega) (by omega)).elim
    · omega
  refine ⟨⟨lo,d12⟩,?_,?_,?_,?_,?_⟩
  · intro h
    have := tab.eight h
    omega
  · intro h
    have := tab.nine h
    omega
  · intro h
    have := tab.ten h
    have := four h
    omega
  · intro h
    have := tab.eleven h
    have := eleven h
    omega
  · intro h
    have := tab.twelve h
    have := common h
    subst d
    omega

theorem local_ineq {d : Nat} {s a b c : Int} (caps : Caps d s a b c) :
    13*((d : Int)-8) - 19 ≤ (d : Int)*((d : Int)-8) - s := by
  obtain ⟨⟨l,u⟩,e,n,t,j,k⟩ := caps
  have h : d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> omega

theorem edge_cap {N : Nat} {M : Int} (n : N ≤ 26)
    (transport : 13*(2*M-8*(N : Int)) ≤ 19*(N : Int)) : M ≤ 123 := by omega

end Erdos151.Order67.Exterior41
