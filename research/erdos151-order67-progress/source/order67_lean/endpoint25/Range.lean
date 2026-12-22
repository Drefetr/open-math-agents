import order67_lean.exterior41.Selection

/-! An Init-only formulation of the original endpoint and the next seven cases. -/
namespace Erdos151.Order67.Endpoint25

open Reduction
open Exterior41 (Host)

/-- The cap on a host excludes the same ambient safe sets that occur in the endpoint. -/
theorem cap_iff_missing (G : Host) :
    Cap G ↔ ¬ ∃ S, 14 ≤ count S ∧ Safe G S := by
  constructor
  · rintro cap ⟨S, large, safe⟩
    exact Nat.not_lt_of_ge (cap S safe) large
  · intro miss S good
    exact Nat.le_of_not_lt fun h => miss ⟨S,h,good⟩

/-- Split a safe-set statement at an inclusive successor. -/
theorem step_iff (n : Nat) :
    (∀ G : Host, K4Free G → highCount G ≤ n + 1 → ∃ S, 14 ≤ count S ∧ Safe G S) ↔
    (∀ G : Host, K4Free G → highCount G ≤ n → ∃ S, 14 ≤ count S ∧ Safe G S) ∧
    (∀ G : Host, K4Free G → Cap G → highCount G = n + 1 → False) := by
  constructor
  · intro low
    refine ⟨fun G k h => low G k (Nat.le.step h), ?_⟩
    intro G k c e
    exact (cap_iff_missing G).mp c (low G k (Nat.le_of_eq e))
  · rintro ⟨prev, last⟩ G k h
    rcases Nat.eq_or_lt_of_le h with e | lt
    · exact Classical.byContradiction fun miss => last G k ((cap_iff_missing G).mpr miss) e
    · exact prev G k (Nat.le_of_lt_succ lt)

/-- Split exactly as in the last two branches of Order67G11TwentyFive. -/
theorem from24and25
    (prev : ∀ G : Host, K4Free G → highCount G ≤ 24 → ∃ S, 14 ≤ count S ∧ Safe G S)
    (last : ∀ G : Host, K4Free G → Cap G → highCount G = 25 → False) :
    ∀ G : Host, K4Free G → Cap G → highCount G ≤ 25 → False :=
  fun G k cap h => (cap_iff_missing G).mp cap ((step_iff 24).mpr ⟨prev,last⟩ G k h)

/-- The next fixed-count clients retain the original graph and its labels. -/
def Fixed (n : Nat) : Prop :=
  ∀ G : Host, K4Free G → Cap G → ¬ Colourable (marked G) → highCount G = n → False

theorem seven_iff
    (small : ∀ G : Host, K4Free G → Cap G → highCount G ≤ 25 → False) :
    (∀ G : Host, K4Free G → Cap G → ¬ Colourable (marked G) → 33 ≤ highCount G) ↔
    (Fixed 26 ∧ Fixed 27 ∧ Fixed 28 ∧ Fixed 29 ∧ Fixed 30 ∧ Fixed 31 ∧ Fixed 32) := by
  constructor
  · intro low
    have h (n : Nat) (hn : n < 33) : Fixed n := by
      intro G k c b e
      have := low G k c b
      omega
    exact ⟨h _ (by decide), h _ (by decide), h _ (by decide), h _ (by decide),
      h _ (by decide), h _ (by decide), h _ (by decide)⟩
  · rintro ⟨a,b,c,d,e,f,g⟩ G k cap bad
    have h26 : 26 ≤ highCount G := Nat.lt_of_not_ge (small G k cap)
    have step (n : Nat) (ex : Fixed n) (hn : n ≤ highCount G) : n + 1 ≤ highCount G :=
      (Nat.eq_or_lt_of_le hn).resolve_left fun eq => ex G k cap bad eq.symm
    exact step 32 g (step 31 f (step 30 e (step 29 d (step 28 c (step 27 b (step 26 a h26))))))

end Erdos151.Order67.Endpoint25
