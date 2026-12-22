import order67_lean.r13prices.Words

namespace Erdos151.Order67.R13

/-- One of the five common-neighbour counts, starting at excess zero. -/
def digit (k i : Nat) : Nat := k / 16^i % 16

def packCode (a b c d e : Nat) : Nat :=
  a + 16*b + 256*c + 4096*d + 65536*e

def packToken (b k s q : Nat) : Nat := 100*(1048576*b+k) + 10*s + q

theorem code_lt (t : Nat) : code t < 1048576 :=
  Nat.mod_lt _ (by decide)

theorem token_roundtrip (t : Nat) :
    packToken (other t) (code t) (supply t) (demand t) = t := by
  unfold packToken other code supply demand
  omega

theorem unpack_token {b k s q : Nat} (hk : k < 1048576) (hs : s < 10) (hq : q < 10) :
    other (packToken b k s q) = b ∧ code (packToken b k s q) = k ∧
    supply (packToken b k s q) = s ∧ demand (packToken b k s q) = q := by
  unfold other code supply demand packToken
  omega

theorem code_roundtrip {k : Nat} (hk : k < 1048576) :
    packCode (digit k 0) (digit k 1) (digit k 2) (digit k 3) (digit k 4) = k := by
  unfold packCode digit
  omega

theorem unpack_code {a b c d e : Nat}
    (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16) (he : e < 16) :
    let k := packCode a b c d e
    k < 1048576 ∧ digit k 0 = a ∧ digit k 1 = b ∧ digit k 2 = c ∧
    digit k 3 = d ∧ digit k 4 = e := by
  simp only [packCode, digit]
  omega

theorem common_eq (t : Nat) :
    common t = digit (code t) 0 + digit (code t) 1 + digit (code t) 2 +
      digit (code t) 3 + digit (code t) 4 := by
  unfold common digit
  rw [show List.range 5 = [0,1,2,3,4] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem digit_le_common (t : Nat) {i : Nat} (h : i < 5) : digit (code t) i ≤ common t := by
  rw [common_eq]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> omega

theorem token_digits {d t : Nat} (h : tokenOK d t) :
    supply t ≤ 9 ∧ demand t ≤ 9 ∧ code t < 1048576 ∧ t < 524288000 ∧
    ∀ i < 5, digit (code t) i ≤ 8 := by
  obtain ⟨hb, _, hc⟩ := h
  refine ⟨?_, ?_, code_lt t, ?_, ?_⟩
  · unfold supply
    omega
  · unfold demand
    omega
  · unfold other at hb
    omega
  · intro i hi
    have := digit_le_common t hi
    omega

end Erdos151.Order67.R13
